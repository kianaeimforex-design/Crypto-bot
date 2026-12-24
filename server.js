const express = require('express');
const app = express();
const port = process.env.PORT || 10000;

const INITIAL_BALANCE = 100.0;
const RISK_PERCENT = 2.0;
const LEVERAGE = 20;
const FEE_PERCENT = 0.15;
const BREAKEVEN_BUFFER_PCT = 0.001;
const TIME_STOP_MS = 48 * 60 * 60 * 1000;
const SYMBOLS = ['BTC_USDT', 'ETH_USDT', 'SOL_USDT', 'XRP_USDT', 'BNB_USDT', 'DOGE_USDT', 'LINK_USDT', 'AVAX_USDT'];

let balance = INITIAL_BALANCE;
let activeTrades = [];
let tradeHistory = [];
let totalTrades = 0;
let winningTrades = 0;
let isBotRunning = false;

let btcState = { trend4h: 'NEUTRAL', adx4h: 0, trend15m: 'NEUTRAL', adx15m: 0 };

async function fetchMEXCData(symbol, interval) {
    let mexcInterval = 'Min15';
    if (interval === '1h') mexcInterval = 'Min60';
    if (interval === '4h') mexcInterval = 'Hour4';
    const url = `https://contract.mexc.com/api/v1/contract/kline/${symbol}?interval=${mexcInterval}`;
    try {
        const res = await fetch(url);
        const json = await res.json();
        if (!json.success || !json.data) return null;
        const d = json.data;
        let klines = [];
        for(let i = 0; i < d.time.length; i++) {
            klines.push([d.time[i]*1000, parseFloat(d.open[i]), parseFloat(d.high[i]), parseFloat(d.low[i]), parseFloat(d.close[i]), parseFloat(d.vol[i])]);
        }
        return klines;
    } catch (e) { return null; }
}

async function getCurrentPrice(symbol) {
    try {
        const res = await fetch(`https://contract.mexc.com/api/v1/contract/ticker?symbol=${symbol}`);
        const json = await res.json();
        if (json.success && json.data) return parseFloat(json.data.lastPrice);
        return null;
    } catch (e) { return null; }
}

function calculateEMA(prices, period) { const k = 2/(period+1); const ema=[prices[0]]; for(let i=1;i<prices.length;i++) ema.push(prices[i]*k+ema[i-1]*(1-k)); return ema; }

function calculateATR(highs, lows, closes, period=14) {
    const tr = [];
    for (let i=0;i<closes.length;i++) { if(i===0){tr.push(highs[i]-lows[i]);continue;} tr.push(Math.max(highs[i]-lows[i], Math.abs(highs[i]-closes[i-1]), Math.abs(lows[i]-closes[i-1]))); }
    const atr = new Array(tr.length).fill(null); let sum=0; for(let i=0;i<period;i++) sum+=tr[i];
    atr[period-1]=sum/period; for(let i=period;i<tr.length;i++) atr[i]=(atr[i-1]*(period-1)+tr[i])/period;
    return atr;
}

function calculateADX(highs, lows, closes, period=14) {
    let tr=[], plusDM=[], minusDM=[];
    for(let i=1;i<closes.length;i++){
        tr.push(Math.max(highs[i]-lows[i], Math.abs(highs[i]-closes[i-1]), Math.abs(lows[i]-closes[i-1])));
        let up=highs[i]-highs[i-1]; let dn=lows[i-1]-lows[i];
        plusDM.push((up>dn&&up>0)?up:0); minusDM.push((dn>up&&dn>0)?dn:0);
    }
    let sTR=0,sPDM=0,sMDM=0; for(let i=0;i<period;i++){sTR+=tr[i];sPDM+=plusDM[i];sMDM+=minusDM[i];}
    let pDI=100*(sPDM/sTR), mDI=100*(sMDM/sTR);
    let dx=100*Math.abs(pDI-mDI)/(pDI+mDI); let adx=dx;
    for(let i=period;i<tr.length;i++){
        sTR=sTR-(sTR/period)+tr[i]; sPDM=sPDM-(sPDM/period)+plusDM[i]; sMDM=sMDM-(sMDM/period)+minusDM[i];
        pDI=100*(sPDM/sTR); mDI=100*(sMDM/sTR);
        dx=100*Math.abs(pDI-mDI)/(pDI+mDI); adx=(adx*(period-1)+dx)/period;
    }
    return adx;
}

function calculateVWAP(highs, lows, closes, volumes) {
    let tpv=0, cv=0;
    for(let i=0;i<closes.length;i++){ const tp=(highs[i]+lows[i]+closes[i])/3; tpv+=tp*volumes[i]; cv+=volumes[i]; }
    return cv===0 ? closes[closes.length-1] : tpv/cv;
}

function calculateSupertrend(highs, lows, closes, period=10, multiplier=3) {
    const atr = calculateATR(highs, lows, closes, period);
    let direction = new Array(closes.length).fill('DOWN');
    let prevU=0, prevL=0;
    for(let i=period;i<closes.length;i++){
        const hl2=(highs[i]+lows[i])/2;
        let u=hl2+multiplier*atr[i], l=hl2-multiplier*atr[i];
        if(i>period){
            if(u<prevU||closes[i-1]>prevU){}else{u=prevU;}
            if(l>prevL||closes[i-1]<prevL){}else{l=prevL;}
        }
        if(i===period) direction[i]=closes[i]>u?'UP':'DOWN';
        else if(direction[i-1]==='UP') direction[i]=closes[i]<l?'DOWN':'UP';
        else direction[i]=closes[i]>u?'UP':'DOWN';
        prevU=u; prevL=l;
    }
    return { direction: direction[closes.length-1] };
}

function calculateMFI(highs, lows, closes, volumes, period=14) {
    let tps=[]; for(let i=0;i<closes.length;i++) tps.push((highs[i]+lows[i]+closes[i])/3);
    let rmf = tps.map((tp,i)=>tp*volumes[i]);
    let mfi = new Array(closes.length).fill(null);
    for(let i=period;i<closes.length;i++){
        let pos=0, neg=0;
        for(let j=i-period+1;j<=i;j++){
            if(tps[j]>tps[j-1]) pos+=rmf[j]; else if(tps[j]<tps[j-1]) neg+=rmf[j];
        }
        mfi[i] = neg===0 ? 100 : 100 - (100/(1+pos/neg));
    }
    return mfi;
}

function calculateMACD(prices) {
    const e12=calculateEMA(prices,12), e26=calculateEMA(prices,26);
    const ml=e12.map((v,i)=>v-e26[i]);
    const sl=calculateEMA(ml,9);
    return { histogram: ml[ml.length-1]-sl[sl.length-1] };
}

function calculateBollingerBands(prices, period=20, multiplier=2) {
    const sma=[]; for(let i=0;i<prices.length;i++){ if(i<period-1){sma.push(null);continue;} let s=0; for(let j=i-period+1;j<=i;j++) s+=prices[j]; sma.push(s/period); }
    const csma=sma[sma.length-1]; const cp=prices.slice(-period);
    const v=cp.reduce((a,p)=>a+Math.pow(p-csma,2),0)/period; const sd=Math.sqrt(v);
    return { middle: csma, upper: csma+sd*multiplier, lower: csma-sd*multiplier };
}

function detectSupportResistance(highs, lows, closes) {
    const cp=closes[closes.length-1]; const ph=[], pl=[];
    for(let i=5;i<highs.length-5;i++){
        let h=true,l=true;
        for(let j=i-5;j<=i+5;j++){ if(j===i)continue; if(highs[j]>=highs[i])h=false; if(lows[j]<=lows[i])l=false; }
        if(h)ph.push(highs[i]); if(l)pl.push(lows[i]);
    }
    let r=null,s=null;
    for(let h of ph) if(h>cp&&(r===null||h<r)) r=h;
    for(let l of pl) if(l<cp&&(s===null||l>s)) s=l;
    return { support:s, resistance:r };
}

// 🔓 منطقه طلایی فیبوناچی گسترده‌تر شد (0.382 تا 0.618)
function calculateFibonacciLevels(highs, lows, closes, macroTrend) {
    let sh=Math.max(...highs.slice(-100)), sl=Math.min(...lows.slice(-100));
    let diff=sh-sl, cp=closes[closes.length-1], gz=false;
    let lv={p382:0,p500:0,p618:0};
    if(diff>0){
        if(macroTrend==='UP'){ lv.p382=sh-diff*0.382; lv.p500=sh-diff*0.5; lv.p618=sh-diff*0.618; gz=(cp<=lv.p382&&cp>=lv.p618); }
        else { lv.p382=sl+diff*0.382; lv.p500=sl+diff*0.5; lv.p618=sl+diff*0.618; gz=(cp>=lv.p382&&cp<=lv.p618); }
    }
    return { isInGoldenZone: gz, levels: lv };
}

function openNewTrade(symbol, type, entryPrice, atr, score, stC, vwapC) {
    const riskAmount = balance * (RISK_PERCENT/100);
    const slDist = atr * 2.5;
    let qty = riskAmount / slDist;
    let notional = qty * entryPrice;
    const maxNotional = balance * LEVERAGE;
    if (notional > maxNotional) { notional = maxNotional; qty = notional / entryPrice; }
    const sl = type==='buy' ? entryPrice - slDist : entryPrice + slDist;
    const tp = type==='buy' ? entryPrice + atr*3.75 : entryPrice - atr*3.75;
    const entryFee = notional * (FEE_PERCENT/100);
    balance -= entryFee;
    activeTrades.push({ symbol, type, entry: entryPrice, tp, sl, originalSl: sl, qty, notional, atr, entryFee, currentPrice: entryPrice, breakevenMoved: false, entryScore: score, stConfirmed: stC, vwapConfirmed: vwapC, openTimeMs: Date.now() });
    console.log(`✅ معامله باز شد: ${symbol} | ${type} | Entry: ${entryPrice} | Score: ${score}`);
}

function closeTrade(t, exitPrice, reason) {
    const isBuy = t.type==='buy';
    const grossPnL = isBuy ? (exitPrice - t.entry)*t.qty : (t.entry - exitPrice)*t.qty;
    const exitFee = (t.qty * exitPrice) * (FEE_PERCENT/100);
    const trueNetPnL = grossPnL - t.entryFee - exitFee;
    balance += grossPnL - exitFee;
    totalTrades++; if (trueNetPnL > 0) winningTrades++;
    tradeHistory.push({ symbol: t.symbol, type: t.type, entry: t.entry, exit: exitPrice, pnl: trueNetPnL, reason, exitTime: new Date().toLocaleTimeString('fa-IR',{timeZone:'Asia/Tehran'}), entryScore: t.entryScore, stConfirmed: t.stConfirmed, vwapConfirmed: t.vwapConfirmed });
    console.log(`🔴 معامله بسته شد: ${t.symbol} | ${reason} | PnL: ${trueNetPnL.toFixed(2)}`);
    if (tradeHistory.length > 200) tradeHistory.shift();
}

async function updateBTCState() {
    const btc4h = await fetchMEXCData('BTC_USDT', '4h');
    if (btc4h && btc4h.length > 50) {
        const c4 = btc4h.map(k=>k[4]), h4 = btc4h.map(k=>k[2]), l4 = btc4h.map(k=>k[3]);
        const ema50 = calculateEMA(c4, 50);
        const cp = await getCurrentPrice('BTC_USDT');
        btcState.trend4h = cp > ema50[ema50.length-1] ? 'UP' : 'DOWN';
        btcState.adx4h = calculateADX(h4, l4, c4, 14);
    }
    const btc15m = await fetchMEXCData('BTC_USDT', '15m');
    if (btc15m && btc15m.length > 50) {
        const c15 = btc15m.map(k=>k[4]), h15 = btc15m.map(k=>k[2]), l15 = btc15m.map(k=>k[3]);
        const ema20 = calculateEMA(c15, 20);
        const cp = await getCurrentPrice('BTC_USDT');
        btcState.trend15m = cp > ema20[ema20.length-1] ? 'UP' : 'DOWN';
        btcState.adx15m = calculateADX(h15, l15, c15, 14);
    }
}

async function checkSignalAndOpen(symbol) {
    if (activeTrades.some(t => t.symbol === symbol)) return;
    if (btcState.adx4h < 15) return;

    const data15m = await fetchMEXCData(symbol, '15m');
    const data1h = await fetchMEXCData(symbol, '1h');
    const data4h = await fetchMEXCData(symbol, '4h');
    const currentPrice = await getCurrentPrice(symbol);
    if (!data15m || !data1h || !data4h || !currentPrice || data15m.length < 50) return;

    const closes15m = data15m.map(k=>k[4]), highs15m = data15m.map(k=>k[2]), lows15m = data15m.map(k=>k[3]), volumes15m = data15m.map(k=>k[5]);
    const ema50_4h = calculateEMA(data4h.map(k=>k[4]), 50);
    const macroTrend4h = currentPrice > ema50_4h[ema50_4h.length-1] ? 'UP' : 'DOWN';
    const ema50_1h = calculateEMA(data1h.map(k=>k[4]), 50);
    const macroTrend1h = currentPrice > ema50_1h[ema50_1h.length-1] ? 'UP' : 'DOWN';

    const currentMFI = calculateMFI(highs15m, lows15m, closes15m, volumes15m).pop();
    const adxVal = calculateADX(highs15m, lows15m, closes15m);
    const stData = calculateSupertrend(highs15m, lows15m, closes15m);
    const vwapVal = calculateVWAP(highs15m, lows15m, closes15m, volumes15m);
    const currentATR = calculateATR(highs15m, lows15m, closes15m).pop();
    if (!currentATR || currentATR <= 0) return;

    let obv = 0; const obvArr = [0];
    for (let i=1;i<closes15m.length;i++){ if(closes15m[i]>closes15m[i-1]) obv+=volumes15m[i]; else if(closes15m[i]<closes15m[i-1]) obv-=volumes15m[i]; obvArr.push(obv); }
    const obvSlope = obvArr[obvArr.length-1] - obvArr[obvArr.length-5];
    const macdData = calculateMACD(closes15m);
    const bb = calculateBollingerBands(closes15m);
    const levels = detectSupportResistance(highs15m, lows15m, closes15m);
    const distToSupport = levels.support ? ((currentPrice-levels.support)/currentPrice)*100 : 100;
    const distToResistance = levels.resistance ? ((levels.resistance-currentPrice)/currentPrice)*100 : 100;
    const fibData = calculateFibonacciLevels(highs15m, lows15m, closes15m, macroTrend1h);

    let longScore=0, shortScore=0;
    if (macroTrend1h==='UP') longScore+=25; else shortScore+=25;
    if (currentMFI>50 && currentMFI<80) longScore+=10;
    if (currentMFI<50 && currentMFI>20) shortScore+=10;
    if (obvSlope>0) longScore+=15; else shortScore+=15;
    if (macdData.histogram>0) longScore+=15; else shortScore+=15;
    if (currentPrice > bb.middle) longScore+=10; else shortScore+=10;
    if (distToResistance>1.5) longScore+=10;
    if (distToSupport>1.5) shortScore+=10;
    if (macroTrend1h==='UP' && fibData.isInGoldenZone) longScore+=15;
    if (macroTrend1h==='DOWN' && fibData.isInGoldenZone) shortScore+=15;

    const isStUp = stData.direction==='UP', isStDown = stData.direction==='DOWN';
    const isAboveVWAP = currentPrice > vwapVal, isBelowVWAP = currentPrice < vwapVal;
    if (isStUp) longScore+=10; if (isStDown) shortScore+=10;
    if (isAboveVWAP) longScore+=10; if (isBelowVWAP) shortScore+=10;

    const isADXStrong = adxVal > 20;
    const isBtcAllowingLong = btcState.trend4h==='UP';
    const isBtcAllowingShort = btcState.trend4h==='DOWN';

    // آستانه امتیاز به 70 کاهش یافت تا در روندهای عادی هم سیگنال صادر شود
    if (longScore>=70 && longScore>shortScore && macroTrend1h==='UP' && macroTrend4h==='UP' && distToResistance>=1.0 && fibData.isInGoldenZone && isADXStrong && isBtcAllowingLong) {
        openNewTrade(symbol, 'buy', currentPrice, currentATR, longScore, isStUp, isAboveVWAP);
    } else if (shortScore>=70 && shortScore>longScore && macroTrend1h==='DOWN' && macroTrend4h==='DOWN' && distToSupport>=1.0 && fibData.isInGoldenZone && isADXStrong && isBtcAllowingShort) {
        openNewTrade(symbol, 'sell', currentPrice, currentATR, shortScore, isStDown, isBelowVWAP);
    }
}

async function runBot() {
    if (isBotRunning) return;
    isBotRunning = true;
    console.log(`[${new Date().toLocaleTimeString('fa-IR',{timeZone:'Asia/Tehran'})}] چرخه ربات شروع شد...`);
    try {
        await updateBTCState();
        for (let i=activeTrades.length-1;i>=0;i--) {
            let t = activeTrades[i];
            const cp = await getCurrentPrice(t.symbol);
            if (!cp) continue;
            const isBuy = t.type==='buy';
            if (Date.now() - t.openTimeMs > TIME_STOP_MS) { closeTrade(t, cp, 'Time Stop (48h)'); activeTrades.splice(i,1); continue; }
            if (!isBuy && btcState.trend15m==='UP' && btcState.adx15m>25) { closeTrade(t, cp, 'Emergency Exit (BTC Pump)'); activeTrades.splice(i,1); continue; }
            const hitTP = isBuy ? (cp>=t.tp) : (cp<=t.tp);
            const hitSL = isBuy ? (cp<=t.sl) : (cp>=t.sl);
            if (hitSL) { closeTrade(t, t.sl, t.breakevenMoved?'Breakeven':'SL'); activeTrades.splice(i,1); continue; }
            if (hitTP) { closeTrade(t, t.tp, 'TP'); activeTrades.splice(i,1); continue; }
            if (!t.breakevenMoved) {
                const md = Math.abs(cp-t.entry), td = t.atr*1.5;
                const isP = isBuy ? (cp>t.entry) : (cp<t.entry);
                if (isP && md>=td) { t.sl = isBuy ? t.entry*(1-BREAKEVEN_BUFFER_PCT) : t.entry*(1+BREAKEVEN_BUFFER_PCT); t.breakevenMoved=true; console.log(`🛡️ حد ضرر ${t.symbol} به Breakeven منتقل شد.`); }
            }
        }
        for (const s of SYMBOLS) await checkSignalAndOpen(s);
    } catch (e) { console.error('خطا در چرخه ربات:', e); }
    finally { isBotRunning = false; }
}

app.get('/', (req, res) => {
    const atH = activeTrades.length===0 ? '<p>هیچ معامله فعالی نیست.</p>' : activeTrades.map(t=>`
        <div style="border:1px solid #ffc107;padding:10px;margin:5px 0;border-radius:5px;">
            <b>${t.symbol} (${t.type})</b> | Entry: ${t.entry} | Score: ${t.entryScore} | ST: ${t.stConfirmed?'✅':'❌'} | VWAP: ${t.vwapConfirmed?'✅':'❌'}
        </div>`).join('');
    const hH = tradeHistory.length===0 ? '<p>تاریخچه‌ای وجود ندارد.</p>' : tradeHistory.slice().reverse().map(t=>`
        <div style="border-bottom:1px solid #333;padding:5px;color:${t.pnl>0?'#00e676':'#ff5252'};">
            <b>${t.symbol} (${t.type})</b> | PnL: ${t.pnl.toFixed(2)}$ | ${t.reason} | Score: ${t.entryScore} | ST: ${t.stConfirmed?'✅':'❌'} | VWAP: ${t.vwapConfirmed?'✅':'❌'}
        </div>`).join('');
    res.send(`<html dir="rtl"><head><meta charset="utf-8"><meta http-equiv="refresh" content="30"><title>ربات ترید ۲۴ ساعته</title></head>
    <body style="background:#0f0f1a;color:#fff;font-family:Tahoma;padding:20px;max-width:800px;margin:auto;">
        <h1 style="text-align:center;color:#00d4ff;">🤖 داشبورد ربات ترید (V10.1 - فیلتر متعادل)</h1>
        <div style="display:flex;justify-content:space-around;background:#1a1a2e;padding:15px;border-radius:10px;margin-bottom:20px;">
            <div><b>موجودی:</b> ${balance.toFixed(2)} USDT</div>
            <div><b>کل معاملات:</b> ${totalTrades}</div>
            <div><b>نرخ برد:</b> ${totalTrades>0?((winningTrades/totalTrades)*100).toFixed(1):0}%</div>
        </div>
        <div style="background:#1a1a2e;padding:10px;border-radius:10px;margin-bottom:20px;font-size:12px;text-align:center;">
            <b>وضعیت بیت‌کوین:</b> روند ۴ ساعته: ${btcState.trend4h} (قدرت: ${btcState.adx4h.toFixed(1)}) | روند ۱۵ دقیقه: ${btcState.trend15m}
        </div>
        <h3 style="color:#ffc107;">⚡ معاملات فعال</h3><div>${atH}</div>
        <h3 style="color:#00d4ff;margin-top:20px;">📜 تاریخچه معاملات</h3>
        <div style="max-height:300px;overflow-y:auto;">${hH}</div>
        <p style="text-align:center;color:#888;font-size:12px;margin-top:20px;">آخرین بررسی سرور: ${new Date().toLocaleString('fa-IR',{timeZone:'Asia/Tehran'})}</p>
    </body></html>`);
});

app.listen(port, () => {
    console.log(`سرور روی پورت ${port} روشن شد.`);
    runBot();
    setInterval(runBot, 60 * 1000);
});
