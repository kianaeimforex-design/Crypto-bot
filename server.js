const express = require('express');
const app = express();
const port = process.env.PORT || 10000;

// --- تنظیمات ربات ---
const INITIAL_BALANCE = 100.0;
const RISK_PERCENT = 2.0;
const LEVERAGE = 20;
const FEE_PERCENT = 0.15;
const BREAKEVEN_BUFFER_PCT = 0.001;
const TIME_STOP_MS = 48 * 60 * 60 * 1000; // 48 ساعت
const SYMBOLS = ['BTC_USDT', 'ETH_USDT', 'SOL_USDT', 'XRP_USDT', 'BNB_USDT', 'DOGE_USDT', 'LINK_USDT', 'AVAX_USDT'];

let balance = INITIAL_BALANCE;
let activeTrades = [];
let tradeHistory = [];
let totalTrades = 0;
let winningTrades = 0;
let isBotRunning = false;

// --- وضعیت کلی بیت‌کوین (برای فیلتر و چک لحظه‌ای) ---
let btcState = {
    trend4h: 'NEUTRAL',
    adx4h: 0,
    trend15m: 'NEUTRAL',
    adx15m: 0
};

// ==========================================
// توابع دریافت داده از MEXC
// ==========================================
async function fetchMEXCData(symbol, interval, limit = 100) {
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
            klines.push([
                d.time[i] * 1000,
                parseFloat(d.open[i]),
                parseFloat(d.high[i]),
                parseFloat(d.low[i]),
                parseFloat(d.close[i]),
                parseFloat(d.vol[i])
            ]);
        }
        return klines;
    } catch (error) {
        return null;
    }
}

async function getCurrentPrice(symbol) {
    const url = `https://contract.mexc.com/api/v1/contract/ticker?symbol=${symbol}`;
    try {
        const res = await fetch(url);
        const json = await res.json();
        if (json.success && json.data) {
            return parseFloat(json.data.lastPrice);
        }
        return null;
    } catch (e) { return null; }
}

// ==========================================
// توابع ریاضی و اندیکاتورها
// ==========================================
function calculateEMA(prices, period) {
    const k = 2 / (period + 1);
    const ema = [prices[0]];
    for (let i = 1; i < prices.length; i++) ema.push(prices[i] * k + ema[i - 1] * (1 - k));
    return ema;
}

function calculateATR(highs, lows, closes, period = 14) {
    const tr = [];
    for (let i = 0; i < closes.length; i++) {
        if (i === 0) { tr.push(highs[i] - lows[i]); continue; }
        tr.push(Math.max(highs[i] - lows[i], Math.abs(highs[i] - closes[i - 1]), Math.abs(lows[i] - closes[i - 1])));
    }
    const atr = new Array(tr.length).fill(null);
    let sum = 0; for (let i = 0; i < period; i++) sum += tr[i];
    atr[period - 1] = sum / period;
    for (let i = period; i < tr.length; i++) atr[i] = (atr[i - 1] * (period - 1) + tr[i]) / period;
    return atr;
}

function calculateADX(highs, lows, closes, period = 14) {
    let tr = [], plusDM = [], minusDM = [];
    for (let i = 1; i < closes.length; i++) {
        tr.push(Math.max(highs[i] - lows[i], Math.abs(highs[i] - closes[i - 1]), Math.abs(lows[i] - closes[i - 1])));
        let upMove = highs[i] - highs[i - 1];
        let downMove = lows[i - 1] - lows[i];
        plusDM.push((upMove > downMove && upMove > 0) ? upMove : 0);
        minusDM.push((downMove > upMove && downMove > 0) ? downMove : 0);
    }
    let smoothTR = 0, smoothPlusDM = 0, smoothMinusDM = 0;
    for (let i = 0; i < period; i++) { smoothTR += tr[i]; smoothPlusDM += plusDM[i]; smoothMinusDM += minusDM[i]; }
    let plusDI = 100 * (smoothPlusDM / smoothTR);
    let minusDI = 100 * (smoothMinusDM / smoothTR);
    let dx = 100 * Math.abs(plusDI - minusDI) / (plusDI + minusDI);
    let adx = dx;
    for (let i = period; i < tr.length; i++) {
        smoothTR = smoothTR - (smoothTR / period) + tr[i];
        smoothPlusDM = smoothPlusDM - (smoothPlusDM / period) + plusDM[i];
        smoothMinusDM = smoothMinusDM - (smoothMinusDM / period) + minusDM[i];
        plusDI = 100 * (smoothPlusDM / smoothTR);
        minusDI = 100 * (smoothMinusDM / smoothTR);
        dx = 100 * Math.abs(plusDI - minusDI) / (plusDI + minusDI);
        adx = (adx * (period - 1) + dx) / period;
    }
    return adx;
}

function calculateVWAP(highs, lows, closes, volumes) {
    let cumulativeTPV = 0, cumulativeVolume = 0;
    for (let i = 0; i < closes.length; i++) {
        const typicalPrice = (highs[i] + lows[i] + closes[i]) / 3;
        cumulativeTPV += typicalPrice * volumes[i];
        cumulativeVolume += volumes[i];
    }
    return cumulativeVolume === 0 ? closes[closes.length - 1] : cumulativeTPV / cumulativeVolume;
}

function calculateSupertrend(highs, lows, closes, period = 10, multiplier = 3) {
    const atr = calculateATR(highs, lows, closes, period);
    let direction = new Array(closes.length).fill('DOWN');
    let prevUpperBand = 0, prevLowerBand = 0;
    for (let i = period; i < closes.length; i++) {
        const hl2 = (highs[i] + lows[i]) / 2;
        let upperBand = hl2 + (multiplier * atr[i]);
        let lowerBand = hl2 - (multiplier * atr[i]);
        if (i > period) {
            if (upperBand < prevUpperBand || closes[i - 1] > prevUpperBand) { } else { upperBand = prevUpperBand; }
            if (lowerBand > prevLowerBand || closes[i - 1] < prevLowerBand) { } else { lowerBand = prevLowerBand; }
        }
        if (i === period) { direction[i] = closes[i] > upperBand ? 'UP' : 'DOWN'; }
        else if (direction[i - 1] === 'UP') { direction[i] = closes[i] < lowerBand ? 'DOWN' : 'UP'; }
        else if (direction[i - 1] === 'DOWN') { direction[i] = closes[i] > upperBand ? 'UP' : 'DOWN'; }
        prevUpperBand = upperBand;
        prevLowerBand = lowerBand;
    }
    return { direction: direction[closes.length - 1] };
}

function calculateMFI(highs, lows, closes, volumes, period = 14) {
    let typicalPrices = [];
    for (let i = 0; i < closes.length; i++) typicalPrices.push((highs[i] + lows[i] + closes[i]) / 3);
    let rawMoneyFlow = typicalPrices.map((tp, i) => tp * volumes[i]);
    let mfi = new Array(closes.length).fill(null);
    for (let i = period; i < closes.length; i++) {
        let posMF = 0, negMF = 0;
        for (let j = i - period + 1; j <= i; j++) {
            if (typicalPrices[j] > typicalPrices[j - 1]) posMF += rawMoneyFlow[j];
            else if (typicalPrices[j] < typicalPrices[j - 1]) negMF += rawMoneyFlow[j];
        }
        if (negMF === 0) mfi[i] = 100;
        else mfi[i] = 100 - (100 / (1 + (posMF / negMF)));
    }
    return mfi;
}

function calculateMACD(prices) {
    const ema12 = calculateEMA(prices, 12);
    const ema26 = calculateEMA(prices, 26);
    const macdLine = ema12.map((v, i) => v - ema26[i]);
    const signalLine = calculateEMA(macdLine, 9);
    const histogram = macdLine[macdLine.length - 1] - signalLine[signalLine.length - 1];
    return { histogram };
}

function calculateBollingerBands(prices, period = 20, multiplier = 2) {
    const sma = [];
    for (let i = 0; i < prices.length; i++) {
        if (i < period - 1) { sma.push(null); continue; }
        let sum = 0; for (let j = i - period + 1; j <= i; j++) sum += prices[j];
        sma.push(sum / period);
    }
    const currentSMA = sma[sma.length - 1];
    const currentPrices = prices.slice(-period);
    const variance = currentPrices.reduce((acc, p) => acc + Math.pow(p - currentSMA, 2), 0) / period;
    const stdDev = Math.sqrt(variance);
    return { middle: currentSMA, upper: currentSMA + (stdDev * multiplier), lower: currentSMA - (stdDev * multiplier) };
}

function detectSupportResistance(highs, lows, closes) {
    const currentPrice = closes[closes.length - 1];
    const pivotHighs = [], pivotLows = [];
    for (let i = 5; i < highs.length - 5; i++) {
        let isHigh = true, isLow = true;
        for (let j = i - 5; j <= i + 5; j++) {
            if (j === i) continue;
            if (highs[j] >= highs[i]) isHigh = false;
            if (lows[j] <= lows[i]) isLow = false;
        }
        if (isHigh) pivotHighs.push(highs[i]);
        if (isLow) pivotLows.push(lows[i]);
    }
    let resistance = null, support = null;
    for (let h of pivotHighs) if (h > currentPrice && (resistance === null || h < resistance)) resistance = h;
    for (let l of pivotLows) if (l < currentPrice && (support === null || l > support)) support = l;
    return { support, resistance };
}

function calculateFibonacciLevels(highs, lows, closes, macroTrend) {
    let swingHigh = Math.max(...highs.slice(-100));
    let swingLow = Math.min(...lows.slice(-100));
    let diff = swingHigh - swingLow;
    let currentPrice = closes[closes.length - 1];
    let isInGoldenZone = false;
    let levels = { high: swingHigh, low: swingLow, p382: 0, p500: 0, p618: 0 };
    if (diff > 0) {
        if (macroTrend === 'UP') {
            levels.p382 = swingHigh - (diff * 0.382);
            levels.p500 = swingHigh - (diff * 0.500);
            levels.p618 = swingHigh - (diff * 0.618);
            isInGoldenZone = (currentPrice <= levels.p500 && currentPrice >= levels.p618);
        } else {
            levels.p382 = swingLow + (diff * 0.382);
            levels.p500 = swingLow + (diff * 0.500);
            levels.p618 = swingLow + (diff * 0.618);
            isInGoldenZone = (currentPrice >= levels.p500 && currentPrice <= levels.p618);
        }
    }
    return { isInGoldenZone, levels };
}

// ==========================================
// منطق اصلی ربات
// ==========================================
function openNewTrade(symbol, type, entryPrice, atr, score, stConfirmed, vwapConfirmed) {
    const riskAmount = balance * (RISK_PERCENT / 100);
    const slDist = atr * 2.5;
    let qty = riskAmount / slDist;
    let notional = qty * entryPrice;
    const maxNotional = balance * LEVERAGE;
    
    if (notional > maxNotional) { notional = maxNotional; qty = notional / entryPrice; }
    
    const sl = type === 'buy' ? entryPrice - slDist : entryPrice + slDist;
    const tp = type === 'buy' ? entryPrice + (atr * 3.75) : entryPrice - (atr * 3.75);
    const entryFee = notional * (FEE_PERCENT / 100);
    
    balance -= entryFee;
    
    activeTrades.push({
        symbol, type, entry: entryPrice, tp, sl, originalSl: sl, qty, notional, atr, entryFee,
        currentPrice: entryPrice, breakevenMoved: false,
        entryScore: score, stConfirmed: stConfirmed, vwapConfirmed: vwapConfirmed,
        openTimeMs: Date.now()
    });
    console.log(`✅ معامله باز شد: ${symbol} | ${type} | Entry: ${entryPrice} | Score: ${score}`);
}

function closeTrade(t, exitPrice, reason) {
    const isBuy = t.type === 'buy';
    const grossPnL = isBuy ? (exitPrice - t.entry) * t.qty : (t.entry - exitPrice) * t.qty;
    const exitFee = (t.qty * exitPrice) * (FEE_PERCENT / 100);
    const trueNetPnL = grossPnL - t.entryFee - exitFee;
    
    balance += grossPnL - exitFee;
    totalTrades++;
    if (trueNetPnL > 0) winningTrades++;
    
    tradeHistory.push({
        symbol: t.symbol, type: t.type, entry: t.entry, exit: exitPrice,
        pnl: trueNetPnL, reason: reason, 
        exitTime: new Date().toLocaleTimeString('fa-IR', { timeZone: 'Asia/Tehran' }),
        entryScore: t.entryScore, stConfirmed: t.stConfirmed, vwapConfirmed: t.vwapConfirmed
    });
    
    console.log(`🔴 معامله بسته شد: ${t.symbol} | ${reason} | PnL: ${trueNetPnL.toFixed(2)}`);
    
    if (tradeHistory.length > 200) tradeHistory.shift();
}

async function updateBTCState() {
    // آپدیت روند و قدرت ۴ ساعته بیت‌کوین
    const btc4h = await fetchMEXCData('BTC_USDT', '4h');
    if (btc4h && btc4h.length > 50) {
        const closes4h = btc4h.map(k => k[4]);
        const highs4h = btc4h.map(k => k[2]);
        const lows4h = btc4h.map(k => k[3]);
        const ema50_4h = calculateEMA(closes4h, 50);
        const currentPrice = await getCurrentPrice('BTC_USDT');
        
        btcState.trend4h = currentPrice > ema50_4h[ema50_4h.length - 1] ? 'UP' : 'DOWN';
        btcState.adx4h = calculateADX(highs4h, lows4h, closes4h, 14);
    }

    // آپدیت روند ۱۵ دقیقه‌ای بیت‌کوین (برای چک پامپ)
    const btc15m = await fetchMEXCData('BTC_USDT', '15m');
    if (btc15m && btc15m.length > 50) {
        const closes15m = btc15m.map(k => k[4]);
        const highs15m = btc15m.map(k => k[2]);
        const lows15m = btc15m.map(k => k[3]);
        const ema20_15m = calculateEMA(closes15m, 20);
        const currentPrice = await getCurrentPrice('BTC_USDT');
        
        // اگر قیمت بالای EMA20 باشد و ADX بالای 25 باشد، یعنی پامپ قوی است
        btcState.trend15m = currentPrice > ema20_15m[ema20_15m.length - 1] ? 'UP' : 'DOWN';
        btcState.adx15m = calculateADX(highs15m, lows15m, closes15m, 14);
    }
}

async function checkSignalAndOpen(symbol) {
    if (activeTrades.some(t => t.symbol === symbol)) return;

    // ۱. فیلتر روند بیت‌کوین ۴ ساعته (اگر روند BTC قوی نباشد، معامله نکن)
    if (btcState.adx4h < 20) return; // بازار کلی رنج است

    const data15m = await fetchMEXCData(symbol, '15m');
    const data1h = await fetchMEXCData(symbol, '1h');
    const data4h = await fetchMEXCData(symbol, '4h');
    const currentPrice = await getCurrentPrice(symbol);

    if (!data15m || !data1h || !data4h || !currentPrice || data15m.length < 50) return;

    const closes15m = data15m.map(k => k[4]);
    const highs15m = data15m.map(k => k[2]);
    const lows15m = data15m.map(k => k[3]);
    const volumes15m = data15m.map(k => k[5]);

    const ema50_4h = calculateEMA(data4h.map(k => k[4]), 50);
    const macroTrend4h = currentPrice > ema50_4h[ema50_4h.length - 1] ? 'UP' : 'DOWN';

    const ema50_1h = calculateEMA(data1h.map(k => k[4]), 50);
    const macroTrend1h = currentPrice > ema50_1h[ema50_1h.length - 1] ? 'UP' : 'DOWN';

    const currentMFI = calculateMFI(highs15m, lows15m, closes15m, volumes15m).pop();
    const adxVal = calculateADX(highs15m, lows15m, closes15m);
    const stData = calculateSupertrend(highs15m, lows15m, closes15m);
    const vwapVal = calculateVWAP(highs15m, lows15m, closes15m, volumes15m);
    const currentATR = calculateATR(highs15m, lows15m, closes15m).pop();
    
    if (!currentATR || currentATR <= 0) return;

    let obv = 0; const obvArr = [0];
    for (let i = 1; i < closes15m.length; i++) { if (closes15m[i] > closes15m[i-1]) obv += volumes15m[i]; else if (closes15m[i] < closes15m[i-1]) obv -= volumes15m[i]; obvArr.push(obv); }
    const obvSlope = obvArr[obvArr.length - 1] - obvArr[obvArr.length - 5];
    
    const macdData = calculateMACD(closes15m);
    const bb = calculateBollingerBands(closes15m);
    const levels = detectSupportResistance(highs15m, lows15m, closes15m);
    
    const distToSupport = levels.support ? ((currentPrice - levels.support) / currentPrice) * 100 : 100;
    const distToResistance = levels.resistance ? ((levels.resistance - currentPrice) / currentPrice) * 100 : 100;
    const fibData = calculateFibonacciLevels(highs15m, lows15m, closes15m, macroTrend1h);

    let longScore = 0, shortScore = 0;
    if (macroTrend1h === 'UP') longScore += 25; else shortScore += 25;
    if (currentMFI > 50 && currentMFI < 80) longScore += 10; 
    if (currentMFI < 50 && currentMFI > 20) shortScore += 10;
    if (obvSlope > 0) longScore += 15; else shortScore += 15;
    if (macdData.histogram > 0) longScore += 15; else shortScore += 15;
    if (currentPrice > bb.middle) longScore += 10; else shortScore += 10;
    if (distToResistance > 1.5) longScore += 10; if (distToSupport > 1.5) shortScore += 10;
    if (macroTrend1h === 'UP' && fibData.isInGoldenZone) longScore += 15;
    if (macroTrend1h === 'DOWN' && fibData.isInGoldenZone) shortScore += 15;

    const isSupertrendUp = stData.direction === 'UP';
    const isSupertrendDown = stData.direction === 'DOWN';
    const isAboveVWAP = currentPrice > vwapVal;
    const isBelowVWAP = currentPrice < vwapVal;

    if (isSupertrendUp) longScore += 10;
    if (isSupertrendDown) shortScore += 10;
    if (isAboveVWAP) longScore += 10;
    if (isBelowVWAP) shortScore += 10;

    const isADXStrong = adxVal > 20;

    // ۲. فیلتر جهت BTC: اگر BTC صعودی است شورت نگیر، اگر نزولی است لانگ نگیر
    const isBtcAllowingLong = (btcState.trend4h === 'UP');
    const isBtcAllowingShort = (btcState.trend4h === 'DOWN');

    if (longScore >= 85 && longScore > shortScore && macroTrend1h === 'UP' && macroTrend4h === 'UP' && distToResistance >= 1.0 && fibData.isInGoldenZone && isADXStrong && isBtcAllowingLong) { 
        openNewTrade(symbol, 'buy', currentPrice, currentATR, longScore, isSupertrendUp, isAboveVWAP); 
    } 
    else if (shortScore >= 85 && shortScore > longScore && macroTrend1h === 'DOWN' && macroTrend4h === 'DOWN' && distToSupport >= 1.0 && fibData.isInGoldenZone && isADXStrong && isBtcAllowingShort) { 
        openNewTrade(symbol, 'sell', currentPrice, currentATR, shortScore, isSupertrendDown, isBelowVWAP); 
    }
}

async function runBot() {
    if (isBotRunning) return;
    isBotRunning = true;
    console.log(`[${new Date().toLocaleTimeString('fa-IR', { timeZone: 'Asia/Tehran' })}] چرخه ربات شروع شد...`);

    try {
        // آپدیت وضعیت بیت‌کوین (روند و قدرت)
        await updateBTCState();

        // ۱. بررسی معاملات فعال (شامل Time Stop و Emergency Exit)
        for (let i = activeTrades.length - 1; i >= 0; i--) {
            let t = activeTrades[i];
            const currentPrice = await getCurrentPrice(t.symbol);
            if (!currentPrice) continue;

            const isBuy = t.type === 'buy';
            
            // --- Time Stop (بستن معامله بعد از ۴۸ ساعت) ---
            if (Date.now() - t.openTimeMs > TIME_STOP_MS) {
                closeTrade(t, currentPrice, 'Time Stop (48h)');
                activeTrades.splice(i, 1);
                continue;
            }

            // --- Emergency Exit (چک پامپ BTC) ---
            // اگر معامله ما شورت است و بیت‌کوین یک پامپ قوی زده (بالای EMA و ADX بالا)، فوراً ببند
            if (!isBuy && btcState.trend15m === 'UP' && btcState.adx15m > 25) {
                closeTrade(t, currentPrice, 'Emergency Exit (BTC Pump)');
                activeTrades.splice(i, 1);
                continue;
            }

            const hitTP = isBuy ? (currentPrice >= t.tp) : (currentPrice <= t.tp);
            const hitSL = isBuy ? (currentPrice <= t.sl) : (currentPrice >= t.sl);

            if (hitSL) {
                closeTrade(t, t.sl, t.breakevenMoved ? 'Breakeven' : 'SL');
                activeTrades.splice(i, 1);
                continue;
            } else if (hitTP) {
                closeTrade(t, t.tp, 'TP');
                activeTrades.splice(i, 1);
                continue;
            }

            if (!t.breakevenMoved) {
                const moveDist = Math.abs(currentPrice - t.entry);
                const triggerDist = t.atr * 1.5;
                const isProfit = isBuy ? (currentPrice > t.entry) : (currentPrice < t.entry);
                
                if (isProfit && moveDist >= triggerDist) {
                    t.sl = isBuy ? t.entry * (1 - BREAKEVEN_BUFFER_PCT) : t.entry * (1 + BREAKEVEN_BUFFER_PCT);
                    t.breakevenMoved = true;
                    console.log(`🛡️ حد ضرر ${t.symbol} به Breakeven منتقل شد.`);
                }
            }
        }

        // ۲. بررسی سیگنال‌های جدید
        for (const symbol of SYMBOLS) {
            await checkSignalAndOpen(symbol);
        }

    } catch (error) {
        console.error('خطا در چرخه ربات:', error);
    } finally {
        isBotRunning = false;
    }
}

// ==========================================
// وب‌سرور (داشبورد نمایش وضعیت)
// ==========================================
app.get('/', (req, res) => {
    let activeTradesHtml = activeTrades.length === 0 ? '<p>هیچ معامله فعالی نیست.</p>' : activeTrades.map(t => `
        <div style="border:1px solid #ffc107; padding:10px; margin:5px 0; border-radius:5px;">
            <b>${t.symbol} (${t.type})</b> | Entry: ${t.entry} | Score: ${t.entryScore} | ST: ${t.stConfirmed?'✅':'❌'} | VWAP: ${t.vwapConfirmed?'✅':'❌'}
        </div>
    `).join('');

    let historyHtml = tradeHistory.length === 0 ? '<p>تاریخچه‌ای وجود ندارد.</p>' : tradeHistory.slice().reverse().map(t => `
        <div style="border-bottom:1px solid #333; padding:5px; color:${t.pnl > 0 ? '#00e676' : '#ff5252'};">
            <b>${t.symbol} (${t.type})</b> | PnL: ${t.pnl.toFixed(2)}$ | وضعیت: ${t.reason} | Score: ${t.entryScore} | ST: ${t.stConfirmed?'✅':'❌'} | VWAP: ${t.vwapConfirmed?'✅':'❌'}
        </div>
    `).join('');

    res.send(`
        <html dir="rtl">
        <head><meta charset="utf-8"><meta http-equiv="refresh" content="30"><title>ربات ترید ۲۴ ساعته</title></head>
        <body style="background:#0f0f1a; color:#fff; font-family:Tahoma; padding:20px; max-width:800px; margin:auto;">
            <h1 style="text-align:center; color:#00d4ff;">🤖 داشبورد ربات ترید (حالت حرفه‌ای + BTC Filter)</h1>
            
            <div style="display:flex; justify-content:space-around; background:#1a1a2e; padding:15px; border-radius:10px; margin-bottom:20px;">
                <div><b>موجودی:</b> ${balance.toFixed(2)} USDT</div>
                <div><b>کل معاملات:</b> ${totalTrades}</div>
                <div><b>نرخ برد:</b> ${totalTrades > 0 ? ((winningTrades/totalTrades)*100).toFixed(1) : 0}%</div>
            </div>

            <div style="background:#1a1a2e; padding:10px; border-radius:10px; margin-bottom:20px; font-size:12px; text-align:center;">
                <b>وضعیت بیت‌کوین:</b> روند ۴ ساعته: ${btcState.trend4h} (قدرت: ${btcState.adx4h.toFixed(1)}) | روند ۱۵ دقیقه: ${btcState.trend15m}
            </div>

            <h3 style="color:#ffc107;">⚡ معاملات فعال</h3>
            <div>${activeTradesHtml}</div>

            <h3 style="color:#00d4ff; margin-top:20px;">📜 تاریخچه معاملات</h3>
            <div style="max-height:300px; overflow-y:auto;">${historyHtml}</div>
            
            <p style="text-align:center; color:#888; font-size:12px; margin-top:20px;">آخرین بررسی سرور: ${new Date().toLocaleString('fa-IR', { timeZone: 'Asia/Tehran' })}</p>
        </body>
        </html>
    `);
});

app.listen(port, () => {
    console.log(`سرور روی پورت ${port} روشن شد.`);
    runBot(); 
    setInterval(runBot, 60 * 1000); 
});
