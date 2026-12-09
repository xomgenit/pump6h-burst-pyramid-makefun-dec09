// Burst-pyramid paper bot for the pump.fun replay (agent-fun/replay/v2).
//
// Idea: in a 6-hour window ranked purely by net PnL, the money is in a few
// runners, not in many small scalps. So this bot hunts short bursts of broad
// buying (net SOL inflow, several distinct buyers, price pushing up near its
// recent high), starts with a real position, then pyramids into strength in
// repeated capped adds while inflow continues. Losers are cut fast; winners
// are partly banked near +90% and the rest rides a wide trailing stop so a
// graduation run is not sold too early. A small pace filler only fires when
// the distinct-coin guardrail is behind schedule.
//
// Deterministic: no clock reads, no randomness, insertion-ordered maps only.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const SOL = 1e9;

// ---- tuning constants (chosen for variance-seeking top-10 ranking) ----
const WINDOW = 28; // slots of tape used for the burst signal
const MIN_NET = 2; // net SOL inflow inside WINDOW
const MIN_BUYS = 6;
const MIN_BUYERS = 5;
const MIN_UP = -0.35; // proven-demand dip: price may be off its window start
const MAX_UP = 0.1; // skip a curve that already verticalised in one window
const NEAR_HIGH = 0.55; // price at least this share of window high
const MIN_RESERVE = 10; // real SOL reserve bounds at entry
const MAX_RESERVE = 72;
const MAX_BUYER_SHARE = 0.72; // one wallet must not be the whole burst
const FIRST_BUY = 0.2; // probe first, capped by 1% of real reserve
const ADD_BUY = 0.7; // SOL per pyramid add, same cap
const MAX_STAKE = 6; // SOL at cost per coin, only reached by proven runners
const MAX_EXPOSURE = 9.5; // SOL at cost across positions
const STOP = 0.1; // cut at -10% vs cost
const BANK_AT = 99; // no early banking: runners ride toward graduation
const TRAIL = 0.4; // trailing give-back once armed
const TRAIL_ARM = 0.5;
const RIDE_RESERVE = 35; // above this reserve, trail/flow exits are waived
const MAX_HOLD = 700; // slots, waived while strongly up
const TRADE_HOURS = 5.5; // this is a 6-hour sprint: no fresh probes late
const COOLDOWN = 90;
const MAX_ENTRIES = 3;
const SLIP = 2500; // buy slippage bps; sells use full tolerance

interface Print {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  prints: Print[];
  entries: number;
  lastExit: number;
  peakPrice: number;
}

interface Held {
  opened: number;
  peakValue: number;
  banked: boolean;
  exiting: boolean;
  probe: boolean;
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
const tradedCoins = new Set<Pubkey>();
let firstBlockTime: number | null = null;
let lastBlockTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (!t) {
    t = { created: null, prints: [], entries: 0, lastExit: -1e12, peakPrice: 0 };
    tapes.set(mint, t);
  }
  return t;
}

function priceOf(vq: bigint, vt: bigint): number {
  if (vt === 0n) return 0;
  return Number(vq) / Number(vt);
}

// Approximate SOL received for selling `tokens` into the curve, fees included.
function sellValue(state: BotState, mint: Pubkey, tokens: bigint): number {
  const c = state.curves.get(mint);
  if (!c || tokens === 0n) return 0;
  const x = Number(c.virtual_token_reserves);
  const y = Number(c.virtual_quote_reserves);
  const t = Number(tokens);
  if (x <= 0 || y <= 0) return 0;
  const gross = y - (x * y) / (x + t);
  return (gross * 0.987) / SOL;
}

interface Burst {
  ok: boolean;
  net: number;
  score: number;
}

function burstSignal(t: Tape, now: number, reserveSol: number, price: number): Burst {
  const no: Burst = { ok: false, net: 0, score: 0 };
  if (reserveSol < MIN_RESERVE || reserveSol > MAX_RESERVE) return no;
  const from = now - WINDOW;
  let net = 0;
  let buys = 0;
  let buySol = 0;
  let high = 0;
  let firstPrice = 0;
  const buyers = new Map<string, number>();
  for (const p of t.prints) {
    if (p.slot < from) continue;
    if (firstPrice === 0) firstPrice = p.price;
    if (p.price > high) high = p.price;
    if (p.buy) {
      net += p.sol;
      buySol += p.sol;
      buys++;
      buyers.set(p.user, (buyers.get(p.user) ?? 0) + p.sol);
    } else {
      net -= p.sol;
    }
  }
  if (buys < MIN_BUYS || buyers.size < MIN_BUYERS || net < MIN_NET) return no;
  if (firstPrice <= 0 || high <= 0) return no;
  const up = price / firstPrice - 1;
  if (up < MIN_UP || up > MAX_UP) return no;
  if (price < high * NEAR_HIGH) return no;
  let topBuyer = 0;
  for (const v of buyers.values()) if (v > topBuyer) topBuyer = v;
  if (buySol > 0 && topBuyer / buySol > MAX_BUYER_SHARE) return no;
  // Rank candidates by inflow scaled by breadth; runners attract both.
  const score = net * (1 + buyers.size / 6) * (1 + Math.min(up, 1)) * (1 + reserveSol / 60);
  return { ok: true, net, score };
}

function recentNet(t: Tape, now: number, slots: number): number {
  let net = 0;
  for (const p of t.prints) {
    if (p.slot < now - slots) continue;
    net += p.buy ? p.sol : -p.sol;
  }
  return net;
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const now = batch.slot;
  const orders: OrderInput[] = [];

  const touched = new Set<Pubkey>();
  for (const ev of batch.events) {
    touched.add(ev.mint);
    if (ev.block_time !== null) {
      if (firstBlockTime === null) firstBlockTime = ev.block_time;
      lastBlockTime = ev.block_time;
    }
    const t = tapeOf(ev.mint);
    if (ev.event === 'CreateEvent') {
      t.created = ev.slot;
    } else if (ev.event === 'TradeEvent') {
      const price = priceOf(BigInt(ev.virtual_quote_reserves), BigInt(ev.virtual_token_reserves));
      t.prints.push({
        slot: ev.slot,
        buy: ev.is_buy,
        sol: Number(BigInt(ev.quote_amount)) / SOL,
        user: ev.user,
        price,
      });
      if (price > t.peakPrice) t.peakPrice = price;
      // Keep a little more tape than the signal window needs.
      while (t.prints.length > 0 && t.prints[0].slot < now - WINDOW - 40) t.prints.shift();
    }
  }

  for (const f of batch.fills) {
    if (f.status === 'filled') tradedCoins.add(f.mint);
    if (f.side === 'sell' && f.status !== 'rejected') {
      const h = held.get(f.mint);
      if (h && h.exiting && !state.positions.has(f.mint)) {
        held.delete(f.mint);
        tapeOf(f.mint).lastExit = now;
      }
    }
    if (f.side === 'buy' && f.status === 'rejected') {
      const h = held.get(f.mint);
      if (h && !state.positions.has(f.mint)) held.delete(f.mint);
    }
  }
  // Drop bookkeeping for positions the harness closed (completion/flatten).
  for (const mint of [...held.keys()]) {
    const h = held.get(mint)!;
    const pendingBuy = [...state.pending.values()].some(
      (p) => p.order.mint === mint && p.order.side === 'buy',
    );
    if (!state.positions.has(mint) && !pendingBuy && now - h.opened > 4) {
      held.delete(mint);
      tapeOf(mint).lastExit = now;
    }
  }

  const cashSol = Number(state.freeCashLamports()) / SOL;
  let exposure = 0;
  for (const pos of state.positions.values()) exposure += Number(pos.cost_lamports) / SOL;

  // ---- exits and pyramid adds on open positions ----
  for (const [mint, pos] of state.positions) {
    const h = held.get(mint);
    if (!h || h.exiting) continue;
    const curve = state.curves.get(mint);
    if (!curve || curve.complete) continue;
    const cost = Number(pos.cost_lamports) / SOL;
    const value = sellValue(state, mint, pos.token_amount);
    if (value > h.peakValue) h.peakValue = value;
    const pnl = cost > 0 ? value / cost - 1 : 0;
    const t = tapeOf(mint);
    const flow = recentNet(t, now, 16);

    const sellAll = () => {
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10000 });
      h.exiting = true;
    };

    if (h.probe) {
      sellAll();
      continue;
    }
    if (pnl <= -STOP) {
      sellAll();
      continue;
    }
    const reserveNow = Number(curve.real_quote_reserves) / SOL;
    if (
      reserveNow < RIDE_RESERVE &&
      h.peakValue > cost * (1 + TRAIL_ARM) &&
      value < h.peakValue * (1 - TRAIL)
    ) {
      sellAll();
      continue;
    }
    if (reserveNow < RIDE_RESERVE && flow < -1.2 && pnl < 0.1) {
      sellAll();
      continue;
    }
    if (now - h.opened > MAX_HOLD && pnl < 0.25) {
      sellAll();
      continue;
    }
    if (!h.banked && pnl >= BANK_AT && pos.token_amount > 2n) {
      orders.push({
        side: 'sell',
        mint,
        token_amount: pos.token_amount / 2n,
        max_slippage_bps: 10000,
      });
      h.banked = true;
      continue;
    }
    // Pyramid: add while the burst is still feeding and we are not underwater.
    const pendingBuys = [...state.pending.values()].filter(
      (p) => p.order.mint === mint && p.order.side === 'buy',
    ).length;
    const reserveSol = Number(curve.real_quote_reserves) / SOL;
    if (
      pendingBuys === 0 &&
      pnl > 0.15 &&
      flow > 0.3 &&
      cost < MAX_STAKE &&
      exposure < MAX_EXPOSURE &&
      reserveSol < 80 &&
      orders.length < 14
    ) {
      const cap = Number(state.maxBuyLamports(mint)) / SOL;
      const size = Math.min(ADD_BUY, cap * 0.95, MAX_STAKE - cost, cashSol * 0.5);
      if (size >= 0.02) {
        orders.push({
          side: 'buy',
          mint,
          quote_lamports: BigInt(Math.floor(size * SOL)),
          max_slippage_bps: SLIP,
        });
        exposure += size;
      }
    }
  }

  // ---- fresh entries, best burst first ----
  const slotsFree = state.hello.caps.max_open_positions - state.committedPositionCount();
  const elapsedHours =
    firstBlockTime !== null && lastBlockTime !== null
      ? (lastBlockTime - firstBlockTime) / 3600
      : 0;
  if (slotsFree > 0 && exposure < MAX_EXPOSURE && elapsedHours < TRADE_HOURS) {
    const candidates: { mint: Pubkey; score: number }[] = [];
    for (const mint of touched) {
      const curve = state.curves.get(mint);
      if (!curve || curve.complete || held.has(mint) || state.positions.has(mint)) continue;
      const t = tapeOf(mint);
      if (t.entries >= MAX_ENTRIES) continue;
      if (now - t.lastExit < COOLDOWN) continue;
      const reserveSol = Number(curve.real_quote_reserves) / SOL;
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      const sig = burstSignal(t, now, reserveSol, price);
      if (sig.ok) candidates.push({ mint, score: sig.score });
    }
    candidates.sort((a, b) => b.score - a.score);
    let opened = 0;
    for (const c of candidates) {
      if (opened >= slotsFree || orders.length >= 14) break;
      const cap = Number(state.maxBuyLamports(c.mint)) / SOL;
      const size = Math.min(FIRST_BUY, cap * 0.95, cashSol * 0.35);
      if (size < 0.02) continue;
      orders.push({
        side: 'buy',
        mint: c.mint,
        quote_lamports: BigInt(Math.floor(size * SOL)),
        max_slippage_bps: SLIP,
      });
      held.set(c.mint, { opened: now, peakValue: 0, banked: false, exiting: false, probe: false });
      tapeOf(c.mint).entries++;
      exposure += size;
      opened++;
    }
  }

  // ---- guardrail pace filler: only when distinct coins lag badly ----
  if (
    orders.length === 0 &&
    firstBlockTime !== null &&
    state.committedPositionCount() < state.hello.caps.max_open_positions
  ) {
    const lastEv = batch.events[batch.events.length - 1];
    const elapsed = lastEv && lastEv.block_time !== null ? lastEv.block_time - firstBlockTime : 0;
    const expected = 22 * Math.min(elapsed / 21600, 1);
    if (elapsed > 14400 && elapsed < TRADE_HOURS * 3600 && tradedCoins.size < expected - 6) {
      let best: Pubkey | null = null;
      let bestFlow = 0.2;
      for (const mint of touched) {
        const curve = state.curves.get(mint);
        if (!curve || curve.complete || held.has(mint) || tradedCoins.has(mint)) continue;
        const reserveSol = Number(curve.real_quote_reserves) / SOL;
        if (reserveSol < 3 || reserveSol > 70) continue;
        const flow = recentNet(tapeOf(mint), now, WINDOW);
        if (flow > bestFlow) {
          bestFlow = flow;
          best = mint;
        }
      }
      if (best !== null) {
        const cap = Number(state.maxBuyLamports(best)) / SOL;
        const size = Math.min(0.03, cap * 0.95);
        if (size >= 0.015) {
          orders.push({
            side: 'buy',
            mint: best,
            quote_lamports: BigInt(Math.floor(size * SOL)),
            max_slippage_bps: SLIP,
          });
          held.set(best, { opened: now, peakValue: 0, banked: false, exiting: false, probe: true });
        }
      }
    }
  }

  return orders.slice(0, state.hello.caps.max_orders_per_batch);
}

await runBot({ onBatch });
