// Nonogram solver: exact DP line logic + propagation, fully probing,
// belief-propagation decimation, and work-budgeted backtracking search.
// Plain JavaScript (Node 22 type-stripping safe). Node built-ins only.
// Deterministic: no clock, no randomness; every budget is counted in work units.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell states.
const UNK = 0, FILLED = 1, EMPTY = -1;

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [], cols = [];
  for (let r = 0; r < h; r++) {
    const t = (lines[1 + r] || '0').trim();
    rows.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < w; c++) {
    const t = (lines[1 + h + c] || '0').trim();
    cols.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  return { W: w, H: h, rows, cols };
}

function cluesOfGrid(grid, W, H) {
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) {
    const clue = [];
    let run = 0;
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === FILLED) run++;
      else if (run > 0) { clue.push(run); run = 0; }
    }
    if (run > 0) clue.push(run);
    rows.push(clue);
  }
  for (let c = 0; c < W; c++) {
    const clue = [];
    let run = 0;
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === FILLED) run++;
      else if (run > 0) { clue.push(run); run = 0; }
    }
    if (run > 0) clue.push(run);
    cols.push(clue);
  }
  return { rows, cols };
}

function verifyGrid(grid, pz) {
  const got = cluesOfGrid(grid, pz.W, pz.H);
  for (let r = 0; r < pz.H; r++) {
    if (got.rows[r].length !== pz.rows[r].length) return false;
    for (let i = 0; i < got.rows[r].length; i++) if (got.rows[r][i] !== pz.rows[r][i]) return false;
  }
  for (let c = 0; c < pz.W; c++) {
    if (got.cols[c].length !== pz.cols[c].length) return false;
    for (let i = 0; i < got.cols[c].length; i++) if (got.cols[c][i] !== pz.cols[c][i]) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Exact line solver (boolean forward/backward DP).
// states: Int8Array of length N (UNK/FILLED/EMPTY). clue: number[].
// Returns null on contradiction, else Int8Array forced (0 = not forced,
// FILLED / EMPTY = forced value).
// ---------------------------------------------------------------------------
function lineExact(states, clue, scratch) {
  const N = states.length, k = clue.length;
  const canF = scratch.canF, canE = scratch.canE;
  for (let i = 0; i < N; i++) {
    canF[i] = states[i] !== EMPTY ? 1 : 0;
    canE[i] = states[i] !== FILLED ? 1 : 0;
  }
  // Prefix counts of cells that cannot be filled / cannot be empty.
  const noF = scratch.noF, noE = scratch.noE;
  noF[0] = 0; noE[0] = 0;
  for (let i = 0; i < N; i++) {
    noF[i + 1] = noF[i] + (canF[i] ? 0 : 1);
    noE[i + 1] = noE[i] + (canE[i] ? 0 : 1);
  }
  const allFill = (a, b) => noF[b] - noF[a] === 0;
  const W = k + 1; // stride
  const pref = scratch.pref, suff = scratch.suff;
  pref.fill(0, 0, (N + 1) * W);
  suff.fill(0, 0, (N + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= N; i++) pref[i * W] = pref[(i - 1) * W] && canE[i - 1] ? 1 : 0;
  for (let i = 1; i <= N; i++) {
    for (let j = 1; j <= k; j++) {
      let v = (pref[(i - 1) * W + j] && canE[i - 1]) ? 1 : 0;
      const L = clue[j - 1], s = i - L;
      if (s >= 0 && allFill(s, i)) {
        if (s === 0) { if (j === 1) v = 1; }
        else if (pref[(s - 1) * W + (j - 1)] && canE[s - 1]) v = 1;
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[N * W + k]) return null;
  suff[N * W + k] = 1;
  for (let i = N - 1; i >= 0; i--) suff[i * W + k] = (suff[(i + 1) * W + k] && canE[i]) ? 1 : 0;
  for (let i = N - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = (suff[(i + 1) * W + j] && canE[i]) ? 1 : 0;
      const L = clue[j], e = i + L;
      if (e <= N && allFill(i, e)) {
        if (e === N) { if (j === k - 1) v = 1; }
        else if (suff[(e + 1) * W + (j + 1)] && canE[e]) v = 1;
      }
      suff[i * W + j] = v;
    }
  }
  // canFill via placement coverage (difference array).
  const diff = scratch.diff;
  diff.fill(0, 0, N + 1);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= N; s++) {
      if (!allFill(s, s + L)) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : (pref[(s - 1) * W + j] && canE[s - 1] ? 1 : 0);
      if (!pre) continue;
      const e = s + L;
      const suf = e === N ? (j === k - 1 ? 1 : 0) : (suff[(e + 1) * W + (j + 1)] && canE[e] ? 1 : 0);
      if (!suf) continue;
      diff[s]++; diff[e]--;
    }
  }
  const forced = scratch.forced;
  forced.fill(0, 0, N);
  let run = 0;
  for (let x = 0; x < N; x++) {
    run += diff[x];
    const cf = run > 0;
    let ce = canE[x] === 1;
    if (ce) {
      ce = false;
      for (let j = 0; j <= k; j++) {
        if (pref[x * W + j] && suff[(x + 1) * W + j]) { ce = true; break; }
      }
    }
    if (states[x] === FILLED && !cf) return null;
    if (states[x] === EMPTY && !ce) return null;
    if (!cf && !ce) return null;
    if (cf && !ce) forced[x] = FILLED;
    else if (ce && !cf) forced[x] = EMPTY;
  }
  return forced;
}

function makeScratch(maxN, maxK) {
  const W = maxK + 1;
  return {
    canF: new Uint8Array(maxN), canE: new Uint8Array(maxN),
    noF: new Int32Array(maxN + 1), noE: new Int32Array(maxN + 1),
    pref: new Uint8Array((maxN + 1) * W), suff: new Uint8Array((maxN + 1) * W),
    diff: new Int32Array(maxN + 1), forced: new Int8Array(maxN),
    fillCnt: new Int32Array(maxN + 1),
    line: new Int8Array(maxN),
  };
}

// ---------------------------------------------------------------------------
// Propagation with a dirty queue.
// Returns 1 solved, 0 stalled with unknowns left, -1 contradiction.
// ---------------------------------------------------------------------------
function propagate(grid, pz, scratch, changed) {
  const { W, H, rows, cols } = pz;
  const total = W + H;
  const inQ = new Uint8Array(total);
  const queue = [];
  if (changed !== undefined && changed !== -1) {
    // Grid is at a fixed point except for the newly set cells: only the
    // lines through those cells can have changed their line-solver input.
    // changed is one cell index, or an array of them.
    const cells = Array.isArray(changed) ? changed : [changed];
    for (const idx of cells) {
      const r0 = Math.floor(idx / W), c0 = idx % W;
      if (!inQ[r0]) { queue.push(r0); inQ[r0] = 1; }
      if (!inQ[H + c0]) { queue.push(H + c0); inQ[H + c0] = 1; }
    }
  } else {
    for (let i = 0; i < total; i++) { queue.push(i); inQ[i] = 1; }
  }
  let head = 0;
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) unknown++;
  const line = scratch.line;
  while (head < queue.length) {
    const li = queue[head++];
    inQ[li] = 0;
    let forced, clue, N;
    if (li < H) {
      N = W; clue = rows[li];
      for (let c = 0; c < W; c++) line[c] = grid[li * W + c];
    } else {
      N = H; clue = cols[li - H];
      for (let r = 0; r < H; r++) line[r] = grid[r * W + (li - H)];
    }
    forced = lineExact(line.subarray(0, N), clue, scratch);
    if (forced === null) return -1;
    for (let x = 0; x < N; x++) {
      const f = forced[x];
      if (f === 0) continue;
      let idx, cross;
      if (li < H) { idx = li * W + x; cross = H + x; }
      else { idx = x * W + (li - H); cross = x; }
      if (grid[idx] === UNK) {
        grid[idx] = f;
        unknown--;
        if (!inQ[cross]) { queue.push(cross); inQ[cross] = 1; }
      }
    }
  }
  return unknown === 0 ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Belief propagation: float forward/backward DP per line.
// q: per-cell incoming fill probability from the perpendicular factor.
// Returns Float64Array of posterior marginals for the line, or null if Z == 0.
// ---------------------------------------------------------------------------
function lineMarginals(states, clue, q, scratchF) {
  const N = states.length, k = clue.length;
  const f = scratchF.f, e = scratchF.e;
  for (let i = 0; i < N; i++) {
    if (states[i] === FILLED) { f[i] = 1; e[i] = 0; }
    else if (states[i] === EMPTY) { f[i] = 0; e[i] = 1; }
    else { let p = q[i]; if (p < 1e-3) p = 1e-3; else if (p > 1 - 1e-3) p = 1 - 1e-3; f[i] = p; e[i] = 1 - p; }
  }
  // Prefix products of f with zero counts (interval products in O(1)).
  const PF = scratchF.logF, zF = scratchF.zF;
  PF[0] = 1; zF[0] = 0;
  for (let i = 0; i < N; i++) {
    if (f[i] === 0) { PF[i + 1] = PF[i]; zF[i + 1] = zF[i] + 1; }
    else { PF[i + 1] = PF[i] * f[i]; zF[i + 1] = zF[i]; }
  }
  const prodF = (a, b) => (zF[b] - zF[a] > 0 ? 0 : PF[b] / PF[a]);
  const W = k + 1;
  const fwd = scratchF.fwd, bwd = scratchF.bwd;
  fwd.fill(0, 0, (N + 1) * W);
  bwd.fill(0, 0, (N + 1) * W);
  fwd[0] = 1;
  for (let i = 1; i <= N; i++) fwd[i * W] = fwd[(i - 1) * W] * e[i - 1];
  for (let i = 1; i <= N; i++) {
    for (let j = 1; j <= k; j++) {
      let v = fwd[(i - 1) * W + j] * e[i - 1];
      const L = clue[j - 1], s = i - L;
      if (s >= 0) {
        const pf = prodF(s, i);
        if (pf > 0) {
          if (s === 0) { if (j === 1) v += pf; }
          else v += fwd[(s - 1) * W + (j - 1)] * e[s - 1] * pf;
        }
      }
      fwd[i * W + j] = v;
    }
  }
  const Z = fwd[N * W + k];
  if (!(Z > 0) || !Number.isFinite(Z)) return null;
  bwd[N * W + k] = 1;
  for (let i = N - 1; i >= 0; i--) bwd[i * W + k] = bwd[(i + 1) * W + k] * e[i];
  for (let i = N - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = bwd[(i + 1) * W + j] * e[i];
      const L = clue[j], en = i + L;
      if (en <= N) {
        const pf = prodF(i, en);
        if (pf > 0) {
          if (en === N) { if (j === k - 1) v += pf; }
          else v += bwd[(en + 1) * W + (j + 1)] * e[en] * pf;
        }
      }
      bwd[i * W + j] = v;
    }
  }
  const marg = scratchF.marg;
  marg.fill(0, 0, N);
  const diff = scratchF.diff;
  diff.fill(0, 0, N + 1);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= N; s++) {
      const pf = prodF(s, s + L);
      if (pf === 0) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : fwd[(s - 1) * W + j] * e[s - 1];
      if (pre === 0) continue;
      const en = s + L;
      const suf = en === N ? (j === k - 1 ? 1 : 0) : bwd[(en + 1) * W + (j + 1)] * e[en];
      if (suf === 0) continue;
      const term = (pre * pf * suf) / Z;
      diff[s] += term; diff[en] -= term;
    }
  }
  let acc = 0;
  for (let x = 0; x < N; x++) {
    acc += diff[x];
    marg[x] = acc;
  }
  return marg;
}

// ---------------------------------------------------------------------------
// Enumerate the valid placements of one line (up to cap). Each placement is
// a full Int8Array of the line's cells. Built by DFS over run starts,
// pruned by the same pref/suff feasibility tables as lineExact; the leaf
// construction (runs at chosen starts, everything else empty, all known
// cells respected) guarantees every returned placement is valid.
// ---------------------------------------------------------------------------
function linePlacements(states, clue, scratch, cap) {
  const N = states.length, k = clue.length;
  const canF = scratch.canF, canE = scratch.canE;
  const noF = scratch.noF, fillCnt = scratch.fillCnt;
  fillCnt[0] = 0; noF[0] = 0;
  for (let i = 0; i < N; i++) {
    canF[i] = states[i] !== EMPTY ? 1 : 0;
    canE[i] = states[i] !== FILLED ? 1 : 0;
    fillCnt[i + 1] = fillCnt[i] + (states[i] === FILLED ? 1 : 0);
    noF[i + 1] = noF[i] + (canF[i] ? 0 : 1);
  }
  const allFill = (a, b) => noF[b] - noF[a] === 0;
  const W = k + 1;
  const pref = scratch.pref, suff = scratch.suff;
  pref.fill(0, 0, (N + 1) * W);
  suff.fill(0, 0, (N + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= N; i++) pref[i * W] = pref[(i - 1) * W] && canE[i - 1] ? 1 : 0;
  for (let i = 1; i <= N; i++) {
    for (let j = 1; j <= k; j++) {
      let v = (pref[(i - 1) * W + j] && canE[i - 1]) ? 1 : 0;
      const L = clue[j - 1], s = i - L;
      if (s >= 0 && allFill(s, i)) {
        if (s === 0) { if (j === 1) v = 1; }
        else if (pref[(s - 1) * W + (j - 1)] && canE[s - 1]) v = 1;
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[N * W + k]) return [];
  suff[N * W + k] = 1;
  for (let i = N - 1; i >= 0; i--) suff[i * W + k] = (suff[(i + 1) * W + k] && canE[i]) ? 1 : 0;
  for (let i = N - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = (suff[(i + 1) * W + j] && canE[i]) ? 1 : 0;
      const L = clue[j], e = i + L;
      if (e <= N && allFill(i, e)) {
        if (e === N) { if (j === k - 1) v = 1; }
        else if (suff[(e + 1) * W + (j + 1)] && canE[e]) v = 1;
      }
      suff[i * W + j] = v;
    }
  }
  const out = [];
  const cur = new Int8Array(N);
  function rec(j, pos) {
    if (out.length >= cap) return;
    if (j === k) {
      // Tail [pos..N) must contain no known FILLED cell; pos can be N+1
      // when the last run ends exactly at the line end (empty tail).
      if (pos <= N && fillCnt[N] - fillCnt[pos] > 0) return;
      for (let i = pos; i < N; i++) cur[i] = EMPTY;
      out.push(Int8Array.from(cur));
      return;
    }
    const L = clue[j];
    for (let s = pos; s + L <= N; s++) {
      if (fillCnt[s] - fillCnt[pos] > 0) break; // known FILLED in the gap
      const pre = s === 0 ? (j === 0 ? 1 : 0) : (pref[(s - 1) * W + j] && canE[s - 1] ? 1 : 0);
      if (!pre) continue;
      if (!allFill(s, s + L)) continue;
      const e = s + L;
      const suf = e === N ? (j === k - 1 ? 1 : 0) : (suff[(e + 1) * W + (j + 1)] && canE[e] ? 1 : 0);
      if (!suf) continue;
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let t = s; t < e; t++) cur[t] = FILLED;
      if (e < N) cur[e] = EMPTY;
      rec(j + 1, e + 1);
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out;
}

// Pick the ambiguous line with the fewest valid placements (cap 33) and
// order its placements by agreement with the BP marginals (most likely
// first). Returns null when every ambiguous line has more than 32
// placements. Deterministic: rows scanned before columns, ties keep the
// first line found, placement order is fixed.
function pickLineBranch(grid, pz, scratch, marg) {
  const { W, H, rows, cols } = pz;
  const line = scratch.line;
  let best = null;
  const consider = (isRow, idx, N, clue) => {
    let unk = 0;
    if (isRow) { for (let c = 0; c < W; c++) { line[c] = grid[idx * W + c]; if (line[c] === UNK) unk++; } }
    else { for (let r = 0; r < H; r++) { line[r] = grid[r * W + idx]; if (line[r] === UNK) unk++; } }
    if (unk === 0) return;
    const cap = best ? best.placements.length : 33;
    const pls = linePlacements(line.subarray(0, N), clue, scratch, cap);
    if (pls.length === 0 || (best && pls.length >= best.placements.length)) return;
    best = { isRow, idx, placements: pls };
  };
  for (let r = 0; r < H; r++) { consider(true, r, W, rows[r]); if (best && best.placements.length <= 2) return orderPlacements(best, grid, pz, marg); }
  for (let c = 0; c < W; c++) { consider(false, c, H, cols[c]); if (best && best.placements.length <= 2) break; }
  if (!best || best.placements.length > 32) return null;
  return orderPlacements(best, grid, pz, marg);
}

function orderPlacements(best, grid, pz, marg) {
  if (!marg) return best;
  const { W } = pz;
  const scored = best.placements.map((pl) => {
    let s = 0;
    for (let x = 0; x < pl.length; x++) {
      const idx = best.isRow ? best.idx * W + x : x * W + best.idx;
      const p = marg[idx];
      const q = p < 1e-6 ? 1e-6 : p > 1 - 1e-6 ? 1 - 1e-6 : p;
      s += pl[x] === FILLED ? Math.log(q) : Math.log(1 - q);
    }
    return { pl, s };
  });
  scored.sort((a, b) => b.s - a.s);
  best.placements = scored.map((e) => e.pl);
  return best;
}

function makeScratchF(maxN, maxK) {
  const W = maxK + 1;
  return {
    f: new Float64Array(maxN), e: new Float64Array(maxN),
    logF: new Float64Array(maxN + 1), zF: new Int32Array(maxN + 1),
    fwd: new Float64Array((maxN + 1) * W), bwd: new Float64Array((maxN + 1) * W),
    marg: new Float64Array(maxN), diff: new Float64Array(maxN + 1),
    q: new Float64Array(maxN),
  };
}

// ---------------------------------------------------------------------------
// BP over the whole grid. init (optional): {row, col} message arrays from a
// parent search node to warm-start from. Returns {marg, row, col} or null.
// ---------------------------------------------------------------------------
function bpMarginals(grid, pz, scratch, scratchF, rounds, damp, init) {
  const { W, H, rows, cols } = pz;
  const n = W * H;
  const rowMsg = init ? Float64Array.from(init.row) : new Float64Array(n).fill(0.5);
  const colMsg = init ? Float64Array.from(init.col) : new Float64Array(n).fill(0.5);
  const line = scratch.line;
  const q = scratchF.q;
  // Clamp incoming beliefs here so the cavity correction below uses the
  // same values lineMarginals uses (it clamps identically).
  const clampQ = (v) => (v < 1e-3 ? 1e-3 : v > 1 - 1e-3 ? 1 - 1e-3 : v);
  for (let round = 0; round < rounds; round++) {
    let maxDelta = 0;
    // Rows, using column messages as incoming beliefs.
    for (let r = 0; r < H; r++) {
      let unk = 0;
      for (let c = 0; c < W; c++) { line[c] = grid[r * W + c]; if (line[c] === UNK) unk++; q[c] = clampQ(colMsg[r * W + c]); }
      if (unk === 0) continue; // decided line: its messages are never used
      const m = lineMarginals(line.subarray(0, W), rows[r], q, scratchF);
      if (m === null) return null;
      for (let c = 0; c < W; c++) {
        const idx = r * W + c;
        // Cavity message: the line's opinion about this cell, excluding
        // the cell's own incoming belief (which lineMarginals included).
        const mx = m[c];
        let msg;
        if (mx <= 0) msg = 0;
        else if (mx >= 1) msg = 1;
        else {
          const qx = q[c];
          const rr = (mx * (1 - qx)) / (qx * (1 - mx));
          msg = rr / (1 + rr);
        }
        const nm = damp * rowMsg[idx] + (1 - damp) * msg;
        const d = nm > rowMsg[idx] ? nm - rowMsg[idx] : rowMsg[idx] - nm;
        if (d > maxDelta) maxDelta = d;
        rowMsg[idx] = nm;
      }
    }
    // Columns, using (updated) row messages.
    for (let c = 0; c < W; c++) {
      let unk = 0;
      for (let r = 0; r < H; r++) { line[r] = grid[r * W + c]; if (line[r] === UNK) unk++; q[r] = clampQ(rowMsg[r * W + c]); }
      if (unk === 0) continue;
      const m = lineMarginals(line.subarray(0, H), cols[c], q, scratchF);
      if (m === null) return null;
      for (let r = 0; r < H; r++) {
        const idx = r * W + c;
        const mx = m[r];
        let msg;
        if (mx <= 0) msg = 0;
        else if (mx >= 1) msg = 1;
        else {
          const qx = q[r];
          const rr = (mx * (1 - qx)) / (qx * (1 - mx));
          msg = rr / (1 + rr);
        }
        const nm = damp * colMsg[idx] + (1 - damp) * msg;
        const d = nm > colMsg[idx] ? nm - colMsg[idx] : colMsg[idx] - nm;
        if (d > maxDelta) maxDelta = d;
        colMsg[idx] = nm;
      }
    }
    if (maxDelta < 0.01) break; // converged
  }
  const out = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    if (grid[i] !== UNK) { out[i] = grid[i] === FILLED ? 1 : 0; continue; }
    const a = rowMsg[i], b = colMsg[i];
    const num = a * b, den = num + (1 - a) * (1 - b);
    out[i] = den > 0 ? num / den : 0.5;
  }
  return { marg: out, row: rowMsg, col: colMsg };
}

// ---------------------------------------------------------------------------
// Probing: try each unknown cell of the shortest ambiguous lines both ways.
// Commits any cell forced by a contradiction. Returns number committed.
// ---------------------------------------------------------------------------
function probeOnce(grid, pz, scratch, budget) {
  const { W, H, rows, cols } = pz;
  // Find shortest ambiguous lines (fewest unknowns, > 0).
  const lineInfo = [];
  for (let r = 0; r < H; r++) {
    let u = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === UNK) u++;
    if (u > 0) lineInfo.push({ isRow: true, idx: r, u });
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === UNK) u++;
    if (u > 0) lineInfo.push({ isRow: false, idx: c, u });
  }
  if (lineInfo.length === 0) return 0;
  lineInfo.sort((a, b) => a.u - b.u);
  const cells = [];
  const seen = new Set();
  for (const li of lineInfo) {
    if (cells.length >= budget.maxCells) break;
    if (li.isRow) {
      for (let c = 0; c < W; c++) {
        const id = li.idx * W + c;
        if (grid[id] === UNK && !seen.has(id)) { seen.add(id); cells.push(id); }
      }
    } else {
      for (let r = 0; r < H; r++) {
        const id = r * W + li.idx;
        if (grid[id] === UNK && !seen.has(id)) { seen.add(id); cells.push(id); }
      }
    }
    if (lineInfo.indexOf(li) >= 1) break; // at most the 2 shortest lines
  }
  let committed = 0;
  const trial = new Int8Array(grid.length);
  for (const id of cells) {
    if (grid[id] !== UNK) continue;
    // Try FILLED.
    trial.set(grid);
    trial[id] = FILLED;
    const rF = propagate(trial, pz, scratch, id);
    if (rF === -1) {
      grid[id] = EMPTY; committed++;
      if (propagate(grid, pz, scratch) === -1) return committed; // restore fixed point
      continue;
    }
    // Try EMPTY.
    trial.set(grid);
    trial[id] = EMPTY;
    const rE = propagate(trial, pz, scratch, id);
    if (rE === -1) {
      grid[id] = FILLED; committed++;
      if (propagate(grid, pz, scratch) === -1) return committed; // restore fixed point
      continue;
    }
  }
  if (committed > 0) propagate(grid, pz, scratch);
  return committed;
}

// Backtracking search guided by fresh BP marginals at every node.
// Every decision is a branch in this recursion, so a wrong BP-guided guess
// is undone by ordinary backtracking. Returns 1 solved, 0 budget
// exhausted, -1 no solution under this branch.
function search(grid, pz, scratch, scratchF, budget, depth, bpState, changed) {
  budget.nodes++;
  budget.global.nodes++;
  if (budget.nodes > budget.nodeCap || budget.global.nodes > budget.global.cap) return 0;
  const r = propagate(grid, pz, scratch, changed);
  if (r === 1) return verifyGrid(grid, pz) ? 1 : -1;
  if (r === -1) return -1;
  // Refresh BP periodically (root, or every 4th level). Between refreshes
  // the parent's marginals guide branching; they go stale by only a few
  // decisions, which costs far less than a BP run per node.
  if (!bpState || depth - bpState.depth >= 4) {
    const bp = bpMarginals(grid, pz, scratch, scratchF, 30, 0.5, bpState ? { row: bpState.bp.row, col: bpState.bp.col } : null);
    if (bp) bpState = { bp, depth };
    else bpState = null;
  }
  const bp = bpState ? bpState.bp : null;
  const marg = bp ? bp.marg : null;
  const { W, H } = pz;
  // --- Agreement decimation: fix cells where the row and column cavity
  // messages independently agree to >= 0.99 (or <= 0.01). Small batches:
  // a wrong cell in the batch fails the subtree, which then falls back to
  // ordinary single-cell branching on the unbatched grid.
  if (bp) {
    const batch = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNK) continue;
      const a = bp.row[i], b = bp.col[i];
      if (a >= 0.99 && b >= 0.99) batch.push({ i, v: FILLED, cert: a < b ? a : b });
      else if (a <= 0.01 && b <= 0.01) batch.push({ i, v: EMPTY, cert: a < b ? 1 - b : 1 - a });
    }
    if (batch.length > 0) {
      batch.sort((x, y) => y.cert - x.cert);
      const take = batch.slice(0, 16);
      const grid2 = new Int8Array(grid);
      for (const cd of take) grid2[cd.i] = cd.v;
      const pr = propagate(grid2, pz, scratch, take.map((cd) => cd.i));
      if (pr === 1) {
        if (verifyGrid(grid2, pz)) { grid.set(grid2); return 1; }
      } else if (pr === 0) {
        const res = search(grid2, pz, scratch, scratchF, budget, depth + 1, bpState, -1);
        if (res === 1) { grid.set(grid2); return 1; }
        if (res === 0) return 0;
        // res === -1: the batch (or something below it) was wrong; fall
        // through to single-cell branching on the unbatched grid.
      }
      // pr === -1: the batch contradicted outright; same fallback.
    }
  }
  // --- Line-placement branching: branch on the ambiguous line with the
  // fewest valid placements. One branch decides the whole line, which is
  // far stronger than one cell when propagation has stalled.
  const lb = pickLineBranch(grid, pz, scratch, marg);
  if (lb) {
    for (const pl of lb.placements) {
      const copy = new Int8Array(grid);
      const changedCells = [];
      if (lb.isRow) {
        for (let x = 0; x < pl.length; x++) {
          const idx = lb.idx * W + x;
          if (grid[idx] === UNK) changedCells.push(idx);
          copy[idx] = pl[x];
        }
      } else {
        for (let x = 0; x < pl.length; x++) {
          const idx = x * W + lb.idx;
          if (grid[idx] === UNK) changedCells.push(idx);
          copy[idx] = pl[x];
        }
      }
      const res = search(copy, pz, scratch, scratchF, budget, depth + 1, bpState, changedCells);
      if (res === 1) { grid.set(copy); return 1; }
      if (res === 0) return 0;
    }
    return -1;
  }
  let best = -1, bestScore = -1, bestP = 0.5;
  if (marg) {
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNK) continue;
      const s = Math.abs(marg[i] - 0.5);
      if (s > bestScore) { bestScore = s; best = i; bestP = marg[i]; }
    }
  }
  if (best === -1) {
    let bestU = Infinity;
    for (let r2 = 0; r2 < H; r2++) {
      let u = 0, first = -1;
      for (let c = 0; c < W; c++) if (grid[r2 * W + c] === UNK) { if (first < 0) first = r2 * W + c; u++; }
      if (u > 0 && u < bestU) { bestU = u; best = first; }
    }
    for (let c = 0; c < W; c++) {
      let u = 0, first = -1;
      for (let r2 = 0; r2 < H; r2++) if (grid[r2 * W + c] === UNK) { if (first < 0) first = r2 * W + c; u++; }
      if (u > 0 && u < bestU) { bestU = u; best = first; }
    }
  }
  if (best === -1) return -1;
  const order = bestP >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const copy = new Int8Array(grid);
    copy[best] = v;
    const res = search(copy, pz, scratch, scratchF, budget, depth + 1, bpState, best);
    if (res === 1) { grid.set(copy); return 1; }
    if (res === 0) return 0; // budget exhausted: unwind
  }
  return -1;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Returns { grid, solved, stats }.
// ---------------------------------------------------------------------------
function solvePuzzle(pz, budget) {
  const { W, H } = pz;
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const c of pz.rows) maxK = Math.max(maxK, c.length);
  for (const c of pz.cols) maxK = Math.max(maxK, c.length);
  const scratch = makeScratch(maxN, maxK);
  const scratchF = makeScratchF(maxN, maxK);
  const grid = new Int8Array(W * H);
  const stats = { phase: 'propagate', decRounds: 0, probes: 0, nodes: 0 };

  let r = propagate(grid, pz, scratch);
  if (r === 1) { stats.phase = 'propagate'; return finish(grid, pz, stats); }
  if (r === -1) { stats.phase = 'contradiction'; return finish(grid, pz, stats); }

  // Probing rounds (sound: only commits cells forced by contradiction).
  const probeCells = W * H >= 3600 ? 24 : 48;
  for (let p = 0; p < 2; p++) {
    const c = probeOnce(grid, pz, scratch, { maxCells: probeCells });
    stats.probes += c;
    if (c === 0) break;
    const pr = propagate(grid, pz, scratch);
    if (pr === 1) { stats.phase = 'probing'; return finish(grid, pz, stats); }
    if (pr === -1) break;
  }

  // BP-guided backtracking search.
  const localBudget = { nodes: 0, nodeCap: budget.nodeCap, global: budget.global };
  const res = search(grid, pz, scratch, scratchF, localBudget, 0, null, -1);
  stats.nodes = localBudget.nodes;
  if (res === 1) { stats.phase = 'bp-dfs'; return finish(grid, pz, stats); }
  stats.phase = res === 0 ? 'budget-exhausted' : 'dfs-no-solution';
  return finish(grid, pz, stats);
}

function finish(grid, pz, stats) {
  const solved = verifyGrid(grid, pz);
  return { grid, solved, stats };
}

// ---------------------------------------------------------------------------
// Main: solve every instance in the input dir, write solution.txt per id.
// ---------------------------------------------------------------------------
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort().filter((id) => id.startsWith('i'));
  const global = { nodes: 0, cap: 650 };
  for (const id of ids) {
    let pz;
    try {
      pz = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    } catch {
      continue;
    }
    // Node caps measured against all four 10-puzzle sets run locally
    // (practice + 3 fresh draws): the hardest SOLVED puzzle used 123
    // nodes (practice i008, 60x67) and the hardest solved small puzzle
    // 44 (fresh set 1 i005, 49x46), so 150/60 keeps every solved puzzle
    // solved with headroom while a pathological big puzzle fails fast:
    // a 150-node big burner costs ~6.5s instead of ~13s at 300 nodes
    // (fresh set 2: 33.3s -> ~21s wall). The global cap bounds the
    // whole set to 650 nodes: above the worst observed set total under
    // these caps (466, fresh set 2 with two burners) and enough for a
    // 3-burner set plus a hard late puzzle, but low enough that even
    // four burners cannot push the wall near 60s. A timeout scores 0
    // for the whole set, so an unsolved hard puzzle (900k/800k) beats
    // a timeout.
    const nodeCap = pz.W * pz.H >= 3600 ? 150 : 60;
    const { grid, solved } = solvePuzzle(pz, { nodeCap, global });
    const lines = [];
    for (let r = 0; r < pz.H; r++) {
      let s = '';
      for (let c = 0; c < pz.W; c++) s += grid[r * pz.W + c] === FILLED ? '#' : '.';
      lines.push(s);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
