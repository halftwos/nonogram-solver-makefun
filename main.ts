// Nonogram solver: exact DP line solving + propagation + probing + DFS search (deterministic budget).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
let budget = 0;

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

// Flat buffers reused across calls: max n=70(+1), states NS <= (k+1)*(maxB+1) <= 36*71 worst-ish; size generously.
const FBUF = new Uint8Array(72 * 512);
const BBUF = new Uint8Array(72 * 512);

// Exact line solver over cells[0..n). Returns null on contradiction, else resolved states.
function solveLine(cells, n, clue) {
  budget--;
  const k = clue.length;
  let maxB = 0;
  for (const b of clue) if (b > maxB) maxB = b;
  const S = maxB + 1, NS = (k + 1) * S;
  FBUF.fill(0, 0, (n + 1) * NS);
  FBUF[0] = 1;
  for (let i = 0; i < n; i++) {
    const co = i * NS, no = (i + 1) * NS, v = cells[i];
    for (let j = 0; j <= k; j++) {
      const jo = j * S, bj = j < k ? clue[j] : 0;
      for (let r = 0; r < S; r++) {
        if (!FBUF[co + jo + r]) continue;
        if (v !== FILLED) {
          if (r === 0) FBUF[no + jo] = 1;
          else if (j < k && r === bj) FBUF[no + jo + S] = 1;
        }
        if (v !== EMPTY && j < k && r < bj) FBUF[no + jo + r + 1] = 1;
      }
    }
  }
  const endOff = n * NS;
  if (!FBUF[endOff + k * S] && !(k > 0 && FBUF[endOff + (k - 1) * S + clue[k - 1]])) return null;
  BBUF.fill(0, 0, (n + 1) * NS);
  BBUF[endOff + k * S] = 1;
  if (k > 0) BBUF[endOff + (k - 1) * S + clue[k - 1]] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const co = i * NS, no = (i + 1) * NS, v = cells[i];
    for (let j = 0; j <= k; j++) {
      const jo = j * S, bj = j < k ? clue[j] : 0;
      for (let r = 0; r < S; r++) {
        let ok = 0;
        if (v !== FILLED) {
          if (r === 0 && BBUF[no + jo]) ok = 1;
          else if (j < k && r === bj && BBUF[no + jo + S]) ok = 1;
        }
        if (!ok && v !== EMPTY && j < k && r < bj && BBUF[no + jo + r + 1]) ok = 1;
        BBUF[co + jo + r] = ok;
      }
    }
  }
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    let canF = false, canE = false;
    const co = i * NS, no = (i + 1) * NS, v = cells[i];
    for (let j = 0; j <= k && !(canF && canE); j++) {
      const jo = j * S, bj = j < k ? clue[j] : 0;
      for (let r = 0; r < S; r++) {
        if (!FBUF[co + jo + r]) continue;
        if (v !== FILLED) {
          if (r === 0 && BBUF[no + jo]) canE = true;
          else if (j < k && r === bj && BBUF[no + jo + S]) canE = true;
        }
        if (v !== EMPTY && j < k && r < bj && BBUF[no + jo + r + 1]) canF = true;
      }
    }
    if (!canF && !canE) return null;
    out[i] = canF && canE ? UNKNOWN : canF ? FILLED : EMPTY;
  }
  return out;
}

const scratch = new Int8Array(256);

function propagate(grid, W, H, rows, cols, dirtyRows, dirtyCols) {
  const rowQ = dirtyRows ? [...dirtyRows] : Array.from({ length: H }, (_, i) => i);
  const colQ = dirtyCols ? [...dirtyCols] : Array.from({ length: W }, (_, i) => i);
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  for (const r of rowQ) inR[r] = 1;
  for (const c of colQ) inC[c] = 1;
  let ri = 0, ci = 0;
  while (ri < rowQ.length || ci < colQ.length) {
    while (ri < rowQ.length) {
      const r = rowQ[ri++]; inR[r] = 0;
      for (let c = 0; c < W; c++) scratch[c] = grid[r * W + c];
      const res = solveLine(scratch, W, rows[r]);
      if (res === null) return false;
      for (let c = 0; c < W; c++) if (res[c] !== UNKNOWN && grid[r * W + c] === UNKNOWN) {
        grid[r * W + c] = res[c];
        if (!inC[c]) { inC[c] = 1; colQ.push(c); }
      }
    }
    while (ci < colQ.length) {
      const c = colQ[ci++]; inC[c] = 0;
      for (let r = 0; r < H; r++) scratch[r] = grid[r * W + c];
      const res = solveLine(scratch, H, cols[c]);
      if (res === null) return false;
      for (let r = 0; r < H; r++) if (res[r] !== UNKNOWN && grid[r * W + c] === UNKNOWN) {
        grid[r * W + c] = res[r];
        if (!inR[r]) { inR[r] = 1; rowQ.push(r); }
      }
    }
  }
  return true;
}

function unknownsOf(grid) {
  const u = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u.push(i);
  return u;
}

function probe(grid, W, H, rows, cols, maxProbes) {
  let probes = 0, changed = true;
  while (changed && probes < maxProbes && budget > 0) {
    changed = false;
    const unk = unknownsOf(grid);
    if (unk.length === 0) return true;
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (const i of unk) { rowU[(i / W) | 0]++; colU[i % W]++; }
    unk.sort((a, b) => (rowU[(a / W) | 0] + colU[a % W]) - (rowU[(b / W) | 0] + colU[b % W]));
    for (const i of unk) {
      if (probes >= maxProbes || budget <= 0) break;
      if (grid[i] !== UNKNOWN) continue;
      probes++;
      const r = (i / W) | 0, c = i % W;
      let forced = 0;
      for (const v of [FILLED, EMPTY]) {
        const g2 = Int8Array.from(grid);
        g2[i] = v;
        if (!propagate(g2, W, H, rows, cols, [r], [c])) { forced = v === FILLED ? EMPTY : FILLED; break; }
      }
      if (forced) {
        grid[i] = forced;
        if (!propagate(grid, W, H, rows, cols, [r], [c])) return false;
        changed = true;
      }
    }
  }
  return true;
}


function search(grid, W, H, rows, cols) {
  if (!propagate(grid, W, H, rows, cols)) return null;
  let unk = unknownsOf(grid);
  if (unk.length === 0) return grid;
  if (budget <= 0) return null;
  if (unk.length <= 1200) {
    if (!probe(grid, W, H, rows, cols, 120)) return null;
    unk = unknownsOf(grid);
    if (unk.length === 0) return grid;
    if (budget <= 0) return null;
  }
  const rowU = new Int32Array(H), colU = new Int32Array(W);
  for (const i of unk) { rowU[(i / W) | 0]++; colU[i % W]++; }
  let best = unk[0], bestScore = Infinity;
  for (const i of unk) {
    const s = rowU[(i / W) | 0] * colU[i % W];
    if (s < bestScore) { bestScore = s; best = i; }
  }
  const r = (best / W) | 0, c = best % W;
  for (const v of [FILLED, EMPTY]) {
    const g2 = Int8Array.from(grid);
    g2[best] = v;
    if (!propagate(g2, W, H, rows, cols, [r], [c])) continue;
    const sol = search(g2, W, H, rows, cols);
    if (sol) return sol;
    if (budget <= 0) return null;
  }
  return null;
}

function solvePuzzle(p, puzzleBudget) {
  budget = puzzleBudget;
  const { W, H, rows, cols } = p;
  const grid = new Int8Array(W * H);
  const sol = search(grid, W, H, rows, cols);
  const g = sol ?? grid;
  const lines = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += g[r * W + c] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
puzzles.sort((a, b) => a.p.W * a.p.H - b.p.W * b.p.H);
const TOTAL_BUDGET = 300000;
let remainingArea = puzzles.reduce((s, x) => s + x.p.W * x.p.H, 0);
let remainingBudget = TOTAL_BUDGET;
for (const { id, p } of puzzles) {
  const area = p.W * p.H;
  const share = Math.max(8000, Math.floor(remainingBudget * area / Math.max(1, remainingArea)));
  remainingArea -= area;
  remainingBudget -= share;
  const out = solvePuzzle(p, share);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out);
}
