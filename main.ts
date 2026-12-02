// Nonogram solver: DP line propagation + probing + depth-first backtracking.
//
// One run answers a whole set of 10 puzzles. The search budget is counted in
// work (search nodes / probe trials), never in wall-clock time, so two runs
// write the same bytes. A puzzle that exhausts its budget is still answered
// in the stated format (its best-known grid, unknowns as '.'), so the run
// always finishes inside the wall budget.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const DEBUG = process.env.MAKEFUN_DEBUG === '1';

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + h).map(clue);
  const cols = lines.slice(1 + h, 1 + h + w).map(clue);
  return { w, h, rows, cols };
}

// ---------------------------------------------------------------- line solver
// Scratch buffers, reused by every line solve (a line solve is never re-entered).
const MAXN = 80;
const MAXK = 48;
const F = new Uint8Array((MAXN + 1) * (MAXK + 1));
const B = new Uint8Array((MAXN + 1) * (MAXK + 1));
const cur = new Int8Array(MAXN);
const forced = new Int8Array(MAXN);
const fillOk = new Uint8Array(MAXN);
const emptyOk = new Uint8Array(MAXN);
const diff = new Int32Array(MAXN + 1);
const prefFill = new Int32Array(MAXN + 1);

// Reads the line from `cur[0..n)`, writes the forced cells into `forced[0..n)`.
// Returns false when no placement of `clue` fits the known cells.
function solveLine(clue: number[], n: number): boolean {
  const k = clue.length;
  const W = k + 1;
  prefFill[0] = 0;
  for (let i = 0; i < n; i++) prefFill[i + 1] = prefFill[i] + (cur[i] !== EMPTY ? 1 : 0);
  const allFill = (a: number, b: number): boolean => prefFill[b] - prefFill[a] === b - a;
  const canEmpty = (i: number): boolean => cur[i] !== FILLED;

  F[0] = 1;
  for (let j = 1; j <= k; j++) F[j] = 0;
  for (let i = 1; i <= n; i++) {
    F[i * W] = canEmpty(i - 1) ? F[(i - 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (canEmpty(i - 1) && F[(i - 1) * W + j]) {
        v = 1;
      } else {
        const c = clue[j - 1];
        if (
          i >= c &&
          allFill(i - c, i) &&
          (i - c === 0 ? j === 1 : canEmpty(i - c - 1) && F[(i - c - 1) * W + j - 1])
        ) {
          v = 1;
        }
      }
      F[i * W + j] = v;
    }
  }
  if (!F[n * W + k]) return false;

  B[n * W] = 1;
  for (let j = 1; j <= k; j++) B[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    B[i * W] = canEmpty(i) ? B[(i + 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (canEmpty(i) && B[(i + 1) * W + j]) {
        v = 1;
      } else {
        const c = clue[k - j];
        if (
          i + c <= n &&
          allFill(i, i + c) &&
          (i + c === n ? j === 1 : canEmpty(i + c) && B[(i + c + 1) * W + j - 1])
        ) {
          v = 1;
        }
      }
      B[i * W + j] = v;
    }
  }

  for (let p = 0; p <= n; p++) diff[p] = 0;
  for (let p = 0; p < n; p++) {
    emptyOk[p] = 0;
    fillOk[p] = 0;
    for (let j = 0; j <= k; j++) {
      if (F[p * W + j] && B[(p + 1) * W + k - j]) {
        emptyOk[p] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      if (
        (s === 0 ? j === 0 : canEmpty(s - 1) && F[(s - 1) * W + j]) &&
        (s + c === n ? j === k - 1 : canEmpty(s + c) && B[(s + c + 1) * W + k - j - 1]) &&
        allFill(s, s + c)
      ) {
        diff[s]++;
        diff[s + c]--;
      }
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (run > 0) fillOk[p] = 1;
    if (fillOk[p] && emptyOk[p]) forced[p] = UNKNOWN;
    else if (fillOk[p]) forced[p] = FILLED;
    else if (emptyOk[p]) forced[p] = EMPTY;
    else return false;
  }
  return true;
}

// ---------------------------------------------------------------- propagation
// Status: 0 = stuck (not solved), 1 = contradiction, 2 = solved, 3 = capped.
// `seedRows`/`seedCols` seed only those lines (a child grid differs from its
// parent in those lines only); null seeds every line (a fresh grid).
// `maxSolves` caps the line solves: a trial that would cascade past it
// returns 3 (inconclusive) instead, which never forces a wrong value — a
// trial only matters when it contradicts or solves, and deep consistent
// cascades do neither. Uncapped (Infinity) for real propagation.
function propagate(
  p: Puzzle,
  grid: Int8Array,
  seedRows: number[] | null,
  seedCols: number[] | null,
  maxSolves: number = Infinity,
): { status: number; unknown: number } {
  const { w, h } = p;
  const stack: number[] = [];
  const rowIn = new Uint8Array(h);
  const colIn = new Uint8Array(w);
  let solves = 0;
  const pushRow = (r: number): void => {
    if (!rowIn[r]) {
      rowIn[r] = 1;
      stack.push(r);
    }
  };
  const pushCol = (c: number): void => {
    if (!colIn[c]) {
      colIn[c] = 1;
      stack.push(h + c);
    }
  };
  if (seedRows === null) {
    for (let r = 0; r < h; r++) pushRow(r);
  } else {
    for (const r of seedRows) pushRow(r);
  }
  if (seedCols === null) {
    for (let c = 0; c < w; c++) pushCol(c);
  } else {
    for (const c of seedCols) pushCol(c);
  }
  while (stack.length > 0) {
    const id = stack.pop()!;
    if (id < h) {
      const r = id;
      rowIn[r] = 0;
      const base = r * w;
      for (let x = 0; x < w; x++) cur[x] = grid[base + x];
      if (++solves > maxSolves) return { status: 3, unknown: -1 };
      if (!solveLine(p.rows[r], w)) return { status: 1, unknown: -1 };
      for (let x = 0; x < w; x++) {
        if (forced[x] !== UNKNOWN && grid[base + x] === UNKNOWN) {
          grid[base + x] = forced[x];
          pushCol(x);
        }
      }
    } else {
      const c = id - h;
      colIn[c] = 0;
      for (let y = 0; y < h; y++) cur[y] = grid[y * w + c];
      if (++solves > maxSolves) return { status: 3, unknown: -1 };
      if (!solveLine(p.cols[c], h)) return { status: 1, unknown: -1 };
      for (let y = 0; y < h; y++) {
        if (forced[y] !== UNKNOWN && grid[y * w + c] === UNKNOWN) {
          grid[y * w + c] = forced[y];
          pushRow(y);
        }
      }
    }
  }
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  return { status: unknown === 0 ? 2 : 0, unknown };
}

// ---------------------------------------------------------------- placements
// Counting placements of a line (capped at `cap`), from `ccur[0..n)`.
const CNT = new Int32Array((MAXN + 1) * (MAXK + 1));
const ccur = new Int8Array(MAXN);
const cpref = new Int32Array(MAXN + 1);

function countPlacements(clue: number[], n: number, cap: number): number {
  const k = clue.length;
  const W = k + 1;
  cpref[0] = 0;
  for (let i = 0; i < n; i++) cpref[i + 1] = cpref[i] + (ccur[i] !== EMPTY ? 1 : 0);
  const allFill = (a: number, b: number): boolean => cpref[b] - cpref[a] === b - a;
  const canEmpty = (i: number): boolean => ccur[i] !== FILLED;
  CNT[0] = 1;
  for (let j = 1; j <= k; j++) CNT[j] = 0;
  for (let i = 1; i <= n; i++) {
    CNT[i * W] = canEmpty(i - 1) ? CNT[(i - 1) * W] : 0;
    if (CNT[i * W] > cap) CNT[i * W] = cap;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (canEmpty(i - 1)) v += CNT[(i - 1) * W + j];
      const c = clue[j - 1];
      if (i >= c && allFill(i - c, i)) {
        if (i - c === 0) {
          if (j === 1) v += 1;
        } else if (canEmpty(i - c - 1)) {
          v += CNT[(i - c - 1) * W + j - 1];
        }
      }
      CNT[i * W + j] = v > cap ? cap : v;
    }
  }
  return CNT[n * W + k];
}

// Every placement of a line (at most `cap`), from `ecur[0..n)`, each a full
// assignment of the line's cells (FILLED / EMPTY).
const ecur = new Int8Array(MAXN);

function enumPlacements(clue: number[], n: number, cap: number): Int8Array[] {
  const k = clue.length;
  const out: Int8Array[] = [];
  const line = new Int8Array(n);
  const rec = (b: number, pos: number): void => {
    if (out.length >= cap) return;
    if (b === k) {
      for (let i = pos; i < n; i++) {
        if (ecur[i] === FILLED) return;
        line[i] = EMPTY;
      }
      out.push(line.slice());
      return;
    }
    const c = clue[b];
    let rest = 0;
    for (let j = b + 1; j < k; j++) rest += clue[j] + 1;
    for (let s = pos; s + c + rest <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) {
        if (ecur[i] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break;
      for (let i = s; i < s + c; i++) {
        if (ecur[i] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      // The cell right after a block must be empty: a separator before the
      // next block, and the tail's first cell after the last block. Without
      // this check the last block could swallow a known filled cell, and
      // without setting it the placement array keeps a stale value there.
      if (s + c < n && ecur[s + c] === FILLED) continue;
      for (let i = pos; i < s; i++) line[i] = EMPTY;
      for (let i = s; i < s + c; i++) line[i] = FILLED;
      if (s + c < n) line[s + c] = EMPTY;
      rec(b + 1, s + c + 1);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// Per-cell fill probability of a line, from `ccur[0..n)`: the fraction of the
// line's placements that fill each cell, via forward/backward placement
// counts. Returned array is reused (read it before the next call).
const FC = new Float64Array((MAXN + 1) * (MAXK + 1));
const BC = new Float64Array((MAXN + 1) * (MAXK + 1));
const probOut = new Float64Array(MAXN);
const fdiff = new Float64Array(MAXN + 1);

function lineFillProbs(clue: number[], n: number): Float64Array {
  const k = clue.length;
  const W = k + 1;
  cpref[0] = 0;
  for (let i = 0; i < n; i++) cpref[i + 1] = cpref[i] + (ccur[i] !== EMPTY ? 1 : 0);
  const allFill = (a: number, b: number): boolean => cpref[b] - cpref[a] === b - a;
  const canEmpty = (i: number): boolean => ccur[i] !== FILLED;
  FC[0] = 1;
  for (let j = 1; j <= k; j++) FC[j] = 0;
  for (let i = 1; i <= n; i++) {
    FC[i * W] = canEmpty(i - 1) ? FC[(i - 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (canEmpty(i - 1)) v += FC[(i - 1) * W + j];
      const c = clue[j - 1];
      if (i >= c && allFill(i - c, i)) {
        if (i - c === 0) {
          if (j === 1) v += 1;
        } else if (canEmpty(i - c - 1)) {
          v += FC[(i - c - 1) * W + j - 1];
        }
      }
      FC[i * W + j] = v;
    }
  }
  const total = FC[n * W + k];
  BC[n * W] = 1;
  for (let j = 1; j <= k; j++) BC[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    BC[i * W] = canEmpty(i) ? BC[(i + 1) * W] : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (canEmpty(i)) v += BC[(i + 1) * W + j];
      const c = clue[k - j];
      if (i + c <= n && allFill(i, i + c)) {
        if (i + c === n) {
          if (j === 1) v += 1;
        } else if (canEmpty(i + c)) {
          v += BC[(i + c + 1) * W + j - 1];
        }
      }
      BC[i * W + j] = v;
    }
  }
  for (let p = 0; p <= n; p++) fdiff[p] = 0;
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      if (!allFill(s, s + c)) continue;
      let fw = 0;
      if (s === 0) {
        if (j === 0) fw = 1;
      } else if (canEmpty(s - 1)) {
        fw = FC[(s - 1) * W + j];
      }
      if (fw === 0) continue;
      let bw = 0;
      if (s + c === n) {
        if (j === k - 1) bw = 1;
      } else if (canEmpty(s + c)) {
        bw = BC[(s + c + 1) * W + k - j - 1];
      }
      if (bw === 0) continue;
      const wgt = fw * bw;
      fdiff[s] += wgt;
      fdiff[s + c] -= wgt;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += fdiff[p];
    probOut[p] = total > 0 ? run / total : 0;
  }
  return probOut;
}

// Combined row+column marginals (belief-propagation style): Pr[i] is the
// row-only fill probability of cell i, Pc[i] the column-only one. A line's
// probabilities depend only on that line's own cells, so after a propagation
// only the changed lines are recomputed. The branch score of a cell is
// logit(Pr) + logit(Pc): the naive-Bayes combination of both dimensions.
function recomputeRowP(p: Puzzle, grid: Int8Array, r: number, Pr: Float64Array): void {
  const w = p.w;
  const base = r * w;
  for (let x = 0; x < w; x++) ccur[x] = grid[base + x];
  const probs = lineFillProbs(p.rows[r], w);
  for (let x = 0; x < w; x++) Pr[base + x] = probs[x];
}

function recomputeColP(p: Puzzle, grid: Int8Array, c: number, Pc: Float64Array): void {
  const w = p.w;
  for (let y = 0; y < p.h; y++) ccur[y] = grid[y * w + c];
  const probs = lineFillProbs(p.cols[c], p.h);
  for (let y = 0; y < p.h; y++) Pc[y * w + c] = probs[y];
}

const chgRow = new Uint8Array(MAXN);
const chgCol = new Uint8Array(MAXN);

// Recompute the marginals of the lines whose cells differ between `parent`
// and `child`, writing them into the child's Pr/Pc (already copies of the
// parent's). Lines that did not change keep the parent's values.
function refreshP(p: Puzzle, parent: Int8Array, child: Int8Array, Pr: Float64Array, Pc: Float64Array): void {
  const { w, h } = p;
  for (let r = 0; r < h; r++) chgRow[r] = 0;
  for (let c = 0; c < w; c++) chgCol[c] = 0;
  for (let y = 0; y < h; y++) {
    const base = y * w;
    for (let x = 0; x < w; x++) {
      if (parent[base + x] !== child[base + x]) {
        chgRow[y] = 1;
        chgCol[x] = 1;
      }
    }
  }
  for (let r = 0; r < h; r++) if (chgRow[r]) recomputeRowP(p, child, r, Pr);
  for (let c = 0; c < w; c++) if (chgCol[c]) recomputeColP(p, child, c, Pc);
}

// ---------------------------------------------------------------- search
interface State {
  nodes: number;
  budget: number;
  probe: number;
  probeBudget: number;
  exhausted: boolean;
}

// The unknown cell of the most constrained line (fewest unknowns), or -1.
function chooseCell(p: Puzzle, grid: Int8Array): number {
  const { w, h } = p;
  let bestCount = Infinity;
  let best = -1;
  for (let r = 0; r < h; r++) {
    let n = 0;
    let first = -1;
    const base = r * w;
    for (let x = 0; x < w; x++) {
      if (grid[base + x] === UNKNOWN) {
        if (first < 0) first = base + x;
        n++;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let c = 0; c < w; c++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < h; y++) {
      if (grid[y * w + c] === UNKNOWN) {
        if (first < 0) first = y * w + c;
        n++;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

interface Ctx {
  p: Puzzle;
  // Line ids (row r, column c as h + c) sorted by static placement estimate.
  lineOrder: number[];
  // Line solves allowed in one probe trial before it is called inconclusive.
  trialCap: number;
}

const rowUnk = new Int32Array(MAXN);
const colUnk = new Int32Array(MAXN);
const snap = new Int8Array(10000);

function dfs(ctx: Ctx, grid: Int8Array, Pr: Float64Array, Pc: Float64Array, depth: number, st: State): boolean {
  if (st.nodes >= st.budget || depth > 2000) {
    st.exhausted = true;
    return false;
  }
  st.nodes++;
  const { p, lineOrder } = ctx;
  const { w, h } = p;
  let total = 0;
  for (let r = 0; r < h; r++) rowUnk[r] = 0;
  for (let c = 0; c < w; c++) colUnk[c] = 0;
  for (let y = 0; y < h; y++) {
    const base = y * w;
    for (let x = 0; x < w; x++) {
      if (grid[base + x] === UNKNOWN) {
        rowUnk[y]++;
        colUnk[x]++;
        total++;
      }
    }
  }
  if (total === 0) return true;

  // Branch on the line with the fewest placements (at most 6 candidates,
  // ranked by a static estimate). A whole-line branch sets many cells at
  // once, where single-cell branching drowns on these puzzles. It is only
  // used when the remainder is small; deep in a loose puzzle its fan-out
  // explodes, so the marginal branch below takes over there.
  const clampP = (v: number): number => (v < 1e-9 ? 1e-9 : v > 1 - 1e-9 ? 1 - 1e-9 : v);
  const logit = (v: number): number => Math.log(v) - Math.log(1 - v);
  let bestId = -1;
  let bestCount = Infinity;
  let checked = 0;
  const candIds: number[] = [];
  for (const id of lineOrder) {
    const isRow = id < h;
    const unk = isRow ? rowUnk[id] : colUnk[id - h];
    if (unk === 0) continue;
    const n = isRow ? w : h;
    const clue = isRow ? p.rows[id] : p.cols[id - h];
    if (isRow) {
      const base = id * w;
      for (let x = 0; x < w; x++) ccur[x] = grid[base + x];
    } else {
      const c = id - h;
      for (let y = 0; y < h; y++) ccur[y] = grid[y * w + c];
    }
    const cnt = countPlacements(clue, n, 400);
    candIds.push(id);
    if (cnt < bestCount) {
      bestCount = cnt;
      bestId = id;
      if (cnt <= 2) break;
    }
    if (++checked >= 6) break;
  }
  if (bestId >= 0 && bestCount <= 250 && total <= 500) {
    const isRow = bestId < h;
    const idx = isRow ? bestId : bestId - h;
    const n = isRow ? w : h;
    const clue = isRow ? p.rows[idx] : p.cols[idx];
    if (isRow) {
      const base = idx * w;
      for (let x = 0; x < w; x++) ecur[x] = grid[base + x];
    } else {
      for (let y = 0; y < h; y++) ecur[y] = grid[y * w + idx];
    }
    const placements = enumPlacements(clue, n, 300);
    if (DEBUG) process.stderr.write('  line-branch depth=' + depth + ' count=' + bestCount + ' placements=' + placements.length + '\n');
    for (const pl of placements) {
      const g2 = grid.slice();
      const Pr2 = Pr.slice();
      const Pc2 = Pc.slice();
      const changed: number[] = [];
      if (isRow) {
        const base = idx * w;
        for (let x = 0; x < w; x++) {
          if (g2[base + x] === UNKNOWN) {
            g2[base + x] = pl[x];
            changed.push(x);
          }
        }
      } else {
        for (let y = 0; y < h; y++) {
          if (g2[y * w + idx] === UNKNOWN) {
            g2[y * w + idx] = pl[y];
            changed.push(y);
          }
        }
      }
      const res = isRow
        ? propagate(p, g2, [idx], changed)
        : propagate(p, g2, changed, [idx]);
      if (res.status === 1) continue;
      if (res.status === 2) {
        grid.set(g2);
        return true;
      }
      refreshP(p, grid, g2, Pr2, Pc2);
      if (dfs(ctx, g2, Pr2, Pc2, depth + 1, st)) {
        grid.set(g2);
        return true;
      }
      if (st.exhausted) return false;
    }
    return false;
  }

  // Fallback: combined-marginal single-cell branching, for lines whose
  // placement counts are all too large to enumerate. The cell with the most
  // extreme combined logit (row + column evidence) is tried at its likelier
  // value first; on loose puzzles that value is usually right, so the
  // search walks to a solution instead of guessing blind.
  let bestCell = -1;
  let bestAbs = -1;
  let bestScore = 0;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNKNOWN) continue;
    const score = logit(clampP(Pr[i])) + logit(clampP(Pc[i]));
    const a = score >= 0 ? score : -score;
    if (a > bestAbs) {
      bestAbs = a;
      bestCell = i;
      bestScore = score;
    }
  }
  if (bestCell < 0) return true;
  const bestVal = bestScore >= 0 ? FILLED : EMPTY;
  const r = Math.floor(bestCell / p.w);
  const c = bestCell % p.w;
  for (const v of [bestVal, bestVal === FILLED ? EMPTY : FILLED]) {
    const g2 = grid.slice();
    const Pr2 = Pr.slice();
    const Pc2 = Pc.slice();
    g2[bestCell] = v;
    const res = propagate(p, g2, [r], [c]);
    if (res.status === 1) continue;
    if (res.status === 2) {
      grid.set(g2);
      return true;
    }
    refreshP(p, grid, g2, Pr2, Pc2);
    if (dfs(ctx, g2, Pr2, Pc2, depth + 1, st)) {
      grid.set(g2);
      return true;
    }
    if (st.exhausted) return false;
  }
  return false;
}

// Full probing at the root: for every unknown cell whose row or column has
// changed since it was last probed, try both values; a value that
// contradicts forces the other. Cells are only re-probed after a change in
// their line, so later rounds cost far less than the first. Each trial counts
// one unit of the work budget. Returns false when the puzzle is proven
// unsolvable (never happens for a generated set).
function probe(ctx: Ctx, grid: Int8Array, st: State): boolean {
  const p = ctx.p;
  const n = p.w * p.h;
  const dirty = new Uint8Array(n);
  for (let i = 0; i < n; i++) dirty[i] = 1;
  const markDirty = (idx: number): void => {
    const r = Math.floor(idx / p.w);
    const c = idx % p.w;
    const base = r * p.w;
    for (let x = 0; x < p.w; x++) dirty[base + x] = 1;
    for (let y = 0; y < p.h; y++) dirty[y * p.w + c] = 1;
  };
  const before = new Int8Array(n);
  const maxRounds = p.w * p.h > 2600 ? 3 : 60;
  for (let round = 0; round < maxRounds; round++) {
    const roundStart = DEBUG ? Date.now() : 0;
    const roundNodes0 = st.probe;
    before.set(grid);
    const res = propagate(p, grid, null, null);
    if (res.status === 1) return false;
    if (res.status === 2) return true;
    for (let i = 0; i < n; i++) if (grid[i] !== before[i]) markDirty(i);
    if (st.probe >= st.probeBudget) {
      st.exhausted = true;
      return true;
    }
    let anyDirty = false;
    let forced = 0;
    for (let idx = 0; idx < n; idx++) {
      if (!dirty[idx] || grid[idx] !== UNKNOWN) continue;
      dirty[idx] = 0;
      anyDirty = true;
      if (st.probe >= st.probeBudget) {
        st.exhausted = true;
        return true;
      }
      const rr = Math.floor(idx / p.w);
      const cc = idx % p.w;
      st.probe++;
      const g1 = grid.slice();
      g1[idx] = FILLED;
      const r1 = propagate(p, g1, [rr], [cc], ctx.trialCap);
      if (r1.status === 2) {
        grid.set(g1);
        return true;
      }
      if (r1.status === 1) {
        grid[idx] = EMPTY;
        forced++;
        markDirty(idx);
        continue;
      }
      st.probe++;
      const g2 = grid.slice();
      g2[idx] = EMPTY;
      const r2 = propagate(p, g2, [rr], [cc], ctx.trialCap);
      if (r2.status === 2) {
        grid.set(g2);
        return true;
      }
      if (r2.status === 1) {
        grid[idx] = FILLED;
        forced++;
        markDirty(idx);
      }
    }
    if (!anyDirty || forced === 0) break;
    if (DEBUG) {
      let unk = 0;
      for (let i = 0; i < n; i++) if (grid[i] === UNKNOWN) unk++;
      process.stderr.write(
        '  probe round ' + round + ': ' + (Date.now() - roundStart) + 'ms trials=' + (st.probe - roundNodes0) + ' forced=' + forced + ' unknown=' + unk + '\n',
      );
    }
  }
  return true;
}

// Work budgets per puzzle, by cell count: {probe trials, dfs nodes}.
function budgetFor(cells: number): { probe: number; dfs: number } {
  if (cells <= 600) return { probe: 15000, dfs: 2000 };
  if (cells <= 1600) return { probe: 40000, dfs: 6000 };
  if (cells <= 2600) return { probe: 80000, dfs: 10000 };
  return { probe: 12000, dfs: 800 };
}

function solvePuzzle(p: Puzzle): { grid: Int8Array; solved: boolean; nodes: number } {
  const grid = new Int8Array(p.w * p.h);
  const b = budgetFor(p.w * p.h);
  const st: State = { nodes: 0, budget: b.dfs, probe: 0, probeBudget: b.probe, exhausted: false };
  // Static placement estimate per line: log C(slack + k, k), for ranking
  // branch candidates without counting placements first.
  const logC = (n: number, k: number): number => {
    if (k < 0 || k > n) return Infinity;
    let s = 0;
    for (let i = 1; i <= k; i++) s += Math.log(n - k + i) - Math.log(i);
    return s;
  };
  const est: { id: number; e: number }[] = [];
  for (let r = 0; r < p.h; r++) {
    const clue = p.rows[r];
    const minLen = clue.reduce((a, b) => a + b, 0) + Math.max(0, clue.length - 1);
    est.push({ id: r, e: logC(p.w - minLen + clue.length, clue.length) });
  }
  for (let c = 0; c < p.w; c++) {
    const clue = p.cols[c];
    const minLen = clue.reduce((a, b) => a + b, 0) + Math.max(0, clue.length - 1);
    est.push({ id: p.h + c, e: logC(p.h - minLen + clue.length, clue.length) });
  }
  est.sort((a, b) => a.e - b.e);
  const ctx: Ctx = { p, lineOrder: est.map((x) => x.id), trialCap: p.w * p.h > 2600 ? 60 : 200 };
  const first = propagate(p, grid, null, null);
  if (first.status === 2) return { grid, solved: true, nodes: st.nodes };
  const big = p.w * p.h > 2600;
  let ok = first.status !== 1;
  if (ok && !big && probe(ctx, grid, st)) {
    if (DEBUG) process.stderr.write('  after probe trials=' + st.probe + ' exhausted=' + st.exhausted + '\n');
    const after = propagate(p, grid, null, null);
    if (after.status === 2) return { grid, solved: true, nodes: st.nodes };
    ok = after.status === 0;
  }
  if (ok) {
    // Initial combined marginals for the search.
    const Pr = new Float64Array(p.w * p.h);
    const Pc = new Float64Array(p.w * p.h);
    for (let r = 0; r < p.h; r++) recomputeRowP(p, grid, r, Pr);
    for (let c = 0; c < p.w; c++) recomputeColP(p, grid, c, Pc);
    if (dfs(ctx, grid, Pr, Pc, 0, st)) {
      return { grid, solved: true, nodes: st.nodes };
    }
  }
  return { grid, solved: false, nodes: st.nodes };
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid, solved, nodes } = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
  if (DEBUG) {
    process.stderr.write(id + ' ' + puzzle.w + 'x' + puzzle.h + ' solved=' + solved + ' nodes=' + nodes + '\n');
  }
}
