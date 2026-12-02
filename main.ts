// Nonogram solver: exact line solving plus backtracking search.
//
// One run answers a whole set of 10 puzzles. Input: /input/<id>/puzzle.txt
// (first line "<width> <height>", then one clue line per row, then one per
// column; an empty clue is written "0"). Output: /output/<id>/solution.txt,
// one line per row, '#' for filled and '.' for empty.
//
// Method, written from scratch for this competition:
//   1. Exact line solver. For one line, a boolean dynamic program over the
//      clue blocks counts whether a placement exists with each cell empty or
//      filled, given the cells already known. A cell forced in every
//      placement is written in; a line with no placement is a contradiction.
//   2. Propagation. Solved lines are queued; when a line writes a cell, the
//      crossing line is queued again, until no line changes.
//   3. Search. When propagation stalls with cells still unknown, branch on
//      the line with the fewest unknown cells: if it has few placements,
//      try each placement in turn; otherwise try one of its cells filled
//      and then empty, most balanced cell first. Every branch propagates.
//   4. Determinism. Fixed orders everywhere, no clock, no randomness, no
//      environment-dependent choices. Search is cut off by a node budget
//      counted in work, never by wall time, so two runs write the same bytes.
//      If the budget runs out on a puzzle, the answer is still written in
//      format (unknown cells as '.'), so every instance stays answered.
//
// Only node:fs / node:path are used. Only MAKEFUN_OUTPUT_DIR (and, for
// local testing, MAKEFUN_INPUT_DIR) is read from the environment, to locate
// the directories; it never changes the bytes written.
import * as fs from "node:fs";
import * as path from "node:path";

const UNKNOWN = 2;
const EMPTY = 0;
const FILLED = 1;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || "/input";
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const IDS = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008", "i009", "i010"];

// Search nodes allowed per puzzle, counted in work (one per search call
// after propagation). A puzzle that exhausts its budget is answered with
// its propagated partial grid, unknowns as '.', so it stays in format.
// The budget scales with the puzzle's size so the whole set stays well
// inside the 60 s wall: small puzzles get a generous budget (they solve
// in a handful of nodes), large ones a small one (their exact search
// does not finish anyway, and each of their nodes costs far more).
function nodeBudgetFor(puzzle: Puzzle): number {
  const cells = puzzle.width * puzzle.height;
  const budget = Math.floor(600000 / cells);
  if (budget < 200) return 200;
  if (budget > 10000) return 10000;
  return budget;
}
// Placement counts above this are capped; a line is only enumerated when
// its capped count is at most ENUM_LIMIT placements.
const CAP = 65;
const ENUM_LIMIT = 32;

let nodesLeft = 0;

// Scratch buffers, reused (all uses are synchronous, never re-entrant).
// Sized for the largest line this competition draws (70 cells, at most
// 35 blocks in a clue; 71 is a safe bound for both).
const MAXN = 71;
const MAXK = 71;
const preE = new Int32Array(MAXN + 1);
const preF = new Int32Array(MAXN + 1);
const pref = new Uint8Array((MAXN + 1) * (MAXK + 1));
const suff = new Uint8Array((MAXN + 1) * (MAXK + 1));
const fc = new Int32Array((MAXN + 1) * (MAXK + 1));
const sc = new Int32Array((MAXN + 1) * (MAXK + 1));
const orig = new Uint8Array(MAXN);
const filledCnt = new Int32Array(MAXN);
const fillDiff = new Int32Array(MAXN + 1);
const canFillArr = new Uint8Array(MAXN);

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split(/\r?\n/).filter((l) => l.trim().length > 0);
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let i = 0; i < height; i++) {
    const parts = lines[1 + i].trim().split(/\s+/).map(Number);
    rows.push(parts.length === 1 && parts[0] === 0 ? [] : parts);
  }
  for (let j = 0; j < width; j++) {
    const parts = lines[1 + height + j].trim().split(/\s+/).map(Number);
    cols.push(parts.length === 1 && parts[0] === 0 ? [] : parts);
  }
  return { width, height, rows, cols };
}

// Exact line solve. `line` holds UNKNOWN / EMPTY / FILLED and is updated
// in place with every cell forced by the clue. Returns -1 on
// contradiction (no placement fits the known cells), 0 when nothing
// changed, 1 when at least one cell was written.
function solveLine(line: Uint8Array, clue: number[]): number {
  const n = line.length;
  const k = clue.length;
  const W = k + 1;
  orig.set(line.subarray(0, n));
  preE[0] = 0;
  preF[0] = 0;
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (orig[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (orig[i] === FILLED ? 1 : 0);
  }
  // pref[i][j]: the first j blocks fit in the first i cells with every
  // cell after the last block empty. suff[i][j]: blocks j.. fit in cells
  // i..n-1 with every cell before the first block empty.
  pref.fill(0, 0, (n + 1) * W);
  suff.fill(0, 0, (n + 1) * W);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    pref[i * W] = orig[i - 1] !== FILLED && pref[(i - 1) * W] ? 1 : 0;
  }
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (orig[i - 1] !== FILLED && pref[(i - 1) * W + j]) {
        v = 1; // cell i-1 stays empty
      } else {
        // block j-1 ends exactly at cell i-1
        const L = clue[j - 1];
        const s = i - L;
        if (s >= 0 && preE[i] - preE[s] === 0) {
          if (s === 0) {
            if (j === 1) v = 1;
          } else if (orig[s - 1] !== FILLED && pref[(s - 1) * W + j - 1]) {
            v = 1;
          }
        }
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[n * W + k]) return -1;
  suff[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[i * W + k] = orig[i] !== FILLED && suff[(i + 1) * W + k] ? 1 : 0;
  }
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (orig[i] !== FILLED && suff[(i + 1) * W + j]) {
        v = 1; // cell i stays empty
      } else {
        // block j starts exactly at cell i
        const L = clue[j];
        const e = i + L;
        if (e <= n && preE[e] - preE[i] === 0) {
          if (e === n) {
            if (j === k - 1) v = 1;
          } else if (orig[e] !== FILLED && suff[(e + 1) * W + j + 1]) {
            v = 1;
          }
        }
      }
      suff[i * W + j] = v;
    }
  }
  // A cell is forced when only one value admits a placement. Every
  // decision is read off the tables built from the line as it entered,
  // so all of them hold at once and are applied together.
  // canFill for all cells at once: for each (block, start) whose
  // placement is possible, mark its whole span in a difference array;
  // a cell is fillable exactly when some mark covers it.
  fillDiff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (preE[e] - preE[s] !== 0) continue;
      const before =
        s === 0
          ? j === 0
            ? 1
            : 0
          : orig[s - 1] !== FILLED && pref[(s - 1) * W + j]
            ? 1
            : 0;
      if (!before) continue;
      const after =
        e === n
          ? j === k - 1
            ? 1
            : 0
          : orig[e] !== FILLED && suff[(e + 1) * W + j + 1]
            ? 1
            : 0;
      if (!after) continue;
      fillDiff[s]++;
      fillDiff[e]--;
    }
  }
  let cover = 0;
  for (let c = 0; c < n; c++) {
    cover += fillDiff[c];
    canFillArr[c] = cover > 0 ? 1 : 0;
  }
  let changed = 0;
  for (let c = 0; c < n; c++) {
    if (orig[c] !== UNKNOWN) continue;
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (pref[c * W + j] && suff[(c + 1) * W + j]) {
        canEmpty = 1;
        break;
      }
    }
    const canFill = canFillArr[c];
    if (!canEmpty && !canFill) return -1;
    if (!canFill) {
      line[c] = EMPTY;
      changed = 1;
    } else if (!canEmpty) {
      line[c] = FILLED;
      changed = 1;
    }
  }
  return changed;
}

// Count placements of a line, each count capped at CAP + 1, and fill
// filledCnt[c] with the capped number of placements where cell c is
// filled. Returns the capped total number of placements (0 when the
// known cells already contradict the clue).
function countLine(line: Uint8Array, clue: number[]): number {
  const n = line.length;
  const k = clue.length;
  const W = k + 1;
  const cap = CAP + 1;
  orig.set(line.subarray(0, n));
  preE[0] = 0;
  for (let i = 0; i < n; i++) preE[i + 1] = preE[i] + (orig[i] === EMPTY ? 1 : 0);
  fc.fill(0, 0, (n + 1) * W);
  sc.fill(0, 0, (n + 1) * W);
  fc[0] = 1;
  for (let i = 1; i <= n; i++) {
    fc[i * W] = orig[i - 1] !== FILLED ? fc[(i - 1) * W] : 0;
  }
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let v = orig[i - 1] !== FILLED ? fc[(i - 1) * W + j] : 0;
      const L = clue[j - 1];
      const s = i - L;
      if (s >= 0 && preE[i] - preE[s] === 0) {
        if (s === 0) {
          if (j === 1) v += 1;
        } else if (orig[s - 1] !== FILLED) {
          v += fc[(s - 1) * W + j - 1];
        }
      }
      fc[i * W + j] = v > cap ? cap : v;
    }
  }
  const total = fc[n * W + k];
  if (total === 0) return 0;
  sc[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    sc[i * W + k] = orig[i] !== FILLED ? sc[(i + 1) * W + k] : 0;
  }
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = orig[i] !== FILLED ? sc[(i + 1) * W + j] : 0;
      const L = clue[j];
      const e = i + L;
      if (e <= n && preE[e] - preE[i] === 0) {
        if (e === n) {
          if (j === k - 1) v += 1;
        } else if (orig[e] !== FILLED) {
          v += sc[(e + 1) * W + j + 1];
        }
      }
      sc[i * W + j] = v > cap ? cap : v;
    }
  }
  filledCnt.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (preE[e] - preE[s] !== 0) continue;
      const before =
        s === 0
          ? j === 0
            ? 1
            : 0
          : orig[s - 1] !== FILLED
            ? fc[(s - 1) * W + j]
            : 0;
      if (!before) continue;
      const after =
        e === n
          ? j === k - 1
            ? 1
            : 0
          : orig[e] !== FILLED
            ? sc[(e + 1) * W + j + 1]
            : 0;
      if (!after) continue;
      const ways = before * after;
      for (let c = s; c < e; c++) {
        const sum = filledCnt[c] + ways;
        filledCnt[c] = sum > cap ? cap : sum;
      }
    }
  }
  return total;
}

// Enumerate every placement of a line that fits its known cells, in
// lexicographic order of block starts. Only called when the capped
// count says there are few. Each placement is a fresh Uint8Array of
// EMPTY / FILLED for the whole line.
function enumPlacements(line: Uint8Array, clue: number[]): Uint8Array[] {
  const n = line.length;
  const k = clue.length;
  orig.set(line.subarray(0, n));
  preE[0] = 0;
  preF[0] = 0;
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (orig[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (orig[i] === FILLED ? 1 : 0);
  }
  const out: Uint8Array[] = [];
  const cur = new Uint8Array(n);
  const place = (j: number, pos: number): void => {
    // The cell just before pos is the separator after the previous
    // block; a known filled cell there rules this whole branch out.
    // (Without this check a placement could overwrite a known filled
    // cell with empty when it is applied.) When the previous block
    // reaches the end of the line there is no separator cell.
    if (j > 0 && pos - 1 < n && orig[pos - 1] === FILLED) return;
    if (j === k) {
      // pos can be n + 1 when the last block ends at the line's end;
      // then there is no tail left to check.
      if (pos > n || preF[n] - preF[pos] === 0) out.push(cur.slice());
      return;
    }
    const L = clue[j];
    for (let s = pos; s + L <= n; s++) {
      if (preE[s + L] - preE[s] !== 0) continue;
      if (preF[s] - preF[pos] !== 0) continue;
      for (let c = s; c < s + L; c++) cur[c] = FILLED;
      place(j + 1, s + L + 1);
      for (let c = s; c < s + L; c++) cur[c] = EMPTY;
    }
  };
  place(0, 0);
  return out;
}

// Propagation with a work queue. Line ids 0..H-1 are rows, H..H+W-1 are
// columns. `initial` lists the lines to solve first; null means all.
// Returns false on contradiction.
function propagate(
  grid: Uint8Array,
  puzzle: Puzzle,
  initial: number[] | null,
): boolean {
  const { width: W, height: H } = puzzle;
  const total = H + W;
  const inQueue = new Uint8Array(total);
  const queue: number[] = [];
  const push = (id: number): void => {
    if (!inQueue[id]) {
      inQueue[id] = 1;
      queue.push(id);
    }
  };
  if (initial === null) {
    for (let i = 0; i < total; i++) push(i);
  } else {
    for (const id of initial) push(id);
  }
  const buf = new Uint8Array(Math.max(W, H));
  const old = new Uint8Array(Math.max(W, H));
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    const isRow = id < H;
    const idx = isRow ? id : id - H;
    const clue = isRow ? puzzle.rows[idx] : puzzle.cols[idx];
    const n = isRow ? W : H;
    if (isRow) {
      buf.set(grid.subarray(idx * W, idx * W + W));
    } else {
      for (let r = 0; r < H; r++) buf[r] = grid[r * W + idx];
    }
    old.set(buf.subarray(0, n));
    let hasUnknown = false;
    for (let c = 0; c < n; c++) {
      if (buf[c] === UNKNOWN) {
        hasUnknown = true;
        break;
      }
    }
    if (!hasUnknown) continue; // a settled line cannot change
    const res = solveLine(buf.subarray(0, n), clue);
    if (res < 0) return false;
    if (res === 0) continue;
    for (let c = 0; c < n; c++) {
      if (buf[c] === old[c]) continue;
      if (isRow) {
        grid[idx * W + c] = buf[c];
        push(H + c);
      } else {
        grid[c * W + idx] = buf[c];
        push(c);
      }
    }
  }
  return true;
}

// Backtracking search. The grid enters at a propagation fixpoint.
// Returns true when the grid holds a full solution.
function search(grid: Uint8Array, puzzle: Puzzle): boolean {
  const { width: W, height: H } = puzzle;
  // Pick the line with the fewest unknown cells; it is the most
  // constrained, and its placement count is at most 2 to that power.
  let bestId = -1;
  let bestUnknown = Infinity;
  const lineBuf = new Uint8Array(Math.max(W, H));
  const scanLine = (isRow: boolean, idx: number): void => {
    let unknown = 0;
    if (isRow) {
      for (let c = 0; c < W; c++) if (grid[idx * W + c] === UNKNOWN) unknown++;
    } else {
      for (let r = 0; r < H; r++) if (grid[r * W + idx] === UNKNOWN) unknown++;
    }
    if (unknown > 0 && unknown < bestUnknown) {
      bestUnknown = unknown;
      bestId = isRow ? idx : H + idx;
    }
  };
  for (let r = 0; r < H; r++) scanLine(true, r);
  for (let c = 0; c < W; c++) scanLine(false, c);
  if (bestId < 0) return true; // no unknown cell left
  if (nodesLeft <= 0) return false;
  nodesLeft--;
  const isRow = bestId < H;
  const idx = isRow ? bestId : bestId - H;
  const clue = isRow ? puzzle.rows[idx] : puzzle.cols[idx];
  const n = isRow ? W : H;
  if (isRow) {
    lineBuf.set(grid.subarray(idx * W, idx * W + W));
  } else {
    for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + idx];
  }
  const line = lineBuf.subarray(0, n);
  const total = countLine(line, clue);
  if (total === 0) return false;
  if (total <= ENUM_LIMIT) {
    // Try each placement of the most constrained line in turn.
    const placements = enumPlacements(line, clue);
    for (const p of placements) {
      const next = grid.slice();
      const dirty: number[] = [];
      for (let c = 0; c < n; c++) {
        if (isRow) {
          if (next[idx * W + c] !== p[c]) {
            next[idx * W + c] = p[c];
            dirty.push(H + c);
          }
        } else {
          if (next[c * W + idx] !== p[c]) {
            next[c * W + idx] = p[c];
            dirty.push(c);
          }
        }
      }
      if (propagate(next, puzzle, dirty) && search(next, puzzle)) {
        grid.set(next);
        return true;
      }
      if (nodesLeft <= 0) return false;
    }
    return false;
  }
  // Too many placements to enumerate: branch on the most balanced
  // unknown cell of this line, likelier value first.
  let bestCell = -1;
  let bestBalance = -1;
  let bestFilled = 0;
  for (let c = 0; c < n; c++) {
    if (line[c] !== UNKNOWN) continue;
    const f = filledCnt[c];
    const balance = Math.min(f, total - f);
    if (balance > bestBalance) {
      bestBalance = balance;
      bestCell = c;
      bestFilled = f;
    }
  }
  const order =
    bestFilled * 2 >= total ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const value of order) {
    const next = grid.slice();
    if (isRow) {
      next[idx * W + bestCell] = value;
      // Re-solve the branch line itself too: one new cell can force
      // others in the same line, not only in the crossing column.
      if (propagate(next, puzzle, [bestId, H + bestCell]) && search(next, puzzle)) {
        grid.set(next);
        return true;
      }
    } else {
      next[bestCell * W + idx] = value;
      if (propagate(next, puzzle, [bestId, bestCell]) && search(next, puzzle)) {
        grid.set(next);
        return true;
      }
    }
    if (nodesLeft <= 0) return false;
  }
  return false;
}

// Solve one puzzle. Returns the grid (UNKNOWN cells, if any remain
// after the budget runs out, are left for the caller to fill as '.').
function solvePuzzle(puzzle: Puzzle): Uint8Array {
  const { width: W, height: H } = puzzle;
  const grid = new Uint8Array(W * H).fill(UNKNOWN);
  nodesLeft = nodeBudgetFor(puzzle);
  if (propagate(grid, puzzle, null)) {
    search(grid, puzzle);
  }
  return grid;
}

function renderGrid(grid: Uint8Array, puzzle: Puzzle): string {
  const { width: W, height: H } = puzzle;
  const lines: string[] = [];
  for (let r = 0; r < H; r++) {
    let row = "";
    for (let c = 0; c < W; c++) {
      const v = grid[r * W + c];
      row += v === FILLED ? "#" : ".";
    }
    lines.push(row);
  }
  return lines.join("\n") + "\n";
}

function main(): void {
  for (const id of IDS) {
    const inFile = path.join(INPUT_DIR, id, "puzzle.txt");
    const text = fs.readFileSync(inFile, "utf8");
    const puzzle = parsePuzzle(text);
    const grid = solvePuzzle(puzzle);
    const outDir = path.join(OUTPUT_DIR, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, "solution.txt"), renderGrid(grid, puzzle), "utf8");
  }
}

main();
