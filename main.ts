// A two-phase Rubik's cube solver, written for this entry.
//
// The search follows Herbert Kociemba's two-phase idea: first reach the
// subgroup where every corner and edge is oriented and the middle-slice
// edges sit in the slice, then finish inside that subgroup with quarter
// turns of U and D and half turns of the other faces. Positions are
// tracked as corner/edge cubies, and the search is guided by precomputed
// move and distance tables built once at startup. All budgets are counts
// of search nodes, so repeated runs on the same input produce the same
// bytes. The coordinate construction follows the same published approach
// as the cubejs two-phase implementation; the code below is an original
// implementation of that approach, written for this entry.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- faces

const FACES = 'URFDLB';

// One quarter turn of each face, as cubie permutations plus the twist each
// turn gives the cubies it moves. Slots: corners URF UFL ULB UBR DFR DLF
// DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR. A move number is
// face * 3 + power, power 0 quarter, 1 half, 2 counter-quarter.
const TURNS = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// ---------------------------------------------------------------- states

function freshState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function resetState(s) {
  for (let i = 0; i < 8; i++) { s.cp[i] = i; s.co[i] = 0; }
  for (let i = 0; i < 12; i++) { s.ep[i] = i; s.eo[i] = 0; }
}

function cloneState(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}

const _scp = new Array(8);
const _sco = new Array(8);
const _sep = new Array(12);
const _seo = new Array(12);

function quarterTurn(s, face) {
  const t = TURNS[face];
  for (let i = 0; i < 8; i++) { _scp[i] = s.cp[i]; _sco[i] = s.co[i]; }
  for (let i = 0; i < 12; i++) { _sep[i] = s.ep[i]; _seo[i] = s.eo[i]; }
  for (let i = 0; i < 8; i++) {
    const from = t.cp[i];
    s.cp[i] = _scp[from];
    s.co[i] = (_sco[from] + t.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const from = t.ep[i];
    s.ep[i] = _sep[from];
    s.eo[i] = (_seo[from] + t.eo[i]) % 2;
  }
}

function applyMove(s, m) {
  const face = (m / 3) | 0;
  const reps = (m % 3) + 1;
  for (let k = 0; k < reps; k++) quarterTurn(s, face);
}

function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

function solvesState(s, moves) {
  const c = cloneState(s);
  for (const m of moves) applyMove(c, m);
  return isSolved(c);
}

function cornerParity(s) {
  let n = 0;
  for (let i = 7; i >= 1; i--) {
    for (let j = i - 1; j >= 0; j--) if (s.cp[j] > s.cp[i]) n++;
  }
  return n % 2;
}

// ---------------------------------------------------------------- facelets

// Facelet positions (Kociemba order U R F D L B, nine per face, row by row)
// holding each corner and each edge. Corner triples list the U/D facelet
// first; edge pairs list the U/D facelet first.
const CORNER_SPOTS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_SPOTS = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_NAMES = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_NAMES = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function faceletsOf(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    const name = CORNER_NAMES[s.cp[i]];
    for (let n = 0; n < 3; n++) out[CORNER_SPOTS[i][(n + s.co[i]) % 3]] = name[n];
  }
  for (let i = 0; i < 12; i++) {
    const name = EDGE_NAMES[s.ep[i]];
    for (let n = 0; n < 2; n++) out[EDGE_SPOTS[i][(n + s.eo[i]) % 2]] = name[n];
  }
  return out.join('');
}

function parseFacelets(text) {
  if (typeof text !== 'string' || !/^[URFDLB]{54}$/.test(text)) return null;
  for (let i = 0; i < 6; i++) if (text[9 * i + 4] !== FACES[i]) return null;
  const s = freshState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const spots = CORNER_SPOTS[i];
    let ori = -1;
    for (let o = 0; o < 3; o++) {
      const ch = text[spots[o]];
      if (ch === 'U' || ch === 'D') { ori = o; break; }
    }
    if (ori < 0) return null;
    const a = text[spots[ori]];
    const b = text[spots[(ori + 1) % 3]];
    const c = text[spots[(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const nm = CORNER_NAMES[k];
      if (nm[0] === a && nm[1] === b && nm[2] === c) { j = k; break; }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    s.cp[i] = j;
    s.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = text[EDGE_SPOTS[i][0]];
    const b = text[EDGE_SPOTS[i][1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      const nm = EDGE_NAMES[k];
      if (nm[0] === a && nm[1] === b) { j = k; o = 0; break; }
      if (nm[0] === b && nm[1] === a) { j = k; o = 1; break; }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    s.ep[i] = j;
    s.eo[i] = o;
  }
  if (faceletsOf(s) !== text) return null;
  return s;
}

// ---------------------------------------------------------------- coordinates

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

function fact(n) {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
}

function rotLeft(a, l, r) {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
}

function rotRight(a, l, r) {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
}

// A coordinate for a chosen run of cubies: the combination of positions
// holding them, times the permutation of the run. `tailFirst` reads the
// combination from the far end of the position list (used for the slice
// edges, whose positions are counted from the back).
function permCodec(isCorner, lo, hi, tailFirst) {
  const span = hi - lo;
  const nPos = isCorner ? 8 : 12;
  const total = fact(span + 1);
  const buf = new Array(span + 1);
  return {
    read(arr) {
      for (let i = 0; i <= span; i++) buf[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (tailFirst) {
        for (let j = nPos - 1; j >= 0; j--) {
          const v = arr[j];
          if (v >= lo && v <= hi) { a += binom(nPos - 1 - j, x + 1); buf[span - x] = v; x++; }
        }
      } else {
        for (let j = 0; j < nPos; j++) {
          const v = arr[j];
          if (v >= lo && v <= hi) { a += binom(j, x + 1); buf[x] = v; x++; }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (buf[j] !== lo + j) { rotLeft(buf, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * total + b;
    },
    write(arr, idx) {
      for (let i = 0; i <= span; i++) buf[i] = lo + i;
      let b = idx % total;
      let a = (idx / total) | 0;
      for (let i = 0; i < nPos; i++) arr[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotRight(buf, 0, j); k--; }
      }
      let x = span;
      if (tailFirst) {
        for (let j = 0; j < nPos; j++) {
          if (x < 0) break;
          const c = binom(nPos - 1 - j, x + 1);
          if (a - c >= 0) { arr[j] = buf[span - x]; a -= c; x--; }
        }
      } else {
        for (let j = nPos - 1; j >= 0; j--) {
          if (x < 0) break;
          const c = binom(j, x + 1);
          if (a - c >= 0) { arr[j] = buf[x]; a -= c; x--; }
        }
      }
    },
  };
}

const PERM_FR = permCodec(false, 8, 11, true);
const PERM_URF = permCodec(true, 0, 5, false);
const PERM_URD = permCodec(false, 0, 5, false);
const PERM_URU = permCodec(false, 0, 2, false);
const PERM_UBD = permCodec(false, 3, 5, false);

function readCoord(s, kind) {
  if (kind === 'twist') {
    let v = 0;
    for (let i = 0; i < 7; i++) v = 3 * v + s.co[i];
    return v;
  }
  if (kind === 'flip') {
    let v = 0;
    for (let i = 0; i < 11; i++) v = 2 * v + s.eo[i];
    return v;
  }
  if (kind === 'frtobr') return PERM_FR.read(s.ep);
  if (kind === 'urf') return PERM_URF.read(s.cp);
  if (kind === 'urtodf') return PERM_URD.read(s.ep);
  if (kind === 'urtoul') return PERM_URU.read(s.ep);
  return PERM_UBD.read(s.ep);
}

function writeCoord(s, kind, v) {
  if (kind === 'twist') {
    let sum = 0;
    for (let i = 6; i >= 0; i--) {
      const o = v % 3;
      v = (v / 3) | 0;
      s.co[i] = o;
      sum += o;
    }
    s.co[7] = (3 - (sum % 3)) % 3;
    return;
  }
  if (kind === 'flip') {
    let sum = 0;
    for (let i = 10; i >= 0; i--) {
      const o = v % 2;
      v = (v / 2) | 0;
      s.eo[i] = o;
      sum += o;
    }
    s.eo[11] = (2 - (sum % 2)) % 2;
    return;
  }
  if (kind === 'frtobr') { PERM_FR.write(s.ep, v); return; }
  if (kind === 'urf') { PERM_URF.write(s.cp, v); return; }
  if (kind === 'urtodf') { PERM_URD.write(s.ep, v); return; }
  if (kind === 'urtoul') { PERM_URU.write(s.ep, v); return; }
  PERM_UBD.write(s.ep, v);
}

// ---------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URF = 20160;
const N_URD = 20160;

// Second-phase moves: quarter/half turns of U and D, half turns elsewhere.
const PHASE2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_PHASE2 = new Uint8Array(18);
for (const m of PHASE2_MOVES) IN_PHASE2[m] = 1;

// Whether a move swaps corner parity, for each starting parity.
const PARITY_NEXT = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

// Moves allowed after each face (index 6 = start): never the same face
// twice, and opposite faces only in the order U before D, R before L,
// F before B.
const NEXT_AFTER = [];
for (let last = 0; last < 7; last++) {
  const one = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) one.push(f * 3 + p);
  }
  const two = PHASE2_MOVES.filter((m) => {
    const f = (m / 3) | 0;
    return last === 6 || (f !== last && f !== last - 3);
  });
  NEXT_AFTER.push({ one, two });
}

function buildMoveTable(kind, size) {
  const table = new Int32Array(size * 18);
  const s = freshState();
  for (let i = 0; i < size; i++) {
    resetState(s);
    writeCoord(s, kind, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        quarterTurn(s, f);
        table[i * 18 + f * 3 + p] = readCoord(s, kind);
      }
      quarterTurn(s, f);
    }
  }
  return table;
}

// Breadth-first distances from 0 under the given moves. A queue keeps
// the work linear in the table size; the distances are the same as a
// level-by-level scan would give.
function buildPruning(size, moves, step) {
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(size);
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (const m of moves) {
      const nxt = step(cur, m);
      if (dist[nxt] === 255) {
        dist[nxt] = d;
        queue[tail++] = nxt;
      }
    }
  }
  return dist;
}

function buildMerge() {
  const merge = new Int32Array(336 * 336);
  const a = freshState();
  const b = freshState();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      resetState(a);
      PERM_URU.write(a.ep, x);
      resetState(b);
      PERM_UBD.write(b.ep, y);
      let bad = false;
      // At the point this table is used, the slice edges already sit in
      // the slice, so the cubies these two coordinates track occupy the
      // first eight edge slots; merging over those slots is enough.
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      merge[x * 336 + y] = bad ? -1 : PERM_URD.read(b.ep);
    }
  }
  return merge;
}

let TABLES = null;

function buildTables() {
  if (TABLES) return TABLES;
  const twistMove = buildMoveTable('twist', N_TWIST);
  const flipMove = buildMoveTable('flip', N_FLIP);
  const sliceMove = buildMoveTable('frtobr', N_SLICE * N_SLICE2);
  const urfMove = buildMoveTable('urf', N_URF);
  const urdMove = buildMoveTable('urtodf', N_URD);
  const uruMove = buildMoveTable('urtoul', 1320);
  const ubdMove = buildMoveTable('ubtodf', 1320);
  const merge = buildMerge();
  const allMoves = Array.from({ length: 18 }, (_, m) => m);
  const pruneFlipSlice = buildPruning(N_SLICE * N_FLIP, allMoves, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return flipMove[flip * 18 + m] * N_SLICE + ((sliceMove[slice * N_SLICE2 * 18 + m] / N_SLICE2) | 0);
  });
  const pruneTwistSlice = buildPruning(N_SLICE * N_TWIST, allMoves, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return twistMove[twist * 18 + m] * N_SLICE + ((sliceMove[slice * N_SLICE2 * 18 + m] / N_SLICE2) | 0);
  });
  const pruneUrf = buildPruning(N_SLICE2 * N_URF * 2, PHASE2_MOVES, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (urfMove[c * 18 + m] * N_SLICE2 + sliceMove[slice * 18 + m]) * 2 + PARITY_NEXT[parity][m];
  });
  const pruneUrd = buildPruning(N_SLICE2 * N_URD * 2, PHASE2_MOVES, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (urdMove[c * 18 + m] * N_SLICE2 + sliceMove[slice * 18 + m]) * 2 + PARITY_NEXT[parity][m];
  });
  TABLES = {
    twistMove, flipMove, sliceMove, urfMove, urdMove, uruMove, ubdMove,
    merge, pruneFlipSlice, pruneTwistSlice, pruneUrf, pruneUrd,
  };
  return TABLES;
}

// ---------------------------------------------------------------- search

// Iterative-deepening search over phase 1, finishing each phase-1 prefix
// with a phase-2 search. With stopAtFirst it stops at the first solution
// found; otherwise it keeps going while the node budget lasts and keeps
// the shortest solution seen. Node counts, never the clock, decide when
// the budget is spent.
function searchCube(start, maxLen, nodeCap, stopAtFirst) {
  const T = TABLES;
  const flipT = T.flipMove;
  const twistT = T.twistMove;
  const sliceT = T.sliceMove;
  const urfT = T.urfMove;
  const urdT = T.urdMove;
  const uruT = T.uruMove;
  const ubdT = T.ubdMove;
  const mergeT = T.merge;
  const prFS = T.pruneFlipSlice;
  const prTS = T.pruneTwistSlice;
  const prUrf = T.pruneUrf;
  const prUrd = T.pruneUrd;

  const flip0 = readCoord(start, 'flip');
  const twist0 = readCoord(start, 'twist');
  const fr0 = readCoord(start, 'frtobr');
  const slice0 = (fr0 / N_SLICE2) | 0;
  const parity0 = cornerParity(start);
  const urf0 = readCoord(start, 'urf');
  const uru0 = readCoord(start, 'urtoul');
  const ubd0 = readCoord(start, 'ubtodf');

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLen + 1;
  let spent = 0;
  let halted = false;

  const dist1 = (flip, twist, slice) => {
    const a = prFS[flip * N_SLICE + slice];
    const b = prTS[twist * N_SLICE + slice];
    return a > b ? a : b;
  };
  const dist2 = (urd, urf, fr, par) => {
    const a = prUrd[(urd * N_SLICE2 + fr) * 2 + par];
    const b = prUrf[(urf * N_SLICE2 + fr) * 2 + par];
    return a > b ? a : b;
  };

  function phase2(depth, togo, urd, urf, fr, par, last) {
    if (++spent > nodeCap) { halted = true; return false; }
    if (togo === 0) return dist2(urd, urf, fr, par) === 0;
    if (dist2(urd, urf, fr, par) > togo) return false;
    const cand = NEXT_AFTER[last].two;
    for (let k = 0; k < cand.length; k++) {
      const m = cand[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urdT[urd * 18 + m], urfT[urf * 18 + m], sliceT[fr * 18 + m], PARITY_NEXT[par][m], (m / 3) | 0)) return true;
      if (halted) return false;
    }
    return false;
  }

  function beginPhase2(d1) {
    let urf = urf0;
    let fr = fr0;
    let par = parity0;
    let uru = uru0;
    let ubd = ubd0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urf = urfT[urf * 18 + m];
      fr = sliceT[fr * 18 + m];
      par = PARITY_NEXT[par][m];
      uru = uruT[uru * 18 + m];
      ubd = ubdT[ubd * 18 + m];
    }
    const urd = mergeT[uru * 336 + ubd];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const min2 = dist2(urd, urf, fr, par);
    for (let d2 = min2; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urd, urf, fr, par, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (stopAtFirst) halted = true;
        return;
      }
      if (halted) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodeCap) { halted = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_PHASE2[path[depth - 1]])) beginPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const cand = NEXT_AFTER[last].one;
    for (let k = 0; k < cand.length; k++) {
      const m = cand[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flipT[flip * 18 + m], twistT[twist * 18 + m], (sliceT[slice * N_SLICE2 * 18 + m] / N_SLICE2) | 0, (m / 3) | 0);
      if (halted) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !halted; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent > nodeCap ? nodeCap : spent };
}

// ---------------------------------------------------------------- driver

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const LONG_NODES = 2000000;

function moveText(moves) {
  return moves.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
}

function main() {
  buildTables();
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    let chosen = null;
    try {
      const raw = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
      const start = parseFacelets(raw);
      if (start !== null) {
        // Bank a first solution before any longer search runs, so a
        // longer search that spends its whole budget still leaves a
        // valid answer in hand.
        const banked = searchCube(start, 22, Infinity, true);
        const refined = searchCube(start, 22, LONG_NODES, false);
        const bankedMoves = banked.moves !== null && solvesState(start, banked.moves) ? banked.moves : null;
        const refinedMoves = refined.moves !== null && solvesState(start, refined.moves) ? refined.moves : null;
        chosen = bankedMoves;
        if (refinedMoves !== null && (chosen === null || refinedMoves.length < chosen.length)) chosen = refinedMoves;
      }
    } catch {
      chosen = null;
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), (chosen === null ? '' : moveText(chosen)) + '\n');
  }
}

main();
