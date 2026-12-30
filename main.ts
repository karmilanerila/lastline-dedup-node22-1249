// Last-Line Deduper: keep the last occurrence of each line, byte-exact,
// in order of last occurrence, single trailing LF.
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from "node:fs";

const inDir = "/input";
const outDir = "/output";
const names = readdirSync(inDir).filter((x) => x.endsWith(".in"));
if (names.length === 0) process.exit(0);
const id = names[0].slice(0, -3);
const buf = readFileSync(inDir + "/" + names[0]);
const n = buf.length;

mkdirSync(outDir, { recursive: true });
if (n === 0) {
  writeFileSync(outDir + "/" + id + ".out", "");
  process.exit(0);
}

// Forward scan: collect line start offsets.
let capStarts = n >> 2;
if (capStarts > 1048576) capStarts = 1048576;
if (capStarts < 1024) capStarts = 1024;
let starts = new Int32Array(capStarts);
let count = 0;
starts[count++] = 0;
for (let i = 0; i < n; i++) {
  if (buf[i] === 10 && i + 1 < n) {
    if (count === capStarts) {
      const bigger = new Int32Array(capStarts * 2);
      bigger.set(starts);
      starts = bigger;
      capStarts *= 2;
    }
    starts[count++] = i + 1;
  }
}
const lastEndsWithLf = buf[n - 1] === 10;

const keep = new Uint8Array(count);
let seenEmpty = false;
const seen1 = new Uint8Array(256);
const seen2 = new Uint8Array(65536);

// Packed-key open-addressing table for line lengths 3..6.
// key = len * 2^48 + pack, pack = bytes packed in reverse order (< 2^48),
// exact in a double (< 2^51). 0 = empty slot.
let capP = 1024;
while (capP < (count >> 1) && capP < 1048576) capP *= 2;
let tableP = new Float64Array(capP);
let maskP = capP - 1;
let usedP = 0;

// Grow/rehash either table once its load would pass 0.6, so a hidden
// distribution with more distinct lines than the practice set can never
// fill a table and probe forever.
let threshP = (capP * 6) / 10;

function growPacked(): void {
  const old = tableP;
  capP *= 2;
  maskP = capP - 1;
  tableP = new Float64Array(capP);
  threshP = (capP * 6) / 10;
  for (let i = 0; i < old.length; i++) {
    const key = old[i];
    if (key === 0) continue;
    const len = Math.floor(key / 281474976710656);
    const pack = key - len * 281474976710656;
    const hi = Math.floor(pack / 4294967296);
    let hh = Math.imul((pack | 0) ^ Math.imul(hi + len, 0x9e3779b1), 0x85ebca6b);
    hh ^= hh >>> 13;
    let idx = hh & maskP;
    while (tableP[idx] !== 0) idx = (idx + 1) & maskP;
    tableP[idx] = key;
  }
}

// Hash open-addressing table for line lengths >= 7, verified byte-exact
// against the stored position. lenArr slot 0 = empty.
let capL = 1024;
while (capL < count && capL < 131072) capL *= 2;
let hashL = new Uint32Array(capL);
let posL = new Int32Array(capL);
let lenL = new Int32Array(capL);
let maskL = capL - 1;
let usedL = 0;
let threshL = (capL * 6) / 10;

function growLong(): void {
  const oH = hashL, oP = posL, oLen = lenL;
  capL *= 2;
  maskL = capL - 1;
  hashL = new Uint32Array(capL);
  posL = new Int32Array(capL);
  lenL = new Int32Array(capL);
  threshL = (capL * 6) / 10;
  for (let i = 0; i < oLen.length; i++) {
    if (oLen[i] === 0) continue;
    let idx = oH[i] & maskL;
    while (lenL[idx] !== 0) idx = (idx + 1) & maskL;
    hashL[idx] = oH[i];
    posL[idx] = oP[i];
    lenL[idx] = oLen[i];
  }
}

// Backward probe: first time we meet a line from the end is its last
// occurrence.
for (let j = count - 1; j >= 0; j--) {
  const s = starts[j];
  let e: number;
  if (j + 1 < count) e = starts[j + 1] - 1;
  else e = lastEndsWithLf ? n - 1 : n;
  const len = e - s;

  if (len === 0) {
    if (!seenEmpty) { seenEmpty = true; keep[j] = 1; }
  } else if (len === 1) {
    const b = buf[s];
    if (seen1[b] === 0) { seen1[b] = 1; keep[j] = 1; }
  } else if (len === 2) {
    const k = buf[s] * 256 + buf[s + 1];
    if (seen2[k] === 0) { seen2[k] = 1; keep[j] = 1; }
  } else if (len <= 6) {
    let pack = 0;
    for (let k = len - 1; k >= 0; k--) pack = pack * 256 + buf[s + k];
    const key = len * 281474976710656 + pack;
    const hi = Math.floor(pack / 4294967296);
    let hh = Math.imul((pack | 0) ^ Math.imul(hi + len, 0x9e3779b1), 0x85ebca6b);
    hh ^= hh >>> 13;
    let idx = hh & maskP;
    let found = false;
    while (true) {
      const cur = tableP[idx];
      if (cur === 0) break;
      if (cur === key) { found = true; break; }
      idx = (idx + 1) & maskP;
    }
    if (!found) {
      if (usedP >= threshP) {
        growPacked();
        idx = hh & maskP;
        while (tableP[idx] !== 0) idx = (idx + 1) & maskP;
      }
      tableP[idx] = key;
      usedP++;
      keep[j] = 1;
    }
  } else {
    let h = 2166136261;
    for (let k = 0; k < len; k++) h = Math.imul(h ^ buf[s + k], 16777619);
    h ^= h >>> 13;
    h = Math.imul(h, 0x5bd1e995);
    h ^= h >>> 15;
    const hu = h >>> 0;
    let idx = hu & maskL;
    let found = false;
    while (true) {
      if (lenL[idx] === 0) break;
      if (hashL[idx] === hu && lenL[idx] === len) {
        const p = posL[idx];
        let same = true;
        for (let k = 0; k < len; k++) {
          if (buf[p + k] !== buf[s + k]) { same = false; break; }
        }
        if (same) { found = true; break; }
      }
      idx = (idx + 1) & maskL;
    }
    if (!found) {
      if (usedL >= threshL) {
        growLong();
        idx = hu & maskL;
        while (lenL[idx] !== 0) idx = (idx + 1) & maskL;
      }
      hashL[idx] = hu;
      posL[idx] = s;
      lenL[idx] = len;
      usedL++;
      keep[j] = 1;
    }
  }
}

// Copy out kept lines forward, byte loop.
const out = Buffer.allocUnsafe(n + 1);
let w = 0;
for (let j = 0; j < count; j++) {
  if (keep[j] === 0) continue;
  const s = starts[j];
  let e: number;
  if (j + 1 < count) e = starts[j + 1] - 1;
  else e = lastEndsWithLf ? n - 1 : n;
  for (let k = s; k < e; k++) out[w++] = buf[k];
  out[w++] = 10;
}
writeFileSync(outDir + "/" + id + ".out", out.subarray(0, w));
