// Independent large-to-small scan.  Run with node verify-phases.mjs.
// Rods 0,1,2,3 denote A,B,y,z. A byte describes a single three-rod block.
const rods = [0, 1, 2, 3];
const open = 0, frozen = 1;
const encode = (u, v, h) => h >= 8 ? frozen : 2 + 32*u + 8*v + h;

// A disk begins on s and ends on t. Return (next byte, charged steps).
function transitions(omit, tag, s, t) {
  if (s === omit || t === omit) return s === t ? [[tag, 0]] : [];
  if (tag === frozen) return [];
  const other = (a,b) => 6 - omit - a - b;
  if (tag === open) {
    if (s === t) return [[open, 0]];
    const w = other(s,t);
    return [[encode(w,w,0), 1], [encode(t,s,1), 2]];
  }
  const u = (tag-2) >> 5, v = ((tag-2) >> 3) & 3, h = (tag-2) & 7;
  const c = Number(s !== u) + Number(t !== v);
  const left  = s === u ? u : other(s,u);
  const right = t === v ? v : other(t,v);
  return [[encode(left,right,2*h+c), h+c]];
}

function solve(omissions, shortTail) {
  const blocks = [...omissions, 2]; // tail never uses y
  let dp = new Map([[0, 0]]), best = 0, depth = 0;
  while (dp.size) {
    // This is an error guard, not a truncation. All levels must die out.
    if (depth > 32) throw Error("unexpected nonempty level");
    const next = new Map();
    for (const [state, profit] of dp) {
      function visit(i, s, charged, nextState) {
        if (i === blocks.length) {
          const val = profit + 8 - charged;
          if (val > (next.get(nextState) ?? -1)) next.set(nextState, val);
          best = Math.max(best, val);
          return;
        }
        const last = i + 1 === blocks.length;
        const tag = (state >>> (8*i)) & 255;
        for (let t = last ? 2 : 0; t < 4; ++t) {
          for (const [out, cost] of transitions(blocks[i], tag, s, t)) {
            if (charged + cost > 7 || (shortTail && last && cost > 1)) continue;
            const value = shortTail && last && cost ? frozen : out;
            visit(i+1, t, charged+cost, nextState | (value << (8*i)));
          }
        }
      }
      visit(0, 0, 0, 0);
    }
    dp = next;
    ++depth;
  }
  return [best, depth-1];
}

// The first block uses A and the last before the tail uses y.
// Consecutive omissions are distinct by the cut-before-completion rule.
function patterns(n, prefix = []) {
  if (!n) return [prefix];
  return rods.filter(r => (prefix.length || r !== 0) &&
                          (n !== 1 || r !== 2) && r !== prefix.at(-1))
             .flatMap(r => patterns(n-1, [...prefix, r]));
}

for (const [b, bound, shortBound] of [[0,34,34], [1,34,34], [2,44,40]]) {
  let general = 0, short = 0;
  console.log("Coverage", b, "  omissions  general/depth  two-rod-tail/depth");
  for (const o of patterns(b+1)) {
    const a = solve(o, false), t = solve(o, true);
    console.log("  ", o.join(""), a.join("/"), t.join("/"));
    general = Math.max(general, a[0]);
    short = Math.max(short, t[0]);
  }
  console.log("  Maxima", general, short);
  if (general > bound || short > shortBound) throw Error("unverified bound");
}
