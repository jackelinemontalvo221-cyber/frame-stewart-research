"""Integer verification of two-66.md. Run with python -B, no packages."""
from itertools import product
from pathlib import Path

DEN = 10**7
INF = 500  # above all length thresholds tested here
PHI = (0, 1, 3, 5, 9, 13, 17, 25, 33, 41, 49, 65, 81)
V4 = [(v-1)//2 for v in PHI[1:]]


def tower(j):
    return 2**j - 1


def start(j):
    return 0 if not j else 2**(j-1)


def capacity(n):
    return min(6, n.bit_length())


def possible(moved, u, v, w):
    """Upper lengths u,v,w. Through T exactly moved disks have started."""
    caps = [capacity(o) for o in (u, v, w)]
    for d in range(min(moved, caps[2])+1):
        m = moved-d
        if m > min(11, caps[0]+caps[1]):
            continue
        if m > 6 and not any(u >= tower(t) and u+v >= tower(t)+start(m-t)
                             for t in range(m-6, 6)):
            continue
        if d >= 2:
            b = max(0, m-5) if m > caps[0] else 0
            if b > (0, 0, 5, 4, 3, 1, 0)[d]:
                continue
            if w < 1+(start(d)-1)*2**b:
                continue
        return True
    return False


def y_cost(s, u, v, w):
    if s < 7:
        return PHI[s]
    best = INF
    for t in range(s-5, 5):
        if min(u, w) < tower(t):
            continue
        a, b = capacity(u)-t, capacity(w)-t
        if v+tower(a)+tower(b) < tower(s-t):
            continue
        best = min(best, 2*tower(t)+tower(s-t))
    return best


def savings(u, v, w):
    def single(q):
        return (0, 10, 7, 4, 3, 2, 1, 0)[min(q, 7)]

    return max(single(u)+single(w), single(v), 12 if v <= 2 and min(u, w) <= 2 else 0)


def cases():
    # r, lower lengths, lower bound on Delta.
    yield 9, (1, 1, 1, 1), 220
    for r in range(10, 16):
        for U, V, W in product((1, 3, 5, 7), repeat=3):
            u, v, w = (x+1 if x < 7 else INF for x in (U, V, W))
            base = 348-16*r + 16*max(0, r-14) + savings(u, v, w)
            if r <= 12 and possible(r, u, v, w) and u+v+w >= V4[r-1]+1:
                yield r, (U, V, W, 1), base
            for h in range(1, 6):
                if not possible(r-h, u, v, w):
                    continue
                for j in range((0, 5, 4, 3, 1, 0)[h]+1):
                    e, s = h+j, r-h-j
                    ls = y_cost(s, u, v, w)
                    if ls == INF or u+v+w < ls+j:
                        continue
                    tail = tower(h)*2**j
                    le = PHI[j]+tail
                    budget = max(base, ls+le+480-32*r)
                    pattern = (U, V, W, 7 if tail >= 7 else 4 if tail >= 4 else 1)
                    if s == 9 and e >= 5:
                        pattern = (15, 25, 15, 16)
                    yield r, pattern, budget


def positions(pat, plan):
    if len(pat) not in (4, 5) or len(plan) != len(pat) or min(pat) < 1:
        raise ValueError("four or five blocks required")
    tail = len(pat)-1
    if not all(plan[1:tail]) or (not plan[0] and plan[1][0] != 1):
        raise ValueError("missing observation")
    for i, seq in enumerate(plan):
        if not seq:
            continue
        if seq[0] not in ((3, 5) if i in (0, tail) else (1, 3, 5)):
            raise ValueError("first observation")
        if not all(b == a+2 for a, b in zip(seq, seq[1:])):
            raise ValueError("spacing")
        if seq[-1] != 1 and seq[-1]+(1 if i == tail else 2) > pat[i]:
            raise ValueError("block too short")
    return [(-1, 0)] + [(i, v) for i, seq in enumerate(plan) for v in seq] + [(tail+1, 0)]


def verify(pat, plan, split, weights):
    obs = positions(pat, plan)
    tail = len(pat)-1
    end = len(obs)-1
    caps = {"n": 0}
    layer = {("H", 0): weights.get("n", 0)}
    first = None
    for i in range(1, end+1):
        left, a = obs[i-1]
        right, b = obs[i]
        pre, final = i == 1, i == end
        same = left == right
        gap = 0 if pre else pat[left]-a
        L, R = gap >= 2, b >= 3
        prefix = str(i)

        def part(key, limit, value):
            name = prefix+key
            caps[name] = limit
            return weights.get(name, 0)*value

        def vacate(key, d):
            return (part(key+"one", 3, d == 1) + part(key+"3", 9, d <= 3)
                    + part(key+"4", 21, max(0, 4-d)) + part(key+"8", 97, max(0, 8-d))
                    + (part(key+"16", 369, 16-d) if key != "X" else 0))

        def xcost(q):
            return vacate("X", q)+part("X16", 369, 16-q)

        def fee(u, v, m, q):
            val = xcost(q) if v == "X" else 0
            if v == "F" or (v == "W" and not same and right != 0):
                val += vacate("in"+v, m)
            if u == "F" or (u == "W" and not same and left != tail):
                val += vacate("out"+u, m)
            if pre:
                if right == 0 and v == "F":
                    val += part("preF", 1, m == 1)
                if right == 1 and v != "X":
                    val += part("early"+v, 1 if pat[0] >= 3 else 2, m == 1)
                    if pat[0] >= 5:
                        val += part("early2", 9, m <= 2)
                return val
            if m == 0 or u == v == "X" or (same and u == v == "W"):
                return val
            val += part(u+v, 2 if v == "O" else 1, m == 1)
            if v != "O":
                val += part(u+v+"two", 3, m == 2)
                val += part(u+v+"4", 9, max(0, 4-m))
                val += part(u+v+"8", 49, max(0, 8-m))
                val += part(u+v+"16", 209, 16-m)
            if v == "X" or (u == "X" and v != "O"):
                side = "toX" if v == "X" else "fromX"
                val += part(side+"4", 16, max(0, 4-m))+part(side+"2", 5, m == 2)
                val += part(side+"8", 84, max(0, 8-m))+part(side+"16", 340, 16-m)
            fx = int(u+v == "FX" and m == 1)
            if final:
                if left != tail:
                    if u != "X" and v == "O":
                        val += part("last", 2 if gap >= 1 else 3, m == 1)
                    if L:
                        val += part("ord", 2, 2*fx+(u+v == "XO" and m == 1))
                return val
            xf, xw, wx, ww, fw, wf = (int(u+v == key and m == 1)
                                      for key in ("XF", "XW", "WX", "WW", "FW", "WF"))
            if same:
                return val + part("ax", 1, fx+xf)+part("aw", 1, fw+wf)+part("xw", 1, xw+wx)
            if L:
                val += part("orientl", 2, 2*fx+xw+xf)
            if R:
                val += part("orientr", 2, 2*xf+wx+fx)
            if L and R:
                ff2 = int(u+v == "FF" and m == 2)
                val += part("or", 1, fx+xf+ff2)
                if gap >= 4:
                    fw2 = int(u+v == "FW" and m == 2)
                    val += part("joint", 2, fx+fw2+ww+xw)
                if b >= 5:
                    wf2 = int(u+v == "WF" and m == 2)
                    val += part("joint2", 2, xf+wf2+ww+wx)
            return val

        nxt = {}

        def put(key, value):
            nxt[key] = min(nxt.get(key, value), value)

        for (u, p), value in layer.items():
            for v in ("XO" if final else "XWF"):
                fixed = u == v == "X" or (same and u == v == "W")
                for q in range(p, 16):
                    m = q-p
                    if m == 0:
                        if u == v == "X" and split and i == split+1:
                            continue
                        if not (fixed or (pre and right == 0 and v == "W")
                                or (final and left == tail and u+v == "WO")):
                            continue
                    if m == 1:
                        if fixed or (same and u == v == "F"):
                            continue
                        if not pre and not same and "X" not in (u, v):
                            if (u == "F" and L and left != tail) or (v == "F" and R):
                                continue
                    put((v, q), value+fee(u, v, m, q))
        if split:
            if pre:
                first = {q: t for (v, q), t in nxt.items() if v == "X"}
            else:
                for q in first:
                    first[q] += xcost(q)
                if final:
                    for q, val in first.items():
                        put(("X", q), val)
        layer = nxt
    if not set(weights) <= set(caps) or min(weights.values()) <= 0:
        raise ValueError(("invalid column", set(weights)-set(caps)))
    for (_, q), val in layer.items():
        if val < DEN*(16-q):
            raise ValueError(("path", pat, plan, split, q, val))
    return sum(caps[key]*v for key, v in weights.items()), weights.get("n", 0)


def read():
    groups = {}
    path = Path(__file__).with_name("two_66_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        blocks, cuts, j, *fields = line.split()
        pat = tuple(map(int, blocks.split(",")))
        plan = tuple(() if x == "0" else tuple(map(int, x)) for x in cuts.split("-"))
        w = {}
        for field in fields:
            name, val = field.split("=")
            if name in w:
                raise ValueError("duplicate weight")
            w[name] = int(val)
        rows = groups.setdefault((pat, plan), {})
        if int(j) in rows:
            raise ValueError("duplicate split")
        rows[int(j)] = verify(pat, plan, int(j), w)
    for (pat, plan), rows in groups.items():
        if set(rows) not in ({0}, set(range(1, 1+sum(map(len, plan))))):
            raise ValueError("incomplete split")
        yield pat, list(rows.values())


def check():
    groups = list(read())
    stats = {}
    for r, pattern, budget in cases():
        k = min(55, 65-r)
        bounds = [max(f+a*k for f, a in rows) for pat, rows in groups
                  if all(i <= j for i, j in zip(pat, pattern))]
        margin = (370+budget)*DEN - min(bounds)
        if margin <= 0:
            raise ValueError(("case", r, pattern, budget, margin))
        count, low = stats.get(r, (0, margin))
        stats[r] = count+1, min(low, margin)
    print(f"Groups {len(groups)}, rows {sum(len(rows) for _, rows in groups)}")
    for r, (count, low) in sorted(stats.items()):
        print(f"r={r}, cases={count}, min margin={low}/{DEN}")


if __name__ == "__main__":
    check()
