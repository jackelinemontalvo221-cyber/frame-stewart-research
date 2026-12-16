"""Exact extension of check_flow_middle.py to n=62. Run without -O."""
from itertools import product
from fractions import Fraction

from check_flow_middle import load, audit, parameters, SPLIT
from pathlib import Path
DEN = 1_000_000
PAIR = ((18, 15, 14, 13), (15, 12, 9, 8), (14, 9, 7, 6), (13, 8, 6, 5))


def savings(lengths, d):
    # 5 is a sentinel for a block with unbounded length.
    best = [0, 0]
    for i, limit in enumerate(lengths):
        fee = max(0, 3-limit) if d == 3 else (0, 10, 7, 4, 3, 0)[limit]
        value = max(best[-1], best[-2]+fee)
        if d == 6 and i and max(lengths[i-1], limit) <= 4:
            value = max(value, best[-3]+PAIR[lengths[i-1]-1][limit-1])
        best.append(value)
    return best[-1]


def cases():
    # Length bins. First block: 1-2, 3-4, 5+; others: 1-2, 3, 4+.
    for pat in product((1, 3, 5), (1, 3, 4), (1, 3, 4), (1, 3, 4)):
        upper = tuple(2 if v == 1 else 5 if v >= 4 else 3 if i else 4
                      for i, v in enumerate(pat))
        if 5 not in upper:
            continue
        starts = [6 if v == 5 else 3 if v == 4 else 2 for v in upper]
        if sum(starts) <= 13 and (sum(starts[:3]) <= 7 or sum(starts[1:]) <= 7):
            continue
        v6 = 107+savings(upper, 6)
        v3 = 119+savings(upper, 3)
        for j in range(1, 4):
            for k, budget in ((46, v6), (47, max(v3, v6))):
                yield pat, j, k, budget
    for j in range(2, 8):
        yield (1,)*8, j, 44, 55


def caps(pat, k):
    right = {"n": k}
    for i, v in enumerate(pat, 1):
        def add(label, value):
            right[f"{i}:{label}"] = value
        for a, c in ((16, 369), (8, 97), (2, 3)):
            add(f"X:{a}", c)
        for u in "wf":
            for a, c in ((4, 21), (3, 9), (2, 3)):
                if i > 1:
                    add(f"L:{u}:{a}", c)
                if i < len(pat):
                    add(f"R:{u}:{a}", c)
        if i == 1:
            for u in "wf":
                add(f"early:{u}", 1 if v >= 3 else 2)
            if v >= 5:
                add("early2", 9)
            continue
        if i < len(pat):
            add("in:4", 16)
            add("in:-2", 5)
        else:
            add("last", 2 if v >= 2 else 3)
            add("x:o:2", 2)
        for u in "xwf":
            for z in ("x" if i == len(pat) else "xwf"):
                if u != "x" or z != "x":
                    for a, c in ((4, 9), (2, 1), (-2, 3)):
                        add(f"{u}:{z}:{a}", c)
        if v >= 3:
            add("orient", 2)
        if v >= 4:
            add("joint", 4)
    return right


def cost(right, w):
    return sum(right[key]*v for key, v in w.items())


def fee(w, i, u, z, q, m):
    """q = moves through i, m = moves in this segment."""
    def get(key):
        return w.get(f"{i}:{key}", 0)

    def group(label):
        return (get(label+":2")*(m == 1) + get(label+":3")*(m <= 3)
                + get(label+":4")*max(0, 4-m) + get(label+":-2")*(m == 2))

    value = 0
    if z == "x":
        value += sum(get(f"X:{a}")*max(0, a-q) for a in (2, 8, 16))
    if u in "wf":
        value += group(f"L:{u}")
    if z in "wf":
        value += group(f"R:{z}")
    if i == 1:
        if z != "x":
            value += get(f"early:{z}")*(m == 1) + get("early2")*(m <= 2)
        return value
    if u == z == "x":
        return value
    value += group(f"{u}:{z}")
    if u != "x" and z == "x":
        value += group("in")
    if u != "x" and z == "o" and m == 1:
        value += get("last")
    direct = int(u == "f" and z == "x" and m == 1)
    value += get("orient")*(2*direct + (u == "x" and z != "x" and m == 1))
    value += get("joint")*(2*direct + (u == "f" and z != "x" and m == 2)
                            + (z != "x" and m == 1))
    return value


def verify(pat, j, w):
    end = len(pat)
    assert (end == 4 and 1 <= j <= 3) or (end == 8 and 2 <= j <= 7)
    assert 0 < min(w.values()) and set(w) <= set(caps(pat, 0))
    splits = [(1, j, 4)] if end == 4 else [(1, 1, 8), (2, j, 8)]
    blocked = {gap+1 for _, gap, _ in splits}
    table = [{("h", 0): w.get("n", 0)}]
    for i in range(1, end+1):
        layer = {}

        def put(key, v):
            if key not in layer or v < layer[key]:
                layer[key] = v

        for (u, p), v in table[-1].items():
            for z in ("xo" if i == end else "xwf"):
                for q in range(p, 16):
                    m = q-p
                    if m == 0 and (i in blocked or not (u == z == "x")):
                        continue
                    if m == 1 and (u == z == "x" or
                                   (u == "f" and z != "x" and pat[i-1] >= 3)):
                        continue
                    put((z, q), v+fee(w, i, u, z, q, m))
        for a, _, t in splits:
            if t != i:
                continue
            for (u, p), v in table[a].items():
                if u == "x":
                    put(("x", p), v+sum(fee(w, h, "x", "x", p, 0)
                                        for h in range(a+1, i+1)))
        table.append(layer)
    for (_, q), v in table[-1].items():
        assert v >= (16-q)*DEN, (pat, j, q, v)


def records():
    path = Path(__file__).with_name("short_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        digits, gap, *terms = line.split()
        w = {}
        for term in terms:
            key, value = term.split("=")
            assert key not in w
            w[key] = int(value)
        pat = tuple(map(int, digits))
        assert pat == (1,)*8 or (len(pat) == 4 and pat[0] in (1, 3, 5)
                                 and all(x in (1, 3, 4) for x in pat[1:]))
        verify(pat, int(gap), w)
        yield pat, int(gap), w


def reuse():
    # Increase the old-disk count by one at the previous pivots.
    rows = load()
    count = 0
    for b, pivot in SPLIT.items():
        for r in (pivot-1, pivot):
            for j in range(1, b+1):
                den, w = rows.pop((b, r, j))
                slope = Fraction(w.get("n", 0), den)
                value = audit(b, r, j, den, w)
                budget = parameters(b, r)[1]
                if b == 3:
                    if r == 14:
                        assert value + 2*slope < budget + 16 + 1  # r <= 13
                    else:
                        assert value < budget + 1                 # r >= 16
                elif (b, r, j) != (7, 17, 1):
                    assert value + slope < budget + 1
                else:
                    assert value + 2*slope < budget + 16 + 1      # r <= 16
                count += 1
    assert not rows
    print(f"Rechecked {count} rows with the adjusted thresholds.")


def check():
    reuse()
    rows = list(records())
    gaps = {}
    count = 0
    for pat, j, k, budget in cases():
        bounds = [cost(caps(p, k), w) for p, h, w in rows
                  if j == h and len(pat) == len(p) and all(a <= b for a, b in zip(p, pat))]
        margin = (370+budget)*DEN - min(bounds)
        assert margin > 0, (pat, j, k, budget, margin)
        gaps[k] = min(gaps.get(k, margin), margin)
        count += 1
    print(f"Verified {len(rows)} new rows, {count} comparisons; "
          f"strict margins (millionths) {gaps}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
