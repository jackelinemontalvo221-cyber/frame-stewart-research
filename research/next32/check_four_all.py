"""Slope 32, exactly four covers. Run with standard Python, no -O."""

from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

from check_short_62 import savings

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "next"))
from check_virtual_six import EDGES, FIRST, prepare

DEN = 1_000_000


def check_extra_savings():
    """Two more rows of the six-disk virtual-transfer table."""
    dist, allowed, tower = prepare()

    def extend(active, last, lengths, prices):
        paths = [(price, dist[pos]) for price, pos in zip(prices, allowed[last])]

        def best(t):
            return min(fee + ds[t] for fee, ds in paths)

        if lengths == pattern:
            saving = 68 - max(map(best, tower))
            assert saving >= 17
            return 1
        count = 0
        for e in EDGES:
            if e == last:
                continue
            union = active.union(e)
            if len(union) == 4:
                if lengths[-1] != pattern[len(lengths)-1]:
                    continue
                new = lengths + (1,)
                union = set(e)
            else:
                if lengths[-1] >= pattern[len(lengths)-1]:
                    continue
                new = lengths[:-1] + (lengths[-1]+1,)
            count += extend(union, e, new, [best(t) for t in allowed[e]])
        return count

    for pattern in ((2, 2, 3), (3, 2, 2)):
        words = extend(set(FIRST), FIRST, (1,), [dist[tower[0]][t] for t in allowed[FIRST]])
        assert words == 1152
        print(f"Checked savings for {pattern}: {words} normalized words.")


def budget(p, limit):
    # 100 means an unbounded upper endpoint in comparisons against 41 or less.
    upper = [{1: 2, 3: 4, 5: 100}[p[0]]]
    upper += [100 if x == limit else x for x in p[1:]]
    r = 100
    for i, threshold in ((11, 17), (12, 25), (13, 33), (14, 41)):
        if sum(upper) < threshold:
            r = min(r, i)
    for i in range(5):
        a, c = sorted((sum(upper[:i]), sum(upper[i+1:])))
        if (a <= 2 and c <= 16) or (a <= 4 and c <= 8):
            r = min(r, 13)
        if a <= 4 and c <= 16:
            r = min(r, 14)
    if max(upper[2:]) <= 2:
        r = min(r, 14)

    # In the helper savings(), 5 denotes an unbounded length.
    u = [min(x, 5) for x in upper]
    saved = savings(u, 6)
    for i in range(3):
        triple = u[i:i+3]
        if max(triple) <= 2:
            spare = [] if i == 1 else [u[4 if i == 0 else 0]]
            saved = max(saved, 28 - 3*triple.count(2) + savings(spare, 6))
    if tuple(u[2:]) in ((2, 2, 3), (3, 2, 2)):
        saved = max(saved, 17)
    return max(90 + saved, 98 + savings(u, 3) + 16*(15-r))


def observations(p):
    # A negative interval stays in its block, spanning 1 or 2 actions.
    out = [p[0]]
    for length in p[1:]:
        while length >= 4:
            out.append(-2)
            length -= 2
        if length == 3:
            out.append(-1)
            length -= 1
        out.append(length)
    return out


def shape(obs):
    return "".join("-" if t < 0 else "+" for t in obs)


def capacities(obs):
    caps = {"n": 55}
    end = len(obs)
    for i, t in enumerate(obs, 1):
        def add(label, value):
            caps[f"{i}:{label}"] = value

        for a, c in ((16, 369), (8, 97), (2, 3), (3, 9), (-2, 6)):
            add(f"X:{a}", c)
        for u in "wf":
            if t < 0 and u == "w":
                continue
            for a, c in ((8, 97), (4, 21), (3, 9), (2, 3)):
                if i > 1:
                    add(f"L:{u}:{a}", c)
                if i < end:
                    add(f"R:{u}:{a}", c)
        if i == 1:
            for u in "wf":
                add(f"early:{u}", 1 if t >= 3 else 2)
            add("early2", 9 if t >= 5 else 18)
            continue
        for u in "xwf":
            for z in ("x" if i == end else "xwf"):
                if u == z == "x" or (u == z == "w" and t < 0):
                    continue
                for a, c in ((8, 49), (4, 9), (2, 1), (-2, 3)):
                    add(f"{u}:{z}:{a}", 0 if t == -2 and u == z == "f" and a == 2 else c)
        for a, c in ((4, 16), (-2, 5)):
            add(f"in:{a}", c)
        if i == end:
            add("last", 2 if t >= 2 else 3)
            add("orient", 2 if t >= 2 else 4)
            add("f:o:2", 0 if t >= 2 else 2)
            add("x:o:2", 2)
        elif t < 0:
            add("cross", 1 if t == -2 else 2)
        else:
            add("weak", 2 if t >= 2 else 3)
            add("fout", 1 if t >= 2 else 2)
    return caps


def verify(tag, j, w, blocks=5):
    end = len(tag)
    assert tag[0] == tag[-1] == "+" and tag.count("+") == blocks and set(tag) <= {"+", "-"}
    assert 1 <= j < end
    assert set(w) <= set(capacities([1 if t == "+" else -1 for t in tag]))
    assert min(w.values()) > 0

    def weight(label, m):
        return (w.get(label + ":2", 0)*(m == 1)
                + w.get(label + ":3", 0)*(m <= 3)
                + w.get(label + ":4", 0)*max(4-m, 0)
                + w.get(label + ":8", 0)*max(8-m, 0)
                + w.get(label + ":16", 0)*max(16-m, 0)
                + w.get(label + ":-2", 0)*(m == 2))

    def toll(i, u, z, m):
        def get(label):
            return w.get(f"{i}:{label}", 0)

        v = weight(f"{i}:L:{u}", m) + weight(f"{i}:R:{z}", m)
        if i == 1:
            if z != "x":
                v += get(f"early:{z}")*(m == 1) + get("early2")*(m <= 2)
            return v
        v += weight(f"{i}:{u}:{z}", m)
        if u != "x" and z == "x":
            v += weight(f"{i}:in", m)
        if m == 1:
            d = int(u == "f" and z == "x")
            out = int(u == "x" and z != "x")
            v += get("weak")*(d+out) + get("orient")*(2*d+out)
            v += get("fout")*(u == "f" and z != "x")
            v += get("cross")*(d + (u == "x" and z == "f"))
            v += get("last")*(u != "x" and z == "o")
        return v

    costs = {("h", 0): w.get("n", 0)}
    for i in range(1, end+1):
        layer = {}
        xfee = [weight(f"{i}:X", p) for p in range(16)]
        for u in ("h" if i == 1 else "xwf"):
            for z in ("xo" if i == end else "xwf"):
                stay = u == z == "x" or (u == z == "w" and tag[i-1] == "-")
                fees = [toll(i, u, z, m) for m in range(16)]
                for p in range(16):
                    if (u, p) not in costs:
                        continue
                    for q in range(p, 16):
                        m = q-p
                        if m == 0 and (not stay or (u == "x" and i == j+1)):
                            continue
                        if m == 1 and stay:
                            continue
                        val = costs[u, p] + fees[m] + (xfee[q] if z == "x" else 0)
                        key = z, q
                        layer[key] = min(val, layer.get(key, val))
        costs = layer
        if i == 1:
            fixed = {p: v for (u, p), v in costs.items() if u == "x"}
        else:
            fixed = {p: v+xfee[p] for p, v in fixed.items()}
    for (u, q), value in costs.items():
        assert value >= DEN*(16-q), (tag, j, u, q, value)
    for q, value in fixed.items():
        assert value >= DEN*(16-q), (tag, j, "fixed", q, value)


def read():
    records = defaultdict(list)
    path = Path(__file__).with_name("four_all_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        tag, j, *terms = line.split()
        w = {}
        for term in terms:
            key, value = term.split("=")
            assert key not in w
            w[key] = int(value)
        verify(tag, int(j), w)
        records[tag, int(j)].append(w)
    print(f"Checked {sum(map(len, records.values()))} weight rows.")
    return records


def check():
    check_extra_savings()
    rows = read()
    tested, refined = 0, 0
    margins = {}

    def margin(p, limit):
        obs = observations(p)
        caps = capacities(obs)
        tag = shape(obs)
        goal = budget(p, limit)
        total = (370 + goal)*DEN
        gap = total
        for j in range(1, len(obs)):
            candidates = rows[tag, j]
            if not candidates:
                return 0
            best = min(sum(w[key]*caps[key] for key in w) for w in candidates)
            gap = min(gap, total - best)
        return gap

    for p in product((1, 3, 5), *((1, 2, 3, 4),)*4):
        gap = margin(p, 4)
        if gap > 0:
            tested += 1
            margins[4] = min(margins.get(4, gap), gap)
            continue
        refined += 1
        for q in product(*[(4, 5, 6) if x == 4 else (x,) for x in p]):
            gap = margin(q, 6)
            assert gap > 0, (p, q, gap)
            margins[6] = min(margins.get(6, gap), gap)
            tested += 1
    print(f"Refined {refined} of 768 bins, proved {tested} final bins.")
    print(f"Minimum strict margins, denominator {DEN}: {margins}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
