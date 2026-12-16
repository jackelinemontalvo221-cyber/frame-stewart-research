"""Verify the rational path certificates for all five- through seven-cover cases.

Only the Python standard library and local proof helpers are required.
"""

from collections import defaultdict
from itertools import product
from pathlib import Path

from check_four_all import DEN, observations, shape, capacities
from check_short_62 import savings


def allcaps(obs):
    cap = capacities(obs)
    for i in range(1, len(obs)+1):
        cap[f"{i}:X:4"] = 21
    return cap


def verify(tag, j, w):
    end = len(tag)
    assert tag[0] == tag[-1] == "+" and 6 <= tag.count("+") <= 8 and set(tag) <= {"+", "-"}
    assert 1 <= j < end
    assert set(w) <= set(allcaps([1 if t == "+" else -1 for t in tag]))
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



def budget(p):
    b = len(p)-1
    # 5 denotes an unbounded length in savings(). For tests against 16
    # the same sentinel is replaced by 17.
    u = [{1: 2, 3: 4, 5: 5}[p[0]]] + [5 if v == 4 else v for v in p[1:]]
    ends = [17 if v == 5 else v for v in u]
    left = min(sum(ends[1:]), sum(ends[:-1])) <= 16
    return max(192 - 17*(b+2) + savings(u, 6),
               (160 if left else 96) - 5*(b+2) + savings(u, 3))


def read():
    records = defaultdict(list)
    path = Path(__file__).with_name("five_seven_weights.txt")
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


def check_cases(b, rows):
    worst, cases, count = 10**12, 0, 0
    for p in product((1, 3, 5), *((1, 2, 3, 4),)*b):
        obs = observations(p)
        tag = shape(obs)
        cap = allcaps(obs)
        goal = budget(p)
        cases += 1
        for j in range(1, len(obs)):
            candidates = rows[tag, j]
            assert candidates, (p, tag, j)
            best = min(sum(v*cap[key] for key, v in w.items()) for w in candidates)
            gap = (370+goal)*DEN-best
            assert gap > 0, (p, j, goal, gap)
            worst = min(worst, gap)
            count += 1
    size = sum(len(w) for (tag, j), w in rows.items() if tag.count("+") == b+1)
    print(f"b={b}: {size} rows, {cases} length bins, {count} checks, "
          f"minimum gap {worst}/{DEN}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    records = read()
    for b in (5, 6, 7):
        check_cases(b, records)
