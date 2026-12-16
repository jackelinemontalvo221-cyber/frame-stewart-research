"""Verify many_flow_weights.txt with Python 3.9+ and integer arithmetic.

Run python -B research/next32/check_many_flow.py.
The verifier checks both the coverage of the interval splits and every
single-disk inequality. No numerical optimizer or third-party package is used.
"""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path


DEN = 10_000_000
SIZES = range(10, 16)
X_CAP = {"2": 3, "3": 9, "4": 21, "8": 97, "16": 369, "t": 6}


def read():
    rows = {s: {} for s in SIZES}
    filename = Path(__file__).with_name("many_flow_weights.txt")
    for line in filename.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        s, path, *terms = line.split()
        s = int(s)
        path = tuple(tuple(map(int, key.split(":"))) for key in path.split(","))
        w = {}
        for term in terms:
            name, value = term.split("=")
            if name in w or int(value) <= 0:
                raise ValueError(("invalid weight", term))
            w[name] = int(value)
        if path in rows[s]:
            raise ValueError(("duplicate leaf", s, path))
        rows[s][path] = w
    return rows


def check_tree(s, rows):
    """Every internal node must consider every possible minimum-height gap."""
    prefixes = defaultdict(set)
    for path in rows:
        for i, triple in enumerate(path):
            prefixes[path[:i]].add(triple)

    def visit(path, active):
        if path in rows:
            if path in prefixes:
                raise ValueError(("row has descendants", s, path))
            return 1
        children = prefixes.get(path, set())
        if not children:
            raise ValueError(("missing leaf", s, path))
        a, _, t = next(iter(children))
        if (a, t) not in active or children != {(a, j, t) for j in range(a, t)}:
            raise ValueError(("incomplete split", s, path))
        return sum(visit(path + ((a, j, t),),
                         (active - {(a, t)}) | {(a, j), (j + 1, t)})
                   for j in range(a, t))

    if visit((), {(1, s + 1)}) != len(rows):
        raise ValueError(("unreachable leaf", s))


def bound(s, w):
    target = 86 - 5 * s
    k = Fraction(43) + Fraction(target, 16) if s < 15 else 43
    caps = {"n": k}
    for i in range(1, s + 2):
        for key, value in X_CAP.items():
            caps[f"x{i}.{key}"] = value
        caps[f"c{i}"] = 4
        if i >= 2:
            caps[f"u{i}"] = caps[f"w{i}"] = 2
    total = sum(caps[key] * value for key, value in w.items())
    if s < 15:
        if 5 * w.get("n", 0) > 16 * DEN:
            raise ValueError("count coefficient above 16/5")
        for i in range(1, s + 1):
            total -= 2 * min(w.get(f"c{i}", 0), 2 * DEN // 5)
    else:
        if w.get("n", 0) > 16 * DEN:
            raise ValueError("count coefficient above 16")
        if total + w.get("n", 0) >= (369 + 17) * DEN:
            raise ValueError("s=15, shifted capacity")
    return Fraction(total, DEN) - 369


def verify_path(s, path, w):
    """Find a minimum weighted cost path for each final position and move count."""
    cuts = {j for a, j, t in path}
    jumps = defaultdict(list)
    for a, j, t in path:
        jumps[t].append(a)

    def price(i, q):
        ans = sum(max(0, r - q) * w.get(f"x{i}.{r}", 0) for r in (2, 4, 8, 16))
        ans += int(q <= 3) * w.get(f"x{i}.3", 0)
        ans += int(q == 2) * w.get(f"x{i}.t", 0)
        return ans

    # All fees are nonnegative. A missing path can be capped at this value.
    infinity = 17 * DEN
    x = [[infinity] * 16]
    outside = [infinity] * 16
    outside[0] = w.get("n", 0)
    prefix = [[0] * 16]
    for i in range(1, s + 2):
        inside = [infinity] * 16
        outer = [infinity] * 16
        fees = [price(i, q) for q in range(16)]
        prefix.append([a + b for a, b in zip(prefix[-1], fees)])
        earlier = infinity
        for q in range(1, 16):
            # Two or more moves. Only the arrival fee depends on this transition.
            if q >= 2:
                earlier = min(earlier, x[-1][q - 2], outside[q - 2])
            incoming = min(earlier, outside[q - 1] + w.get(f"w{i}", 0))
            if i - 1 not in cuts:
                incoming = min(incoming, x[-1][q])  # No move at x.
            inside[q] = incoming + fees[q]
            outer[q] = min(earlier, x[-1][q - 1] + w.get(f"u{i}", 0),
                           outside[q - 1] + w.get(f"c{i}", 0))
            for a in jumps[i]:
                # Stay at x for the entire interval [a,i].
                inside[q] = min(inside[q], x[a][q] + prefix[i][q] - prefix[a][q])
        x.append(inside)
        outside = outer
    for q in range(1, 16):
        if min(x[-1][q], outside[q]) < (16 - q) * DEN:
            raise ValueError(("underpaid disk", s, path, q))


def check():
    for s, rows in read().items():
        check_tree(s, rows)
        target = 86 - 5 * s if s < 15 else 15
        maximum = -369
        for path, w in rows.items():
            value = bound(s, w)
            if value >= target + 1:
                raise ValueError(("capacity", s, path, value))
            maximum = max(maximum, value)
            verify_path(s, path, w)
        print(f"s={s}  leaves={len(rows):3}  depth={max(map(len, rows))}  "
              f"max={maximum} < {target + 1}")


if __name__ == "__main__":
    check()
