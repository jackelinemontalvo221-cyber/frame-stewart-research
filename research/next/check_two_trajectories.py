"""Integer verification for the two-cover bound. Requires Python 3.9+.

Run python -B research/next/check_two_trajectories.py from the project root.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path


# Sampled action numbers within each of the second and third blocks.
# The final integer is the target after subtracting endpoint allowances.
CASES = {
    "A": ((1, 3), (1, 3), 28),
    "B": ((1, 2), (1, 2), 30),
    "C": ((1,), (1, 2), 35),
    "D": ((1, 2), (1,), 34),
    "E": ((1,), (1,), 40),
}


def case_for(v, w):
    if v >= 5 and w >= 4:
        return "A"
    if v >= 3 and w >= 3:
        return "B"
    if v <= 2 and w >= 3:
        return "C"
    if v >= 3 and w <= 2:
        return "D"
    return "E"


def check_lengths():
    # Top representatives 3,5,4 respectively mean u>=3, v>=5, w>=4.
    # A representative that may denote a longer block gets zero saving.
    adjacent = {(1, 1): 18, (1, 2): 15, (2, 1): 15, (2, 2): 12}
    for u, v, w in product(range(1, 4), range(1, 6), range(1, 5)):
        g = case_for(v, w)
        left, right, target = CASES[g]
        if left[-1] > 1 and left[-1] >= v:
            raise ValueError("insufficient actions before the next cover")
        if right[-1] > 1 and right[-1] >= w:
            raise ValueError("insufficient actions before T")
        su = (0, 10, 7, 0)[u]
        sv = (0, 10, 7, 4, 3, 0)[v]
        sw = (0, 10, 7, 4, 0)[w]
        savings = max(su + sw, sv, adjacent.get((u, v), 0), adjacent.get((v, w), 0))
        if target + 2 * (u <= 2) + (w == 1) > 28 + savings:
            raise ValueError(("length check", u, v, w))


def trajectories(g):
    """Indices are 1-based. Index 0 is H. The last index is the endpoint."""
    left, right, _ = CASES[g]
    h = len(left) + 1        # second completed cover
    end = h + len(right)

    def extend(z, p):
        i = len(z)
        if i > end:
            yield z, p
            return
        same_block = 1 < i < end and i != h
        for dst in ("XWF" if i < end else "XO"):
            src = z[-1]
            same_peg = (src == dst == "X" or (same_block and src == dst == "W"))
            for count in range(8 - p[-1]):
                if count == 0 and not same_peg:
                    continue
                if count == 1 and same_peg:
                    continue
                if g == "A" and count == 1 and src == "F":
                    if (same_block and dst == "F") or (i == h and dst != "X"):
                        continue
                yield from extend(z + dst, p + (p[-1] + count,))

    yield from extend("H", (0,))


def entries(g, z, p):
    """Sparse resource values for one disk, or capacities when z is None."""
    left, right, _ = CASES[g]
    h = len(left) + 1
    end = h + len(right)
    cap = z is None
    a = {"n": 34 if cap else 1}

    def inverse(key, cost, is_x=False):
        if is_x:
            a[key + ".8"] = 97 if cap else 8 - cost
        a[key + ".4"] = 21 if cap else max(0, 4 - cost)
        a[key + ".3"] = 9 if cap else int(cost <= 3)

    for i in range(1, end + 1):
        if cap or z[i] == "X":
            inverse(f"X{i}", None if cap else p[i], True)
        if i < end and (cap or z[i] == "W"):
            start, stop = (0, h) if i < h else (h - 1, end)
            inverse(f"W{i}-", None if cap else p[i] - p[start])
            inverse(f"W{i}+", None if cap else p[stop] - p[i])

    for dst in "WF":
        if cap or (z[1] == dst and p[1] == 1):
            a["I" + dst] = 1
    for i in range(1, end):
        if cap or (z[i] != "X" and z[end] == "O" and p[end] - p[i] == 1):
            a[f"J{i}"] = 2 if cap else 1
        for j in range(i + 1, end + 1):
            if cap:
                for src in "XWF":
                    for dst in ("XO" if j == end else "XWF"):
                        a[f"D{i}{src}{j}{dst}"] = 2 if dst == "O" else 1
            elif p[j] - p[i] == 1:
                a[f"D{i}{z[i]}{j}{z[j]}"] = 1
    return a


def read_weights():
    rows = {}
    path = Path(__file__).with_name("two_trajectory_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        g, index, den, *terms = line.split()
        j, den = int(index), int(den)
        if (g, j) in rows or den <= 0:
            raise ValueError(("invalid row", g, j))
        w = {}
        for term in terms:
            name, value = term.split("=")
            if name in w or int(value) <= 0:
                raise ValueError(("invalid entry", g, j, term))
            w[name] = int(value)
        rows[g, j] = den, w
    expected = {(g, j) for g, (left, right, _) in CASES.items()
                for j in range(1, 1 + len(left) + len(right))}
    if set(rows) != expected:
        raise ValueError("incorrect case list")
    return rows


def check():
    check_lengths()
    rows = read_weights()
    for g, (left, right, target) in CASES.items():
        cap = entries(g, None, None)
        end = 1 + len(left) + len(right)
        bounds = []
        for j in range(1, end):
            den, w = rows[g, j]
            if sum(k for key, k in w.items() if key.startswith("I")) > 2 * den:
                raise ValueError(("I coefficient", g, j))
            if sum(k for key, k in w.items() if key.startswith("J")) > den:
                raise ValueError(("J coefficient", g, j))
            bound = Fraction(sum(k * cap[key] for key, k in w.items()), den) - 97
            if bound >= target + 1:
                raise ValueError(("capacity", g, j, bound))
            bounds.append(bound)

        total = checked = 0
        for z, p in trajectories(g):
            total += 1
            a = entries(g, z, p)
            fixed = z[1] == "X" and p[end] == p[1]
            for j in range(1, end):
                if z[j] == "X" and p[j + 1] == p[j] and not fixed:
                    continue
                den, w = rows[g, j]
                if sum(k * a.get(key, 0) for key, k in w.items()) < den * (8 - p[end]):
                    raise ValueError(("disk", g, j, z, p))
                checked += 1
        print(f"{g}  trajectories={total:4}  checks={checked:5}  "
              f"max={max(bounds)} < {target + 1}")


if __name__ == "__main__":
    check()
