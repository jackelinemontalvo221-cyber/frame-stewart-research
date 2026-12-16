"""Exact verification of the 5--9 cover certificates through 64 disks.

Run python -B research/next32/check_mid64_flow.py from the project root.
All calculations use the Python standard library.
"""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check_many_flow import DEN, X_CAP, check_tree


# (number of covers, disk-count cap) -> (base saving, twice the multiplier)
CASES = {
    (5, 46): (73, 5),
    (5, 47): (75, 3),
    (5, 48): (93, 1),
    (6, 46): (56, 5),
    (6, 47): (72, 1),
    (7, 46): (51, 1),
    (8, 46): (46, 1),
    (9, 46): (41, 1),
}


def read():
    rows = {key: {} for key in CASES}
    filename = Path(__file__).with_name("mid64_flow_weights.txt")
    for line in filename.read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        b, k, path, *terms = line.split()
        key = int(b), int(k)
        path = tuple(tuple(map(int, triple.split(":"))) for triple in path.split(","))
        weights = {}
        for term in terms:
            name, value = term.split("=")
            if name in weights or int(value) <= 0:
                raise ValueError(("bad weight", term))
            weights[name] = int(value)
        if path in rows[key]:
            raise ValueError(("duplicate leaf", key, path))
        rows[key][path] = weights
    return rows


def bound(b, k, twice_theta, weights):
    caps = {"n": k}
    for i in range(1, b + 2):
        for suffix, cap in X_CAP.items():
            caps[f"x{i}.{suffix}"] = cap
        caps[f"c{i}"] = 4 if i <= b else 3
        caps[f"a{i}.2"], caps[f"a{i}.3"] = 6, 18
        if i >= 2:
            caps[f"u{i}"], caps[f"w{i}"] = 2, 2
            caps[f"r{i}.2"], caps[f"r{i}.3"] = 6, 18
            caps[f"d{i}.4"], caps[f"d{i}.2"] = 16, 5
            if i <= b:
                caps[f"f{i}"] = 8
    total = sum(caps[key] * value for key, value in weights.items())
    if weights.get("n", 0) > 16 * DEN:
        raise ValueError("disk-count coefficient exceeds 16")
    for i in range(1, b + 2):
        total -= 2 * min(weights.get(f"c{i}", 0), twice_theta * DEN // 2)
    return Fraction(total, DEN) - 369


def edge_cost(weights, i, start, finish, moves):
    """All columns except n and the X inverse costs."""
    value = 0
    if moves == 1:
        letter = "u" if start else ("w" if finish else "c")
        value += weights.get(f"{letter}{i}", 0)
    if not start and not finish and moves == 2:
        value += weights.get(f"f{i}", 0)
    for name, outside in (("r", not start), ("a", not finish)):
        if outside and moves <= 3:
            value += weights.get(f"{name}{i}.3", 0)
        if outside and moves == 1:
            value += weights.get(f"{name}{i}.2", 0)
    if not start and finish:
        value += max(0, 4 - moves) * weights.get(f"d{i}.4", 0)
        if moves == 2:
            value += weights.get(f"d{i}.2", 0)
    return value


def verify_path(b, path, w):
    cuts = {j for a, j, t in path}
    jumps = defaultdict(list)
    for a, j, t in path:
        jumps[t].append(a)

    def price(i, p):
        v = sum(max(0, r - p) * w.get(f"x{i}.{r}", 0) for r in (2, 4, 8, 16))
        v += int(p <= 3) * w.get(f"x{i}.3", 0)
        v += int(p == 2) * w.get(f"x{i}.t", 0)
        return v

    layers = [{(False, 0): w.get("n", 0)}]
    for i in range(1, b + 2):
        costs = {}
        fees = [price(i, p) for p in range(16)]
        for (start, p), cost in layers[-1].items():
            for finish in (False, True):
                for q in range(p, 16):
                    moves = q - p
                    if moves == 0 and (not (start and finish) or i - 1 in cuts):
                        continue
                    if moves == 1 and start and finish:
                        continue
                    paid = cost + edge_cost(w, i, start, finish, moves)
                    if finish:
                        paid += fees[q]
                    dest = (finish, q)
                    costs[dest] = min(paid, costs.get(dest, paid))
        for a in jumps[i]:
            for (inside, q), cost in layers[a].items():
                if inside:
                    paid = cost + sum(price(j, q) for j in range(a + 1, i + 1))
                    dest = (True, q)
                    costs[dest] = min(paid, costs.get(dest, paid))
        layers.append(costs)
    for (inside, q), cost in layers[-1].items():
        if cost < DEN * (16 - q):
            raise ValueError(("underpaid disk", b, path, inside, q))


def check():
    for (b, k), rows in read().items():
        base, twice_theta = CASES[b, k]
        check_tree(b, rows)
        maximum = -369
        for path, weights in rows.items():
            value = bound(b, k, twice_theta, weights)
            if value >= base + 1:
                raise ValueError(("capacity", b, k, path, value))
            maximum = max(maximum, value)
            verify_path(b, path, weights)
        print(f"b={b}  k*={k}  leaves={len(rows):2}  "
              f"max={maximum} < {base + 1}")


if __name__ == "__main__":
    check()
