"""Exact verification of the long-block two-cover cases in two-long.md.
No optimization packages are needed. Run python -B research/next32/check_two_long.py.
"""
from itertools import product
from pathlib import Path

from check_two_66 import positions
from check_zero_all import D

DEN = 10**7
SHORT, MID, LONG = (3, 5), (5, 7), (5, 7, 9)
CASES = {
    "A": ((7, 17, 7, 16), (SHORT, LONG, SHORT, LONG), 134),
    "B": ((15, 9, 15, 16), (LONG, MID, LONG, LONG), 134),
    "C": ((15, 25, 15, 16), (LONG, LONG, LONG, LONG), 124),
}


def graph(group, pair):
    lengths, cuts, _ = CASES[group]
    obs = positions(lengths, cuts)
    caps = {"n": 55}
    edges = []
    for i in range(1, len(obs)):
        left, a = obs[i-1]
        right, b = obs[i]
        pre, final = i == 1, i == len(obs)-1
        same = left == right
        cross = not pre and not final and not same
        merge = cross and left in (1, 2)
        gap = 0 if pre else lengths[left]-a
        if cross and min(gap, b-1) < 2:
            raise ValueError("need two intervening steps on each side")
        layer = []

        def pay(label, cap, value):
            if value:
                key = f"{i}.{label}"
                if caps.setdefault(key, cap) != cap:
                    raise ValueError("inconsistent cap")
                fees[key] = value

        def vacate(name, m):
            pay(name+"one", 3, m == 1)
            pay(name+"3", 9, m <= 3)
            pay(name+"4", 21, max(0, 4-m))
            pay(name+"8", 97, max(0, 8-m))

        def charge(u, v, p, q, small):
            m = q-p
            uv = u+v
            if v == "X":
                vacate("X", q)
                pay("X16", 369, 16-q)
            if v == "F" or (v == "W" and cross):
                vacate("in"+v, m)
            if u == "F" or (u == "W" and cross):
                vacate("out"+u, m)
            if pre:
                pay("preF", 1, v == "F" and m == 1)
                return

            if merge:
                if uv == "WW" and not small:
                    pay("four8", 31, max(0, 8-m))
                joined = uv == "WX" or small
                counted = int(joined or (u == "X" and m > 0))
                value = 16-p if u == "X" or joined else 0
                branch = pair[left-1]
                if branch == 0:
                    pay("merge", 3690, 10*value-31*counted)
                elif branch == 1:
                    pay("merge", 320, value-8*counted)
                else:
                    pay("merge", 180, value-15*counted)
                    pay("large", -21, -counted)

            if m == 0 or uv == "XX" or (same and uv == "WW"):
                return
            pay(uv, 2 if v == "O" else 1, m == 1)
            if v != "O":
                pay(uv+"two", 3, m == 2)
                pay(uv+"4", 9, max(0, 4-m))
                pay(uv+"8", 49, max(0, 8-m))
            if v == "X":
                pay("toX4", 16, max(0, 4-m))
                pay("toX2", 5, m == 2)
            if final:
                return
            fx, xf, fw, wf, wx, xw, ww = (
                int(uv == key and m == 1)
                for key in ("FX", "XF", "FW", "WF", "WX", "XW", "WW"))
            if same:
                pay("ax", 1, fx+xf)
                pay("aw", 1, fw+wf)
                pay("xw", 1, xw+wx)
            else:
                pay("orientl", 2, 2*fx+xw+xf)
                pay("orientr", 2, 2*xf+wx+fx)
                pay("or", 1, fx+xf+(uv == "FF" and m == 2))
                if gap >= 4:
                    pay("joint", 2, fx+(uv == "FW" and m == 2)+ww+xw)
                if b >= 5:
                    pay("joint2", 2, xf+(uv == "WF" and m == 2)+ww+wx)

        for u, v in product("H" if pre else "XWF", "XO" if final else "XWF"):
            fixed = u == v == "X" or (same and u == v == "W")
            for p in range(1 if pre else 16):
                for q in range(p, 16):
                    m = q-p
                    if m == 0 and not (fixed or (pre and v == "W")
                                       or (final and u+v == "WO")):
                        continue
                    if m == 1 and (fixed or (same and u == v == "F")
                                   or (cross and "X" not in (u, v) and "F" in (u, v))):
                        continue
                    for small in range(2 if merge and u+v == "WW" else 1):
                        fees = {}
                        charge(u, v, p, q, small)
                        layer.append(((u, p), (v, q), fees))
        edges.append(layer)
    return caps, edges


def verify(group, pair, weights):
    caps, layers = graph(group, pair)
    if not set(weights) <= set(caps) or min(weights.values()) <= 0:
        raise ValueError("invalid weight")
    previous = {("H", 0): weights.get("n", 0)}
    for layer in layers:
        current = {}
        for before, after, fees in layer:
            if before not in previous:
                continue
            value = previous[before]+sum(weights.get(k, 0)*v for k, v in fees.items())
            if after not in current or value < current[after]:
                current[after] = value
        previous = current
    if not previous or any(t < (16-q)*DEN for (_, q), t in previous.items()):
        raise ValueError(("path", group, pair))
    total = sum(caps[k]*v for k, v in weights.items())
    if total >= (370+CASES[group][2])*DEN:
        raise ValueError(("capacity", group, pair, total))
    return total-369*DEN


def check():
    if any(10*D[t] > 31*t for t in range(11)) or D[20] != 111:
        raise ValueError("split cost")
    if any(D[t] > 8*t-49 for t in range(11, 21)):
        raise ValueError("split cost")
    required = set(product(CASES, range(3), range(3)))
    rows = {}
    path = Path(__file__).with_name("two_long_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        group, i, j, *terms = line.split()
        key = group, int(i), int(j)
        if key in rows or key not in required:
            raise ValueError("invalid row")
        weights = {}
        for term in terms:
            name, value = term.split("=")
            if name in weights:
                raise ValueError("repeated weight")
            weights[name] = int(value)
        rows[key] = verify(group, key[1:], weights)
    if required != set(rows):
        raise ValueError("missing rows")
    for group in CASES:
        largest = max(rows[group, i, j] for i, j in product(range(3), repeat=2))
        print(f"{group}  upper={largest}/{DEN}  floor={largest//DEN}  "
              f"budget={CASES[group][2]}")


if __name__ == "__main__":
    check()
