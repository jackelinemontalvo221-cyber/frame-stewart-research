"""Integer verification for the remaining n=92, b=2, r=17 case in two-tall.md."""
from itertools import product
from pathlib import Path
import sys

from check_height_split import split_costs

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"next32"))
from check_two_66 import DEN, positions


def graph(pair):
    lengths = (31, 57, 31, 60)
    cuts = ((5, 7, 9),)*4
    obs = positions(lengths, cuts)
    caps = {"n": 74}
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
            pay(name+"16", 369, 16-m)

        def charge(u, v, p, q, small):
            m = q-p
            uv = u+v
            if v == "X":
                vacate("X", q)
            if v == "F" or (v == "W" and cross):
                vacate("in"+v, m)
            if u == "F" or (u == "W" and cross):
                vacate("out"+u, m)
            if pre:
                pay("preF", 1, v == "F" and m == 1)
                return

            if merge:
                fixed_x = int(u == "X" and m == 0)
                active = int((u == "X" or v == "X" or small) and not fixed_x)
                value = (16-p)*(fixed_x+active)
                if not (fixed_x or active):
                    pay("fourdWW", 31, (uv == "WW")*max(0, 8-m))
                    pay("fouroutW8", 48, (u == "W")*max(0, 8-m))
                    pay("fourinW8", 48, (v == "W")*max(0, 8-m))

                branch = pair[left-1]
                if branch == 0:
                    pay("merge", 3690, 10*value-31*active)
                    pay("big", 12490, 10*value+160*(fixed_x+active)-31*active)
                    pay("max", 9, active)
                elif branch == 1:
                    pay("merge", 320, value-8*active)
                    pay("big", 1200, value+16*(fixed_x+active)-8*active)
                    pay("max", 19, active)
                elif branch == 2:
                    pay("big", 1040, value+16*fixed_x)
                    pay("min", -20, -active)
                    if left == 1 and pair[:2] == (2, 1):
                        lo, hi = pair[2:]
                        if lo <= 7:
                            pay("min2", -20, -active*(p <= hi))
                            pay("mlo", 160+20*hi,
                                fixed_x*(16-p)+active*max(0, lo-p))
                        else:
                            pay("mhi", 320, value-8*active)
                else:
                    pay("min", -35, -active)
                    pay("big", 480, value+16*(fixed_x-active))

            if m == 0 or uv == "XX" or (same and uv == "WW"):
                return
            pay(uv, 2 if v == "O" else 1, m == 1)
            if v != "O":
                pay(uv+"two", 3, m == 2)
                pay(uv+"4", 9, max(0, 4-m))
                pay(uv+"8", 49, max(0, 8-m))
                pay(uv+"16", 209, 16-m)
            if v == "X" or (u == "X" and not final):
                side = "toX" if v == "X" else "fromX"
                pay(side+"4", 16, max(0, 4-m))
                pay(side+"2", 5, m == 2)
                pay(side+"8", 84, max(0, 8-m))
                pay(side+"16", 340, 16-m)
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
                    for small in range(2 if merge and "X" not in u+v else 1):
                        if merge and u+v == "FF" and m == 2 and not small:
                            continue
                        fees = {}
                        charge(u, v, p, q, small)
                        layer.append(((u, p), (v, q), fees))
        edges.append(layer)
    return caps, edges


def verify(pair, weights):
    caps, layers = graph(pair)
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
        raise ValueError(("path", pair))
    total = sum(caps[k]*v for k, v in weights.items())

    if total >= 510*DEN:
        raise ValueError(("capacity", pair, total))
    return total


def check():
    # Run check_height_split.py separately for the four-peg radii.
    costs = split_costs(35)[-1]
    if (any(10*costs[t] > 31*t for t in range(10)) or
            any(costs[t] != 8*t-49 for t in range(10, 20)) or
            any(costs[t] != 16*t-209 for t in range(20, 36))):
        raise ValueError("split costs")
    required = set(product(range(4), repeat=2))
    required.remove((2, 1))
    for a, b in ((1, 4), (5, 5), (6, 6), (7, 7), (8, 15)):
        required.add((2, 1, a, b))
    rows = {}
    path = Path(__file__).with_name("two_tall_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        fields = line.split()
        size = 4 if fields[:2] == ["2", "1"] else 2
        key = tuple(map(int, fields[:size]))
        if key in rows or key not in required:
            raise ValueError("invalid row")
        weights = {}
        for term in fields[size:]:
            name, value = term.split("=")
            if name in weights:
                raise ValueError("repeated weight")
            weights[name] = int(value)
        rows[key] = verify(key, weights)
        print(key, rows[key])
    if required != set(rows):
        raise ValueError("missing rows")
    print(f"{len(rows)} rows, Omega <= {max(rows.values())}/{DEN} < 510.")


if __name__ == "__main__":
    check()
