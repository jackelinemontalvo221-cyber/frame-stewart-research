"""Integer certification of the two-cover 32-slope bound through n=62.

Run python -B research/next32/check_two_62.py. Uses only the standard library.
The 16-slope enumerator is imported but its older weights are not used.
"""
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "next"))
from check_two_trajectories import CASES, entries, trajectories


# Case, minimum-height interval, denominator, nonzero integer numerators.
WEIGHTS = """
L 1 12 X3.8=2 X4.8=4 X5.8=3 IW=10 D1X2F=6 D1F2X=10 D2X3W=8 D2W3W=18 D2W3F=6 D3X4F=8 ab2W3W=6 preX-1=6 preW+1=6 two0W1W=6 one0W2W=2 tailX8=3 one3WtailX=2 one3FtailX=4 two3FtailX=2 one4WtailX=4 one4XtailW=12 one4WtailW=24 two4WtailW=12
L 2 422 X1.8=38 W1+.3=36 X2.8=48 W2+.4=20 W2+.3=30 X3.8=40 X4.8=85 D1F2W=36 D1X3W=41 D2X3W=381 D2W3X=221 D2W3W=421 D2W3F=40 D2F3X=136 D3F4X=44 D3F5X=16 D4W5X=170 x1one=67 ab2W3W=19 ab2F5X=50 ffd1=36 preX-1=175 preF-1=86 preW+3=86 preW+1=89 one0X1W=86 one0W1W=544 two0W1W=89 one0X2W=36 two0W2W=122 tailX8=211 two2WtailX=66 one3WtailX=41 one4XtailW=419 one4WtailW=844 two4WtailW=422
L 3 318 X1.8=55 X2.8=65 W2+.4=44 X3.8=60 X4.8=12 X5.8=106 IW=318 IF=192 D1X4W=26 D2X3W=154 D2W3W=364 D2W3F=210 D2W4W=14 D3X4F=12 D3F4X=292 ab2W3W=104 ab3F5X=62 one0X1W=192 one0W1W=192 two0W1W=192 tailX8=20 one3WtailX=180 two3FtailX=30 two3WtailW=138 one4WtailX=12 one4XtailW=80 one4WtailW=570 two4WtailW=114
L 4 455 X1.8=106 X2.8=104 X3.8=105 X4.8=56 IF=371 D1F2X=40 D2X3W=126 D2W3X=266 D2W3W=686 D2W3F=315 D2X4W=56 D2W4W=140 D4X5O=175 ab2W3W=315 ab2W4W=56 one0X1W=371 one0W1W=742 two0W1W=371 one0W2W=84 tailX8=84 one4WtailX=371 one4FtailX=56 one4XtailW=280 one4WtailW=623 two4WtailW=168
A 1 150 W1-.3=6 W1+.3=19 X2.8=2 W2-.3=4 W2+.3=6 X3.8=23 W3-.3=8 X4.8=90 W4+.3=115 X5.8=35 IW=150 IF=25 D1X2F=152 D1W2F=2 D1F2X=148 D2X3W=107 D2X3F=2 D2W3W=257 D2W3F=115 D2X4W=35 D2W4W=35 D2F5X=4 D3X4F=150 D3F4X=40 D3W5X=15 J4=150 D4W5X=65 D4F5X=80 x1one=25 ab1X2F=2 ab2W3W=107 ab2F4X=2 ab2W4W=35 ab3F5X=15 ffd1=2
A 2 240 X1.8=23 W1-.3=116 X2.8=35 W2+.4=50 W2+.3=8 X3.8=26 X4.8=96 W4-.3=132 X5.8=60 IW=240 IF=89 D1X2F=5 D1W2F=26 D1F2X=49 D1F2W=58 D1W3X=31 D2X3W=132 D2W3X=45 D2W3W=206 D2W3F=26 D2F3X=116 D2X4W=108 D2W4W=108 D3F4X=28 D3W5X=26 J4=240 D4W5X=60 D4F5X=60 x1one=182 ab1W3W=31 ab2W3W=45 ab2W4X=8 ab2W4W=48 ab2F5X=58 ffd1=58
A 3 21 X1.8=6 W1-.3=21 X2.8=4 W2-.3=1 W2+.4=1 X3.8=2 X4.8=2 X5.8=7 IW=21 IF=20 D1F2X=8 D1F2W=9 D1W3W=7 D1W3F=7 D1W4W=1 D2X3W=10 D2W3X=3 D2W3W=21 D2W3F=11 D2F3X=5 D2X4W=4 D2W4W=9 D3X4F=4 D3W4X=2 D3F4X=12 D3W5X=9 J4=21 D4W5X=4 ab1W4W=8 ab2W3W=10 ffd1=1
A 4 196 X1.8=39 W1-.3=77 X2.8=31 X3.8=49 X4.8=77 W4-.3=119 IW=196 IF=108 D1W4W=31 D2X3W=98 D2W3X=70 D2W3W=361 D2W3F=119 D2X4W=77 D3F4X=70 J4=196 D4X5O=14 D4W5X=196 D4F5X=196 ab2W3W=119 ab2W4W=77
B 1 30 W1-.3=1 W1+.3=4 W2-.3=2 X3.8=5 W3-.4=1 X4.8=18 W4+.3=23 X5.8=7 IW=30 IF=30 D1X2F=30 D1F2X=5 D1F2F=5 D2X3W=22 D2X3F=2 D2W3W=50 D2W3F=23 D2F3W=22 D2F3F=2 D2X4W=7 D2W4W=7 D2F4W=7 D3X4F=30 D3F4F=30 D3W5X=3 D3F5X=8 J4=30 D4W5X=13 D4F5X=16 x1one=5 ab2W3W=21 ab2W4W=7 ab3F5X=3
B 2 840 X1.8=79 W1-.3=275 X2.8=120 W2-.3=199 W2+.4=197 W2+.3=4 X3.8=76 W3-.4=38 X4.8=336 W4-.4=229 W4+.3=153 X5.8=229 IW=840 IF=491 D1W2F=199 D1F2F=502 D1X3W=218 D2X3W=355 D2X3F=76 D2W3X=231 D2W3W=497 D2F3X=307 D2F3W=573 D2F3F=76 D2F4X=91 D3F4X=149 D3F4F=611 J4=840 D4W5X=153 D4F5X=153 x1one=440 ab1F2F=199 ab2W3W=121 ab2F4X=199
B 3 735 X1.8=171 W1+.3=406 X2.8=144 W2-.3=315 W2+.4=7 X3.8=147 W3-.4=56 W3-.3=161 X5.8=273 IW=735 IF=591 D1W2F=56 D1F2X=15 D1F2F=606 D1W3W=185 D2X3W=406 D2W3W=949 D2W3F=728 D2F3X=21 D2F3W=679 D2F3F=273 D3F4X=735 D3W5X=189 J4=735 ab1W3W=185 ab2W3W=277 ab3F5X=189
B 4 97 X1.8=22 W1-.3=57 X2.8=20 X3.8=19 X4.8=36 W4+.3=40 IW=97 IF=97 D1F2F=57 D1W3F=40 D2W3X=42 D2W3W=194 D2W3F=57 D2F3W=97 D2X4W=54 D3F4F=40 J4=97 D4X5O=29 D4W5X=97 D4F5X=97 ab2W3W=97
C 1 20 X2.8=3 W2+.3=17 X3.8=12 W3+.3=20 X4.8=5 IW=20 IF=20 D1X2W=23 D1X2F=20 D1W2X=2 D1W2W=20 D1W2F=17 D1F2X=2 D1F2W=20 D1F2F=17 D2X3F=20 D2F3X=1 D2F3F=20 D2F4X=5 J3=20 D3W4X=5 D3F4X=12 x1one=20 ab1X2F=3 ab1X2W=3 ab2F4X=3 p2=3
C 2 33 X1.8=12 X2.8=6 W2-.4=11 X3.8=3 W3+.3=15 X4.8=12 IW=33 IF=33 D1W2X=12 D1W2W=16 D1W2F=22 D1F2X=12 D1F2W=16 D1F2F=22 D1W3W=6 D1F3W=6 D2X3F=6 D2W3X=9 D2F3X=36 D2F3F=15 D2W4X=5 J3=33 ab2F3X=12 ab2F4X=6 p2=29
C 3 24 X1.8=8 X2.8=6 W2-.4=5 X3.8=10 W3-.4=8 IW=24 IF=24 D1X2W=1 D1W2W=11 D1W2F=10 D1F2W=11 D1F2F=10 D2F3F=16 J3=24 D3X4O=8 D3W4X=24 D3F4X=24 p2=22
D 1 4 W1+.3=4 W2-.3=4 X3.8=3 X4.8=1 IW=4 IF=4 D1X2F=4 D1F2X=4 D1F2F=4 D2X3W=4 D2X3F=4 D2W3W=4 D2W3F=4 D2F3W=4 D2F3F=4 J3=4 D3W4X=3 D3F4X=3 x1one=4
D 2 20 X1.8=5 W1-.3=10 X2.8=5 W2-.3=10 W2+.4=10 X3.8=6 X4.8=4 IW=20 IF=16 D1X2F=5 D1W2F=14 D1F2X=5 D1F2F=24 D1W3W=6 D1W3F=6 D2X3W=10 D2X3F=10 D2W3W=4 D2W3F=4 D2F3X=12 D2F3W=20 D2F3F=20 D2F4X=8 J3=20 D3W4X=8 D3F4X=8 ab1F2F=10 ab2F3X=10
D 3 7 X1.8=2 W1-.3=7 X2.8=2 W2+.4=1 W2+.3=5 X3.8=3 IW=7 IF=7 D1F2X=4 D1F2F=7 D2W3W=6 D2W3F=6 D2F3X=4 D2F3W=7 D2F3F=7 J3=7 D3X4O=1 D3W4X=7 D3F4X=7
E 1 12 n=12 X1.8=1 X1.3=6 X2.8=5 X3.8=3 IW=12 IF=12 D1X2W=12 D1X2F=12 D1W2X=4 D1W2W=12 D1W2F=12 D1F2X=4 D1F2W=12 D1F2F=12 J2=12 D2W3X=6 D2F3X=6 x1one=11 p2=12
E 2 28 n=28 X1.8=9 X1.3=14 X2.8=12 IW=28 IF=28 D1W2W=28 D1W2F=28 D1F2W=28 D1F2F=28 J2=28 D2X3O=8 D2W3X=28 D2F3X=28 x1one=7 p2=28
"""

# In L, the chronological order is P,1,2,3,4,T,5.
# P and T are the extra observations in the first and tail blocks.
def extended_paths(z, p):
    for pre in "XWF":
        for a in range(p[1] + 1):
            if a == 0 and pre != "W":
                continue
            if a == p[1] and not (pre == z[1] == "X"):
                continue
            if p[1] - a == 1 and ((pre == z[1] == "X") or
                                    (pre == "F" and z[1] != "X")):
                continue
            for tail in "XWF":
                for b in range(p[4], p[5] + 1):
                    if b == p[4] and not (tail == z[4] == "X"):
                        continue
                    if b == p[5] and not ((tail == z[5] == "X") or
                                         (tail == "W" and z[5] == "O")):
                        continue
                    if b - p[4] == 1 and ((tail == z[4] == "X") or
                                           (z[4] == "F" and tail != "X") or
                                           (z[4] == "W" and tail == "F")):
                        continue
                    if p[5] - b == 1 and tail == z[5] == "X":
                        continue
                    yield pre, a, tail, b


def resources(g, z=None, p=None, extra=None, short=False):
    """Return a vector for one disk, or capacities if z is None."""
    base = "A" if g == "L" else g
    a = entries(base, z, p)
    cap = z is None
    end = 1 + len(CASES[base][0]) + len(CASES[base][1])
    if cap:
        a["n"] = 49
    if cap or (z[1] == "X" and p[1] == 1):
        a["x1one"] = 3 if cap else 1
    if g in "LA" and (cap or (z[1:3] == "FF" and p[2]-p[1] == 2)):
        a["ffd1"] = 3 if cap else 1
    if g in "CE" and (cap or (z[1] != "X" and p[1] <= 2)):
        a["p2"] = (18 if short else 9) if cap else 1

    # Only pairs with a single physical peg at each end are used.
    for i in range(1, end):
        for j in range(i+1, end+1):
            if cap:
                for u in "XWF":
                    for v in ("X" if j == end else "XWF"):
                        distinct = ((u == "X") != (v == "X") or
                                    (base == "A" and u == v == "W" and i < 3 <= j))
                        a[f"ab{i}{u}{j}{v}"] = 3 if distinct else 4
            elif p[j] - p[i] == 2 and z[j] != "O":
                a[f"ab{i}{z[i]}{j}{z[j]}"] = 1

    if g != "L":
        return a
    if cap:
        a.update({"preX-1": 3, "preF-1": 1, "preW+1": 3,
                  "preW+3": 9, "tailX8": 97})
    else:
        pre, before, tail, after = extra
        a["preX-1"] = int(pre == "X" and before == 1)
        a["preF-1"] = int(pre == "F" and before == 1)
        a["preW+1"] = int(pre == "W" and p[1] - before == 1)
        a["preW+3"] = int(pre == "W" and p[1] - before <= 3)
        a["tailX8"] = (8-after) if tail == "X" else 0

    # All pairs in the next two lists have distinct endpoint pegs.
    for j in (1, 2):
        for u in "XW":
            for steps, name in ((1, "one"), (2, "two")):
                key = f"{name}0{u}{j}W"
                if cap:
                    a[key] = 1 if steps == 1 else 3
                elif pre == u and z[j] == "W" and p[j]-before == steps:
                    a[key] = 1
    for i in (2, 3, 4):
        for u in "XWF":
            for v in "XW":
                if not ((u == "X") != (v == "X") or
                        (i >= 3 and u == v == "W")):
                    continue
                for steps, name in ((1, "one"), (2, "two")):
                    key = f"{name}{i}{u}tail{v}"
                    if cap:
                        a[key] = 1 if steps == 1 else 3
                    elif z[i] == u and tail == v and after-p[i] == steps:
                        a[key] = 1
    return a


def rows():
    out = {}
    for line in WEIGHTS.strip().splitlines():
        g, j, den, *coeffs = line.split()
        j, den = int(j), int(den)
        weights = {}
        for term in coeffs:
            name, v = term.split("=")
            if name in weights or int(v) <= 0:
                raise ValueError(("coefficient", term))
            weights[name] = int(v)
        if (g, j) in out or den <= 0:
            raise ValueError(("row", g, j))
        out[g, j] = den, weights
    expected = {(g, j) for g in "LABCDE"
                for j in range(1, len(CASES["A" if g == "L" else g][0]) +
                               len(CASES["A" if g == "L" else g][1]) + 1)}
    if set(out) != expected:
        raise ValueError("wrong list of cases")
    return out


def check():
    table = rows()
    limits = {"L": (117, 117), "A": (124, 124), "B": (127, 127),
              "C": (132, 135), "D": (132, 132), "E": (149, 158)}
    for g in limits:
        base = "A" if g == "L" else g
        left, right, _ = CASES[base]
        end = 1 + len(left) + len(right)
        bounds = []
        for short in (False, True):
            cap = resources(g, short=short)
            costs = []
            for j in range(1, end):
                den, wt = table[g, j]
                if wt.get("n", 0) > (den if g == "E" else 0):
                    raise ValueError(("disk count", g, j))
                for letter, limit in (("I", 2), ("J", 1)):
                    if sum(v for key, v in wt.items() if key.startswith(letter)) > limit*den:
                        raise ValueError(("direct moves", g, j, letter))
                fee = Fraction(sum(v * cap[name] for name, v in wt.items()), den)
                costs.append(fee)
            if max(costs) >= limits[g][int(short)] + 1:
                raise ValueError(("bound", g, short, max(costs)))
            bounds.append(str(max(costs)))

        count = checked = 0
        for z, p in trajectories(base):
            fixed = z[1] == "X" and p[end] == p[1]
            for extra in extended_paths(z, p) if g == "L" else (None,):
                count += 1
                a = resources(g, z, p, extra)
                for j in range(1, end):
                    if z[j] == "X" and p[j+1] == p[j] and not fixed:
                        continue
                    den, wt = table[g, j]
                    if sum(v*a.get(key, 0) for key, v in wt.items()) < den*(8-p[end]):
                        raise ValueError(("trajectory", g, j, z, p, extra))
                    checked += 1
        print(f"{g}: paths={count} checks={checked} bounds={' '.join(bounds)}")


if __name__ == "__main__":
    check()
