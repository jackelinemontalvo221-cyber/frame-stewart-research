"""Exact verification of two-cover inequalities for slope 32, n <= 61.

Run python -B research/next32/check_two_61.py. Only the standard library
and the existing trajectory enumerator in ../next are needed.
"""
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'next'))
from check_two_trajectories import CASES, entries, trajectories


# (reference disk count, integer upper bound for Omega, with u>=3 and w>1)
CAPS = dict(A=(46, 123), B=(47, 130), C=(47, 139), D=(48, 141), E=(49, 149))
# Case, interval index, denominator and sparse integer numerators.
WEIGHTS = """
A 1 12 W2+.3=4 X3.8=4 W3-.3=7 X4.8=5 W4+.3=9 X5.8=3 IW=12 IF=12 D1X2F=4 D2X3W=4 D2X3F=4 D2W3W=12 D2W3F=7 D3F4X=1 D3F5X=3 J4=12 D4W5X=3 D4F5X=3 x1one=4 p2=4
A 2 1211 X1.8=282 W1-.3=455 W1+.3=455 X2.8=173 W2-.3=154 W2+.3=455 X3.8=77 X4.8=406 W4-.3=448 X5.8=273 IW=1211 IF=455 D1F2X=218 D1F2W=455 D1X3W=192 D2X3W=1019 D2W3X=455 D2W3W=840 D2F3X=455 D2W4W=371 D3F4X=154 J4=819 D4W5X=392 D4W5O=392 ffd1=455 p2=455
A 3 749 X1.8=200 W1-.3=346 X2.8=214 W2+.3=535 X3.8=34 W3+.3=98 X4.8=96 X5.8=205 IW=749 IF=346 D2W3W=365 D2W3F=102 D2W4W=384 D3X4F=96 D3F4X=361 D3W5X=4 J4=581 D4W5X=130 D4W5O=168 p2=519
A 4 14 X1.8=4 W1+.3=8 X2.8=4 W2-.3=2 W2+.3=7 X3.8=3 X4.8=3 IW=14 IF=7 D1F2W=1 D2W3W=14 J4=14 D4X5O=2 D4W5X=14 p2=11
B 1 8 W1+.3=2 W2-.3=2 X3.8=2 W3-.4=3 X4.8=4 W4+.3=6 X5.8=2 IW=8 IF=7 D1X2F=6 D1F2X=2 D1F2F=2 D2X3F=2 D2W3W=5 D2W3F=6 D2F3F=2 D2F4W=1 D3X4F=4 D3F4F=6 D3F5X=2 J4=8 D4W5X=2 D4F5X=2 x1one=2
B 2 4 W3+.3=4 X4.8=3 W4-.3=3 W4+.3=1 X5.8=1 IW=4 D1F2F=4 D2X3W=4 D2X3F=4 D2W3X=4 D2W3W=4 D2W3F=4 D3X4F=4 D3F4F=4 J4=4 D4W5X=2 D4F5X=3 x1one=4
B 3 273 X1.8=54 W1-.3=168 X2.8=72 W2-.3=126 W2+.3=42 X3.8=42 W3-.3=168 X4.8=14 W4-.3=42 X5.8=91 IW=273 IF=210 D1F2F=168 D1W3W=42 D1W3F=42 D2W3W=217 D2W3F=168 D2F3X=42 D2F3W=231 D2F3F=168 D2W4W=14 D3F4X=217 J4=273 D4F5X=28
B 4 357 X1.8=81 W1+.3=210 X2.8=73 W2-.3=154 X3.8=70 W3+.3=203 X4.8=133 W4+.3=147 IW=357 IF=357 D1F2F=210 D1W3W=147 D2W3F=203 D2F3W=154 D2W4W=210 D3F4F=147 J4=357 D4X5O=105 D4W5X=357 D4F5X=357
C 1 4 W2-.4=2 X3.8=3 W3-.3=3 W3+.3=1 X4.8=1 IW=4 IF=4 D1X2W=2 D1X2F=4 D1W2X=4 D1W2W=2 D1W2F=4 D1F2X=4 D1F2W=2 D1F2F=4 D2X3F=4 D2F3F=4 J3=4 D3W4X=2 D3F4X=3 x1one=4
C 2 6 n=4 X1.8=1 X2.3=2 W2+.3=2 X3.8=2 W3-.3=6 X4.8=2 IW=6 IF=6 D1W2W=6 D1W2F=2 D1F2W=6 D1F2F=2 D2X3F=6 D2F3X=4 D2F3F=6 J3=6 D3F4X=2 x1one=5
C 3 35 X1.8=10 X2.8=14 W2+.3=35 X3.8=11 W3+.3=35 IW=35 IF=35 D1W2W=35 D1W2F=35 D1F2W=35 D1F2F=35 D2F3X=22 D2F3F=35 J3=35 D3X4O=15 D3W4X=35 D3F4X=35
D 1 4 W1+.3=4 W2-.3=4 X3.8=3 X4.8=1 IW=4 IF=4 D1X2F=4 D1F2X=4 D1F2F=4 D2X3W=4 D2X3F=4 D2W3W=4 D2W3F=4 D2F3W=4 D2F3F=4 J3=4 D3W4X=3 D3F4X=3 x1one=4
D 2 42 n=28 X1.8=5 W1+.3=28 X2.8=2 X2.3=14 W2-.3=28 X3.8=14 X4.8=14 IW=42 IF=42 D1F2X=4 D1F2F=28 D1X3W=14 D1X3F=14 D1W3W=14 D1W3F=14 D2X3W=28 D2X3F=28 D2W3X=14 D2W3W=28 D2W3F=28 D2F3X=14 D2F3W=28 D2F3F=28 J3=42 x1one=35
D 3 7 X1.8=2 W1-.3=7 X2.8=2 W2+.4=1 W2+.3=5 X3.8=3 IW=7 IF=7 D1F2X=4 D1F2F=7 D2W3W=6 D2W3F=6 D2F3X=4 D2F3W=7 D2F3F=7 J3=7 D3X4O=1 D3W4X=7 D3F4X=7
E 1 12 n=12 X1.8=1 X1.3=6 X2.8=5 X3.8=3 IW=12 IF=12 D1X2W=12 D1X2F=12 D1W2X=4 D1W2W=12 D1W2F=12 D1F2X=4 D1F2W=12 D1F2F=12 J2=12 D2W3X=6 D2F3X=6 x1one=11 p2=12
E 2 28 n=28 X1.8=9 X1.3=14 X2.8=12 IW=28 IF=28 D1W2W=28 D1W2F=28 D1F2W=28 D1F2F=28 J2=28 D2X3O=8 D2W3X=28 D2F3X=28 x1one=7 p2=28
"""


def resources(g, z=None, p=None):
    a = entries(g, z, p)
    if z is None:
        a["n"] = CAPS[g][0]
        a["x1one"] = 3
        if g == "A":
            a["ffd1"] = 3
        if g in "AE":
            a["p2"] = 9
        return a
    if z[1] == "X" and p[1] == 1:
        a["x1one"] = 1
    if g == "A" and z[1:3] == "FF" and p[2] - p[1] == 2:
        a["ffd1"] = 1
    if g in "AE" and z[1] != "X" and p[1] <= 2:
        a["p2"] = 1
    return a


def read_rows():
    rows = {}
    for line in WEIGHTS.strip().splitlines():
        g, j, den, *coeffs = line.split()
        j, den = int(j), int(den)
        wt = {}
        for term in coeffs:
            name, v = term.split("=")
            if name in wt or int(v) <= 0:
                raise ValueError(("bad coefficient", term))
            wt[name] = int(v)
        if den <= 0 or (g, j) in rows:
            raise ValueError(("bad row", g, j))
        rows[g, j] = (den, wt)
    expected = {(g, j) for g, (left, right, _) in CASES.items()
                for j in range(1, len(left) + len(right) + 1)}
    if set(rows) != expected:
        raise ValueError("wrong list of cases")
    return rows


def check():
    rows = read_rows()
    for g, (left, right, _) in CASES.items():
        cap = resources(g)
        bounds = []
        end = 1 + len(left) + len(right)
        for j in range(1, end):
            den, w = rows[g, j]
            bound = Fraction(sum(v * cap[name] for name, v in w.items()), den)
            if bound >= CAPS[g][1] + 1:
                raise ValueError(("upper bound", g, j, bound))
            if w.get("n", 0) > den:
                raise ValueError(("disk count", g, j))
            if sum(v for name, v in w.items() if name.startswith("I")) > 2 * den:
                raise ValueError(("initial direct moves", g, j))
            if sum(v for name, v in w.items() if name.startswith("J")) > den:
                raise ValueError(("final direct moves", g, j))
            bounds.append(bound)

        total = checked = 0
        for z, p in trajectories(g):
            total += 1
            a = resources(g, z, p)
            fixed = z[1] == "X" and p[end] == p[1]
            for j in range(1, end):
                if z[j] == "X" and p[j + 1] == p[j] and not fixed:
                    continue
                den, w = rows[g, j]
                if sum(v * a.get(name, 0) for name, v in w.items()) < den * (8 - p[end]):
                    raise ValueError(("trajectory", g, j, z, p))
                checked += 1
        print(f"{g}: trajectories={total} checks={checked} max={max(bounds)}")


if __name__ == "__main__":
    check()
