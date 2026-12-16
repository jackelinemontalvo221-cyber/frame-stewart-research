"""Independent verification of the 16 two-cover certificates.

Enumerate monotone clock readings first, and realize the allowed rod types.
No imports from the certificate generator or the primary verifier.
"""
from itertools import combinations_with_replacement, product
from pathlib import Path
from fractions import Fraction

# Observation types for each word. Equal lowercase letters denote a common block.
SHAPES = dict(A="aabb", B="aabb", C="abb", D="aab", E="ab")
GOAL = dict(A=28, B=30, C=35, D=34, E=40)


def resource(name, b, z=None, p=None):
    if name == "n":
        return 34 if z is None else 1
    if name[0] == "I":
        assert name in {"IW", "IF"}
        return 1 if z is None else int(z[1] == name[1] and p[1] == 1)
    i = int(name[1])
    if name[0] == "J":
        return 2 if z is None else int(z[i] != "X" and z[-1] == "O" and p[-1]-p[i] == 1)
    if name[0] == "D":
        j = int(name[3])
        assert j > i and len(name) == 5
        if z is None:
            return 2 if name[4] == "O" else 1
        return int(z[i]+z[j] == name[2::2] and p[j]-p[i] == 1)
    pole = name[0]
    rank = int(name[-1])
    assert pole in "XW" and rank in (3, 4, 8)
    if z is None:
        return {3: 9, 4: 21, 8: 97}[rank]
    if z[i] != pole:
        return 0
    if pole == "X":
        cost = p[i]
    else:
        assert rank != 8 and name[2] in "+-"
        a, c = (0, b) if i < b else (b-1, len(p)-1)
        cost = p[i]-p[a] if name[2] == "-" else p[c]-p[i]
    return int(cost <= 3) if rank == 3 else max(rank-cost, 0)


def audit(case, rows):
    pattern = "H" + SHAPES[case] + "T"
    n = len(pattern)-1
    b = pattern.index("b")
    assert sorted(rows) == list(range(1, n))
    bounds = []
    for den, weights in rows.values():
        assert den > 0 and min(weights.values()) >= 0
        for first, amount in [("I", 2), ("J", 1)]:
            assert sum(w for key, w in weights.items() if key[0] == first) <= den*amount
        bound = Fraction(sum(w*resource(k, b) for k, w in weights.items()), den)-97
        assert bound < GOAL[case]+1
        bounds.append(bound)
    words = ["H"+"".join(z)+end for z in product("XWF", repeat=n-1) for end in "XO"]
    total = 0
    for last in combinations_with_replacement(range(1, 8), n):
        p = (0,)+last
        zero = [i for i in range(1, n) if p[i] == p[i+1]]
        one = [i for i in range(1, n) if p[i]+1 == p[i+1]]
        same = ["XX,WW" if pattern[i:i+2] in ("aa", "bb") else "XX" for i in range(n)]
        for z in words:
            if any(z[i:i+2] not in same[i] for i in zero):
                continue
            if any(z[i:i+2] in same[i] for i in one):
                continue
            if case == "A":
                if (1 in one and z[1:3] == "FF") or (3 in one and z[3:5] == "FF"):
                    continue
                if 2 in one and z[2] == "F" and z[3] != "X":
                    continue
            for j, (den, weights) in rows.items():
                if j in zero and z[j] == "X" and (p[1] != p[-1] or z[1] != "X"):
                    continue
                marginal = sum(w*resource(key, b, z, p) for key, w in weights.items())
                assert marginal >= den*(8-p[-1]), (case, j, z, p)
                total += 1
    print(case, "verified", total, "pairs; maximum bound", max(bounds))
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    root = Path(__file__).resolve().parents[1] / "next"
    groups = {key: {} for key in SHAPES}
    for line in (root / "two_trajectory_weights.txt").read_text(encoding="ascii").splitlines():
        if line.strip() and not line.startswith("#"):
            g, j, den, *terms = line.split()
            vals = {k: int(v) for k, v in (pair.split("=") for pair in terms)}
            assert len(vals) == len(terms) and int(j) not in groups[g]
            groups[g][int(j)] = int(den), vals
    print("Total inequalities", sum(audit(g, rows) for g, rows in groups.items()))
