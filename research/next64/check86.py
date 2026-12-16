"""Check the variable-length path certificates with integer arithmetic.

No external packages. Run with python -B research/next64/check86.py.
"""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "next32"))
from check_many_flow import DEN, X_CAP, check_tree
from check_high_all import expanded
from check_mid64_flow import edge_cost

CAP = {**X_CAP, "32": 1249}
INF = 10**30


def upper(b, k, T, theta2, last, w):
    """Upper bound for 32*l - Q - 1249 - theta*Z, in units 1/DEN."""
    caps = {"n": k}
    for i in range(1, b+2):
        for key, value in CAP.items():
            if str(key) != "32" or T == 32:
                caps[f"x{i}.{key}"] = value
        caps[f"c{i}"] = last if i == b+1 else 4
        caps[f"a{i}.2"], caps[f"a{i}.3"] = 6, 18
        if i > 1:
            caps[f"u{i}"], caps[f"w{i}"] = 2, 2
            caps[f"r{i}.2"], caps[f"r{i}.3"] = 6, 18
            caps[f"d{i}.4"], caps[f"d{i}.2"] = 16, 5
            if i <= b:
                caps[f"f{i}"], caps[f"o{i}"] = 8, 6
    total = sum(caps[key]*v for key, v in w.items())
    for i in range(1, b+2):
        joint = w.get(f"c{i}", 0) + w.get(f"o{i}", 0)
        total -= 2*min(joint, theta2*DEN//2)
    return total + ((32-T)*k-1249)*DEN


def underpaid(b, T, path, w):
    """Maximal underpayment. State [end on x?][accumulated moves]."""
    w = expanded(b, w)
    cuts = {j for _, j, _ in path}
    jumps = defaultdict(list)
    for a, _, t in path:
        jumps[t].append(a)
    layers = [[[w.get("n", 0)] + [INF]*(T-1), [INF]*T]]
    fees = [[0]*T]
    for i in range(1, b+2):
        fee = [sum((r-p)*w.get(f"x{i}.{r}", 0)
                   for r in (2, 4, 8, 16, 32) if r > p)
               + (p <= 3)*w.get(f"x{i}.3", 0)
               + (p == 2)*w.get(f"x{i}.t", 0) for p in range(T)]
        fees.append([u+v for u, v in zip(fees[-1], fee)])
        new = [[INF]*T for _ in range(2)]
        for a in range(2):
            src = layers[-1][a]
            # For m >= 4 all per-edge prices are zero.
            prev = INF
            for q in range(4, T):
                prev = min(prev, src[q-4])
                for dest in new:
                    dest[q] = min(dest[q], prev)
            for c in range(2):
                for m in range(4):
                    if m == 0 and (not(a and c) or i-1 in cuts):
                        continue
                    if m == 1 and a and c:
                        continue
                    cost = edge_cost(w, i, a, c, m)
                    dest = new[c]
                    for q in range(m, T):
                        dest[q] = min(dest[q], src[q-m]+cost)
        for p in range(T):
            new[1][p] += fee[p]
            for a in jumps[i]:
                value = layers[a][1][p] + fees[i][p]-fees[a][p]
                new[1][p] = min(new[1][p], value)
        layers.append(new)
    return max((T-p)*DEN - cost for dest in layers[-1]
               for p, cost in enumerate(dest))


def cases():
    for b in range(3, 27):
        d = 10 if b == 3 else 6 if b <= 8 else 3
        target = 64*d-(b+2)*{10:49, 6:17, 3:5}[d]
        yield b, 57+d, 16 if b <= 16 else 32, {10:0, 6:5, 3:1}[d], target, 3
    for b in range(27, 30):
        yield b, 58, 32, 1, 182-5*b, 3
        yield b, 59, 32, 0, 94-b, 3
    yield 29, 58, 32, 0, 34, 4


def verify(filename, requested):
    groups = {key: {} for key in requested}
    for line in Path(filename).read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split()
        key = tuple(map(int, fields[:6]))
        b, k, T, theta2, target, last = key
        code = fields[6]
        path = () if code == "-" else tuple(tuple(map(int, t.split(":"))) for t in code.split(","))
        if path in groups[key]:
            raise ValueError(("repeat", key, path))
        w = {}
        for item in fields[7:]:
            col, price = item.split("=")
            if col in w or int(price) <= 0:
                raise ValueError(("weight", key, item))
            w[col] = int(price)
        value = upper(b, k, T, theta2, last, w)
        if value >= (target+1)*DEN or underpaid(b, T, path, w) > 0:
            raise ValueError(("certificate", key, path, value))
        groups[key][path] = value
    for key, rows in groups.items():
        check_tree(key[0], rows)
        print(*key, "rows", len(rows), "max numerator", max(rows.values()))
    print("Verified", sum(map(len, groups.values())), "certificates.")


if __name__ == "__main__":
    verify(Path(__file__).with_name("weights86.txt"), cases())
