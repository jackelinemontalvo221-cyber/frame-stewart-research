"""Slope 64, two complete covers. Standard library, run without -O."""
from itertools import product
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"next32"))
from check_two_66 import DEN, verify


def f(n):
    return 2**n-1


def phi(n):
    return sum(1 << ((isqrt(8*i+1)-1)//2) for i in range(n))


def vac(n):
    return phi(n+1)//2


def all_rows():
    for name in ("two_weights.txt", "two_more_weights.txt"):
        yield from Path(__file__).with_name(name).read_text(encoding="ascii").splitlines()


def weights():
    rows = {}
    for line in all_rows():
        code, *terms = line.split()
        if code == "9999":
            pat, obs = (13,)*4, ((5, 7, 9),)*4
        else:
            pat = tuple(map(int, code))
            assert len(pat) == 4 and set(pat) <= {1, 5, 7}
            obs = tuple(tuple(range(3 if i in (0, 3) else 1, x, 2))
                        if x != 1 else (() if i in (0, 3) else (1,))
                        for i, x in enumerate(pat))
        w = {}
        for term in terms:
            key, value = term.split("=")
            assert key not in w and int(value) > 0
            w[key] = int(value)
        assert pat not in rows
        rows[pat] = verify(pat, obs, 0, w)
    return rows


def new_bounds(r):
    base = max(vac(r), vac(r+6)-4*phi(6))
    if r <= 10:
        yield (1, 1, 1, 1), base
        return
    def boosts(moved):
        if moved <= 10:
            return [()]
        if moved == 11:
            return [(1,), (2,)]
        return [(0, 1), (0, 2), (1, 2)]

    # h = 0. At least 12 launches through T force two long blocks.
    if r <= 13:
        for pair in boosts(r):
            lower = [7 if i in pair else 1 for i in range(4)]
            yield tuple(lower), base
    # h > 0. A_3 <= 13, T_3 <= 11.
    for h in range(1, 7):
        if r-h > 13:
            continue
        for j in range(8-h):
            if j and min(j, 2) + f(h)*2**(j-1) > 63:
                continue
            s = r-h-j
            if not 0 <= s <= 11:
                continue
            tail = f(h)*2**j
            for t in (range(s-6, 6) if s >= 8 else (None,)):
                if t is None:
                    edge, mid, scost = 1, 1, phi(s)
                else:
                    edge = f(t)
                    mid = max(1, f(s-t)-2*f(7-t))
                    scost = max(phi(s), 2*f(t)+f(s-t))
                prefix = max(scost+j, vac(r-h-1)+1)
                cost = max(base, scost+phi(j)+tail, prefix+tail)
                for i, pair in product(range(3), boosts(r-h)):
                    lower = [edge, mid, edge, tail]
                    lower[i] = max(lower[i], (prefix+2)//3)
                    for z in pair:
                        lower[z] = max(lower[z], 7)
                    if s >= 8 and r-h >= 12:
                        lower[1] = max(lower[1], 7)
                    yield tuple(lower), cost


def test(rows, r, k):
    gaps = []
    for shape, cost in new_bounds(r):
        upper = min(c+(16*DEN+a)*k for pat, (c, a) in rows.items()
                    if all(x <= y for x, y in zip(pat, shape)))
        gap = DEN*(1250+cost-64*r+1344) - upper
        gaps.append(gap)
    assert gaps
    return len(gaps), min(gaps)


def check():
    rows = weights()
    print(f"Integer rows: {len(rows)}")
    for r in range(18):
        limit = 83 if r <= 11 else (81, 78, 77, 76, 75, 73)[r-12]
        count, gap = test(rows, r, limit)
        assert gap > 0, (r, limit, gap)
        print(f"r={r} K<={limit} cases={count} minimum strict gap={gap}/{DEN}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
