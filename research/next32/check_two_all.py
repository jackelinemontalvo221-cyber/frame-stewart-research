"""Integer check of the unrestricted two-cover result, r <= 13.

Also run check_two_long.py for r >= 14. No third-party packages needed.
"""
from itertools import product
from pathlib import Path
from check_two_66 import DEN, INF, V4, PHI, possible, y_cost, tower, savings, read, verify


def cases():
    yield 9, (1, 1, 1, 1), 220
    for r in range(10, 14):
        for U, V, W in product((1, 3, 5, 7), repeat=3):
            u, v, w = (x+1 if x < 7 else INF for x in (U, V, W))
            base = 348-16*r + savings(u, v, w)
            if r <= 12 and possible(r, u, v, w) and u+v+w >= V4[r-1]+1:
                if r < 12 or v >= 5:
                    tail = 7 if r == 12 and w <= 4 else 1
                    yield r, (U, V, W, tail), base
            for h in range(1, 6):
                if not possible(r-h, u, v, w):
                    continue
                if h == 1 and (r == 13 or (r == 12 and u+v <= 8)):
                    continue
                for j in range((0, 5, 4, 3, 1, 0)[h]+1):
                    e, s = h+j, r-h-j
                    ls = y_cost(s, u, v, w)
                    if ls == INF or u+v+w < ls+j:
                        continue
                    tail = tower(h)*2**j
                    le = PHI[j]+tail
                    pattern = (U, V, W, 7 if tail >= 7 else 4 if tail >= 4 else 1)
                    if r == 13:
                        if s == 7:
                            if min(u, v, w) <= 4:
                                ls = max(ls, 37)
                            if v <= 4:
                                pattern = (15, V, 15, 48)
                        elif s == 8:
                            pattern = (7, 9, 7, 24)
                        elif s == 9:
                            pattern = (15, 25, 15, 8)
                        else:
                            raise ValueError(("unexpected s", s))
                    yield r, pattern, max(base, ls+le+480-32*r)


def additional():
    groups = {}
    path = Path(__file__).with_name("two_all_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        blocks, cuts, j, *fields = line.split()
        pat = tuple(map(int, blocks.split(",")))
        plan = tuple(() if x == "0" else tuple(map(int, x)) for x in cuts.split("-"))
        w = {}
        for field in fields:
            name, val = field.split("=")
            if name in w:
                raise ValueError("duplicate weight")
            w[name] = int(val)
        rows = groups.setdefault((pat, plan), {})
        if int(j) in rows:
            raise ValueError("duplicate split")
        rows[int(j)] = verify(pat, plan, int(j), w)
    for (pat, plan), rows in groups.items():
        if set(rows) not in ({0}, set(range(1, 1+sum(map(len, plan))))):
            raise ValueError("incomplete split")
        yield pat, list(rows.values())


def check():
    old = list(read())
    new = list(additional())
    stats = {}
    for r, pattern, budget in cases():
        bounds = [max(f+a*55 for f, a in rows) for pat, rows in old+new
                  if all(i <= j for i, j in zip(pat, pattern))]
        margin = (370+budget)*DEN - min(bounds)
        if margin <= 0:
            raise ValueError(("case", r, pattern, budget, margin))
        count, low = stats.get(r, (0, margin))
        stats[r] = count+1, min(low, margin)
    print(f"Additional groups {len(new)}, rows {sum(len(rows) for _, rows in new)}")
    for r, (count, low) in sorted(stats.items()):
        print(f"r={r}, cases={count}, min margin={low}/{DEN}")


if __name__ == "__main__":
    check()
