"""b=3, r>=14, s>=9 and h>0: integer verification. No dependencies."""
from itertools import product
from pathlib import Path
from check_two_66 import DEN, verify


def cases():
    for pat in product((1, 3, 5, 7, 9), repeat=4):
        u, v, w, z = (x+1 if x < 9 else 500 for x in pat)
        if not ((u >= 7 and v >= 9) or (w >= 9 and z >= 7)):
            continue
        if min(u+v, w+z) < 11:
            continue
        bonus = {1: 7, 3: 3, 5: 1, 7: 0, 9: 0}[min(pat)]
        yield pat+(16,), 107+bonus
        yield pat+(8,), 119


def additional():
    groups = {}
    path = Path(__file__).with_name("three_many_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        blocks, cuts, j, *fields = line.split()
        pat = tuple(map(int, blocks.split(",")))
        plan = tuple(() if x == "0" else tuple(map(int, x)) for x in cuts.split("-"))
        if len(pat) != 5:
            raise ValueError("expected five blocks")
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
    groups = list(additional())
    count = 0
    low = 10**12
    for pat, budget in cases():
        bounds = [max(f+a*55 for f, a in rows) for p, rows in groups
                  if all(i <= j for i, j in zip(p, pat))]
        margin = (370+budget)*DEN - min(bounds, default=10**12)
        if margin <= 0:
            raise ValueError((pat, budget, margin))
        low = min(low, margin)
        count += 1
    print(f"Groups {len(groups)}, rows {sum(len(x) for _, x in groups)}, "
          f"cases {count}, min margin {low}/{DEN}")


if __name__ == "__main__":
    check()
