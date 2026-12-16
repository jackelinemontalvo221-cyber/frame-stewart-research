"""Three covers, n <= 66. Reuse the verified four-cover trajectory model."""
from collections import defaultdict
from itertools import product
from pathlib import Path

from check_four_all import DEN, capacities, observations, shape, verify
from check_short_62 import savings


def budget(p, limit):
    # 100 denotes an unbounded length. The first block uses 1-2, 3-4, 5+.
    upper = [{1: 2, 3: 4, 5: 100}[p[0]]]
    upper += [100 if x == limit else x for x in p[1:]]
    r = 15  # 15 represents all r >= 15.
    for i, threshold in ((11, 17), (12, 25), (13, 33), (14, 41)):
        if sum(upper) < threshold:
            r = min(r, i)
    for i in range(4):
        a, c = sorted((sum(upper[:i]), sum(upper[i+1:])))
        if (a <= 2 and c <= 16) or (a <= 4 and c <= 8):
            r = min(r, 13)
        if a <= 4 and c <= 16:
            r = min(r, 14)
    ends = min(sum(upper[1:]), sum(upper[:3]))
    for i, threshold in ((12, 13), (13, 17), (14, 21)):
        if ends < threshold:
            r = min(r, i)
    if sum(upper[2:]) <= 4:
        r = min(r, 13)
    u = [min(x, 5) for x in upper]
    saved = savings(u, 6)
    for i in range(2):
        t = u[i:i+3]
        if max(t) <= 2:
            saved = max(saved, 28-3*t.count(2))
        if tuple(t) in ((2, 2, 3), (3, 2, 2)):
            saved = max(saved, 17)
    return r, [(a, max(107+saved, 119+16*(14-a)+savings(u, 3),
                       158 if sum(upper[1:]) <= 4 else 0)) for a in range(0, r+1)]


def read():
    records = defaultdict(list)
    path = Path(__file__).with_name("three66_weights.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        tag, j, *terms = line.split()
        w = {}
        for term in terms:
            key, value = term.split("=")
            assert key not in w
            w[key] = int(value)
        verify(tag, int(j), w, blocks=4)
        assert w.get("n", 0) <= 16*DEN
        records[tag, int(j)].append(w)
    return records


def margin(rows, p, limit, n=66):
    obs = observations(p)
    _, grid = budget(p, limit)
    caps = capacities(obs)
    caps["n"] = 0
    if p[0] == 3:
        caps["1:early2"] = 10
    tag = shape(obs)
    gap = 10**12
    for j in range(1, len(obs)):
        choices = rows[tag, j]
        if not choices:
            return 0
        pairs = [(sum(caps[key]*v for key, v in w.items()), w.get("n", 0)) for w in choices]
        for r, base in grid:
            bound = min(a+min(55, n-1-r)*b for a, b in pairs)
            gap = min(gap, (370+base)*DEN-bound)
    return gap


def check():
    rows = read()
    tested = []
    refined = 0
    for p in product((1, 3, 5), *[(1, 2, 3, 4)]*3):
        gap = margin(rows, p, 4)
        if gap > 0:
            tested.append(gap)
            continue
        refined += 1
        for q in product([p[0]], *[(4, 5, 6) if x == 4 else (x,) for x in p[1:]]):
            gap = margin(rows, q, 6)
            assert gap > 0, (p, q, gap)
            tested.append(gap)
    print(f"Rows={sum(map(len, rows.values()))}, refinements={refined}, "
          f"cases={len(tested)}, minimum margin={min(tested)}/{DEN}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
