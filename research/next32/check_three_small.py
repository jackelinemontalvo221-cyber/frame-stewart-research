"""Three covers and at most 12 new disks. Reuse the integer weights for n <= 66."""
from itertools import product

from check_four_all import DEN, capacities, observations, shape
from check_short_62 import savings
from check_three66 import read


def check():
    rows = read()
    stats = {}
    for p in product((1, 3, 5), (1, 2, 3, 4), (1, 2, 3, 4), (1, 2, 3, 4)):
        # Values above 12 have the same effect on both size tests.
        upper = [{1: 2, 3: 4, 5: 100}[p[0]]]
        upper += [x if x < 4 else 100 for x in p[1:]]
        r = 12
        if sum(upper[1:]) <= 6:
            r = 11
        if sum(upper) <= 12:
            r = 10
        saved = savings([min(5, x) for x in upper], 3)
        budget = 119 + 16*(14-r) + saved
        obs = observations(p)
        caps = capacities(obs)
        assert caps["n"] == 55
        tag = shape(obs)
        worst = 0
        for j in range(1, len(obs)):
            bound = min(sum(caps[key]*v for key, v in w.items()) for w in rows[tag, j])
            worst = max(worst, bound)
        gap = (370 + budget)*DEN - worst
        if gap <= 0:
            raise ValueError((p, r, budget, gap))
        count, low = stats.get(r, (0, gap))
        stats[r] = count+1, min(low, gap)
    print(f"Reused {sum(len(v) for v in rows.values())} integer rows.")
    for r, (count, gap) in sorted(stats.items()):
        print(f"r <= {r}: bins={count}, min margin={gap}/{DEN}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
