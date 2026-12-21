"""Integer relaxation for five pegs through N=63. See disk61.md.

State keys consist of the sorted lower bounds on actions of active disks.
Each stored number is an upper bound on B_i - h_i, maximized at equal keys.
Run without -O, e.g. python -B research/paths/high/check_61.py.
"""
from check_all8 import alpha, gamma


def outside_cost(m):
    """At most two single moves from Y to two free pegs or the reverse."""
    return max(m, 2*m - 2)


def solve(u=42):
    # Entire range 35..u, including deletions.
    first = max(alpha(5, m) - gamma(5, m + 3) + 3 for m in range(35, u + 1))
    cap = [alpha(5, u) - alpha(5, u-h) - h for h in range(u)]
    for h in range(u):
        assert all(alpha(5, m) - alpha(5, m-h) - h <= cap[h]
                   for m in range(max(35, h+1), u+1))
    print(f"Initial B1 <= {first}")
    current = {}
    for h in range(1, u):
        lower = (1,)*min(h, 5) + (2,)*max(h-5, 0)
        r = min(first-h, cap[h] - sum(lower))
        if r >= 19 + 2*14:
            current[lower] = r
    print("1", len(current))
    for i in range(2, 16):
        future = 19 + 2*(15-i)
        following = {}
        for lower, r in current.items():
            old = len(lower)
            for both in range(old + 1):
                old_cost = outside_cost(old-both) + max(both, 2*both-4)
                keep = tuple(v+1 for v in lower[:both])
                for born in range(u-both):
                    h = both + born
                    if h == 0:
                        continue
                    charge = old_cost + outside_cost(born) + h - old
                    if r - charge < future:
                        # For fixed both, charge increases with born.
                        break
                    for fast in (False, True):
                        previous = r
                        if fast:
                            if not born:
                                continue
                            if i >= 4:
                                corrected = sum(lower[:-1]) + max(lower[-1], i-1)
                                previous = min(previous, cap[old] - corrected)
                            new = (2,)*min(born, 2) + (3,)*max(born-2, 0)
                        else:
                            new = (4,)*born
                        profile = tuple(sorted(keep + new))
                        bound = min(previous - charge, cap[h] - sum(profile))
                        # No singleton in E gives r15 >= 23. A singleton
                        # gives B15 >= 26 by the two cases in disk61.md.
                        if i == 15 and bound < 23 and bound + h < 26:
                            continue
                        if bound >= future:
                            following[profile] = max(following.get(profile, -1), bound)
        current = following
        print(i, len(current))
        if not current:
            return i
    return None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    assert solve() == 15
