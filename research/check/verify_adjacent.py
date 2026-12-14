"""Check constructive costs only. No search over arbitrary Hanoi paths."""

from math import comb


def frame_stewart(max_pegs, max_disks):
    """Direct dynamic programming, independent of the binomial formula."""
    costs = {3: [2**n - 1 for n in range(max_disks + 1)]}
    for p in range(4, max_pegs + 1):
        row = [0, 1]
        for n in range(2, max_disks + 1):
            row.append(min(2 * row[k] + costs[p - 1][n - k] for k in range(1, n)))
        costs[p] = row
    return costs


def check():
    max_pegs = 12
    costs = frame_stewart(max_pegs, comb(max_pegs + 1, 3) + 6)
    # A22, A24, A25. The sixth adjacent case starts at five pegs.
    base_splits = {(4, 4): 9, (4, 5): 10, (5, 6): 11}
    count = 0
    print("p  N   split  left  middle  total")
    for p in range(4, max_pegs + 1):
        boundary = comb(p + 1, 3)
        for offset in (4, 5, 6):
            if p == 4 and offset == 6:
                continue
            n = boundary + offset
            split = base_splits.get((p, offset), comb(p, 2))
            left = costs[p][split]
            middle = costs[p - 1][n - split]
            total = 2 * left + middle
            formula = 8 * boundary - 2 * p**2 + 16 * offset + 1
            if not total == formula == costs[p][n]:
                raise ValueError((p, n, split, total, formula, costs[p][n]))
            print(f"{p:2} {n:3} {split:5} {left:5} {middle:7} {total:6}")
            count += 1
    print(f"{count} constructions match the recurrence. Lower bounds are not tested.")


if __name__ == "__main__":
    check()
