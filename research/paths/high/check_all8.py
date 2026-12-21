"""Numerical checks for all8.md. No enumeration of Hanoi paths is assumed."""
from functools import cache
from itertools import permutations, product
from math import comb


@cache
def phi(p, n):
    if not n:
        return 0
    if p == 3:
        return 2**n - 1
    return min(2 * phi(p, a) + phi(p - 1, n - a) for a in range(n))


def alpha(p, n):
    assert n > 0
    return (phi(p, n) + 1) // 2


def gamma(p, n):
    if n < p - 1:
        return n
    total = phi(p, n) + 2 * p - 1
    assert total % 4 == 0
    return total // 4


def check_costs():
    for p in range(3, 6):
        level = 0
        for n in range(60):
            while comb(level + p - 2, p - 2) <= n:
                level += 1
            assert phi(p, n + 1) - phi(p, n) == 2**level
    triples = 0
    for u, v, w in product(range(20, 36), range(10, 16), (4, 5)):
        k = v + w + 1
        assert 35 <= u + k <= 56
        assert alpha(5, u + k) == phi(5, u) + alpha(4, k)
        assert alpha(4, k) == phi(4, v) + phi(3, w) + 1
        assert alpha(4, v + 1) - alpha(4, v) >= 8
        assert gamma(5, u + k) == alpha(5, u) + gamma(4, k)
        assert gamma(5, 20 + v) == alpha(5, 20) + gamma(4, v)
        assert gamma(5, u + k) - gamma(5, u + k - 1) <= 8
        if u > 20:
            assert alpha(5, u) - alpha(5, u - 1) == 8
        for h in range(1, u):
            assert alpha(5, u) - alpha(5, u - h) <= 8 * h
            assert gamma(4, k + h) - gamma(4, k) >= 8 * h
        triples += 1
    print(f"(1)-(5) all {triples} triples and reduced sizes checked")


def check_singleton():
    # Every allowed first-singleton index j <= 3 and interval v of departure.
    # d counts moves up to H. w counts moves after leaving Y.
    for j in range(4):
        for v in range(1, j + 1):
            for d in range(1, j + 1):
                for w in range(j - v, j + 1):
                    if d + 1 + w <= j:
                        assert 7 - d + v >= 8
    # The function 7+c is already increasing beyond c=4.
    low = min(max(7 + c, 23 - 3 * c) for c in range(1, 5))
    assert low == 11 and 7 + 4 == low
    print(f"(6)-(9) r7 >= {low}")
    return low


def check_cuts(low):
    # Use raw integer inequalities, allowing unrealizable overlaps and counts.
    # h current outside, n newly outside, z with two moves, prev_z at most two.
    for j in range(7, 3, -1):
        estimates = []
        for h in range(1, 35):
            for n in range(h + 1):
                for z in range(min(n, 2) + 1):
                    sum_d = 3 * h - z + (h - n - 2)
                    upper = 7 * h - sum_d
                    assert upper <= 3 * (h + n) + 2
                    if upper >= low:
                        estimates.append(h + n)
        gain = -((2 - low) // 3)  # ceil((low - 2) / 3)
        assert min(estimates) >= gain
        low += gain
        print(f"(10)-(13) r{j - 1} >= {low}")
    assert low == 32
    for j, cap, offset in ((3, 4, 2), (2, 5, 0), (1, 6, 0)):
        h = min(i for i in range(1, 35) if cap * i + offset >= low)
        if j > 1:
            low += 2 * h - 4
            print(f"(12) h{j} >= {h}, r{j - 1} >= {low}")
        else:
            low += h
            print(f"(14) h1 >= {h}, B1 >= {low}")
    assert low == 68
    return low


def check_three_moves(low):
    # Peg 0 starts occupied. Edges i=0,1,2 introduce previously unused pegs.
    count = 0
    for order in permutations((1, 2, 3)):
        seen = (0,) + order
        for targets in product(*(seen[:i + 1] for i in range(3))):
            # Listed from largest to smallest. External disks are omitted.
            position = list(order)
            for i, y in enumerate(targets):
                assert position[i] != y
                assert not set(position[i + 1:]) & {position[i], y}
                position[i] = y
            count += 1
    bounds = [alpha(5, u) - gamma(5, u + 3) + 3 for u in range(20, 36)]
    assert max(bounds) == 65 < low
    print(f"Section 6: {count} first-use triples, B1 <= {max(bounds)} < {low}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    check_costs()
    check_three_moves(check_cuts(check_singleton()))
