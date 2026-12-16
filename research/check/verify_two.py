"""Check the local inequalities and the parameter split in two-41.md.

Integer arithmetic checks assuming the stated projection and transfer lemmas.
"""
from itertools import product


def verify():
    # Work in half units. In a minimum-size counterexample the total per disk is <=15.
    for x, y in product((0, 1), repeat=2):
        for p, d, f in product(range(1, 16), range(16), range(16)):
            if p+d+f > 15 or (not (x and y) and d == 0) or (not y and f == 0):
                continue
            lhs = 2*(6-p-d-f) - x*(4-p) - y*(8-p-d)
            rhs = ((2-y)*(1-x)*(p == 1) + (2-x-y)*(d == 1)
                   + 2*(1-y)*(f == 1))
            assert lhs <= rhs
            if lhs == rhs:
                if y:
                    assert f == 0
                elif f == 1:
                    assert p+d+f <= 5
    # Length class 3 contains every longer block.
    for n in range(35, 42):
        worst = 1000
        for k, u, v, last in product(range(n), (1, 2, 3), (1, 2, 3), (0, 1)):
            r = n-k-1
            for j in range(5+last):
                omega = 2*k + 61 + (5-u) + (5-v) + j - (not last and j >= 3)
                delta = max(116-8*r, 28 + (not last and j == 4))
                if min(u, v) == 1 or last:
                    delta = max(delta, 38)
                if min(u, v) == 2:
                    delta = max(delta, 33)
                assert 97+delta >= omega, (n, k, r, u, v, last, j)
                worst = min(worst, 97+delta-omega)
        print(f"b=2, n={n}, minimum margin {worst}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    verify()
