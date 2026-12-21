"""Final checks for the five-peg layer 84..120, with the r >= 62 input.

From the repository root: python -B research/paths/high/check_97.py
Also run check_firstsolo.py for the separate finite distance table.
"""
from itertools import product
from check_pairs32 import solve, alpha, gamma


def main():
    upper = 69
    assert max(alpha(5, u) + 3 - gamma(5, u+3)
               for u in range(56, upper+1)) == 417
    assert all(alpha(5, u) - alpha(5, u-h)
               <= alpha(5, upper) - alpha(5, upper-h)
               for u in range(56, upper+1) for h in range(1, u))
    last = solve(u=upper, final=62, width=1)
    assert last == 31
    all_cases = list(product(range(56,85), range(21,29), (6,7)))
    left = [(u,v,w) for u,v,w in all_cases if u > upper and v < 24]
    assert len(all_cases) == 464 and len(left) == 90
    assert {1+u+v+w for u,v,w in left} == set(range(98,116))
    print("374 of 464 triples covered by the two size conditions")
    print("Remaining size triples by disk count:")
    for N in range(98,116):
        rows = [x for x in left if sum(x) == N-1]
        print(N, *rows)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    main()
