"""Check four dual rows for b=2, and the arithmetic for n<=42."""
from fractions import Fraction
from itertools import product
from check_trajectories import column, dot, trajectories

# Row keys: j and the indicator U_3>0. The last three entries are all 1.
ROWS = {
    (1, 0): (6, [0, 1, 2, 3, 0, 0, 12, 3, 4, 3, 0]),
    (1, 1): (10, [0, 3, 2, 5, 0, 0, 20, 5, 0, 5, 4]),
    (2, 0): (14, [1, 2, 4, 7, 0, 0, 28, 0, 14, 4, 2]),
    (2, 1): (70, [5, 28, 2, 35, 0, 0, 140, 0, 0, 0, 64]),
}


def verify():
    for (j, h), (den, head) in ROWS.items():
        w = head + [den]*3
        assert min(w) >= 0 and den > 0
        checks = 0
        for x, m in trajectories(3):
            if x[j] and m[j] == 0 and any(m[1:]):
                continue
            a, reward = column(2, x, m)
            assert dot(w, a) >= reward*den, (j, h, x, m)
            checks += 1
        # U2 + W2 <= 3; if U3 > 0 then W3 <= 1.
        rhs = [97]*3 + [21]*3 + [30, 2, 2*h, 2, 2-h, 2, 2, 1]
        upper = Fraction(dot(w, rhs) - min(w[7], w[9]), den)
        assert upper < 126
        print(f"j={j} h={h} {checks} inequalities, bound {upper}")

    for n in range(35, 43):
        for k, u, v, last in product(range(n), (1, 2, 3), (1, 2, 3), (0, 1)):
            r = n-1-k
            for i3 in range(3+last):
                # Generic half-weighted bound. I1,I2 <= 5-u,5-v.
                generic = 2*k + 61 + 5-u + 5-v + 2+i3
                delta = max(116-8*r, 28)
                if last or min(u, v) == 1:
                    delta = max(delta, 38)
                if last and u == 1:
                    delta = max(delta, 48)
                if min(u, v) == 2:
                    delta = max(delta, 33)
                if i3 == 2 and not last:
                    delta = max(delta, 33)
                    if min(u, v) == 2:
                        delta = max(delta, 38)
                if u == v == 3 and not last:
                    generic = min(generic, 125 + 2*(k-30) + i3-1)
                assert 97 + delta >= generic, (n, k, u, v, last, i3)
    print("All parameter bins through n=42 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    verify()
