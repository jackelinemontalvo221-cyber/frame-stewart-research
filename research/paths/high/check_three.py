"""Arithmetic from three.md. Python 3.10+, run with assertions enabled."""
from functools import cache
from math import comb


@cache
def phi(p, n):
    if not n:
        return 0
    if p == 3:
        return 2**n - 1
    return min(2*phi(p, b) + phi(p-1, n-b) for b in range(n))


def gamma(p, n):
    if n < p-1:
        return n
    m = phi(p, n) + 2*p - 1
    assert m % 4 == 0
    return m // 4


def activation(p, s):
    return (phi(p, s+1)-1)//2


def main():
    rows = []
    base = 0
    cases = 0
    for p in range(5, 20):
        for s in range(1, 301):
            base += 1
            a = activation(p, s)
            xi = gamma(p, s+1)-1
            v = a-activation(p, s-1)
            t = 1
            while comb(t+p-2, p-2) <= s:
                t += 1
            assert v == 2**(t-1)
            assert all(activation(p, s-h) >= a-v*h for h in range(s+1))
            if s <= p-2:
                assert a == s == xi
                continue
            assert 2*xi == a+p-2
            if xi <= 3*v:
                assert (t == 2 and p-1 <= s <= 6) or (p, s, t) == (5, 10, 3)
            # The first possible power of two, then all others in the interval.
            mu = 1 << (a+xi).bit_length()
            while mu <= 2*a:
                cases += 1
                length = mu-a-2
                lower = sum(y//v for y in range(length))
                upper = 2*a-mu
                assert length >= xi-1 > upper
                if xi >= 3*v+1:
                    assert length >= 3*v and lower >= length
                else:
                    rows.append((p, s, a, xi, v, mu, length, lower, upper))
                assert lower > upper
                if mu <= 64:
                    # Keep the original j and r. Use A(s-m) itself instead
                    # of the supporting line in (6). Bound only T_*.
                    for j in range(2*mu-2*a-1, mu):
                        for r in range(2, j+1):
                            minimum = 0
                            for i in range(r, j+1):
                                cap = mu-j+1+(i-r)
                                m = next(h for h in range(s+1)
                                         if activation(p, s-h) <= cap)
                                if i == j and m:
                                    break
                                minimum += max(m-1, 0)
                            else:
                                assert minimum > mu-j-1
                mu *= 2
    assert rows == [(5, 6, 9, 6, 2, 16, 5, 4, 2),
                    (5, 10, 19, 11, 4, 32, 11, 10, 6),
                    (6, 6, 8, 6, 2, 16, 6, 6, 0)]
    print('p s A xi v mu L0 lower upper')
    for row in rows:
        print(*row)
    print(f'{base} sizes checked, {cases} surviving (5), all excluded by (7)')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
