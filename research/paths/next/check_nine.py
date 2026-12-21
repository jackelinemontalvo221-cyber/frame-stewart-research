"""Recheck the integer certificate in nine.md via the Frame-Stewart recurrence."""
from functools import cache


@cache
def phi(p, n):
    if n == 0:
        return 0
    if p == 3:
        return 2**n-1
    return min(2*phi(p, k)+phi(p-1, n-k) for k in range(n))


def direct(p, n):
    assert p >= 7 and n >= 0
    if n == 0:
        return 0
    if n < p:
        return 2*n-1
    return direct(p, n-p+2)+2*p-5+phi(p, n-p+2)


def K(a, b, c, d):
    return (direct(9, a) + (phi(9, a)+direct(8, b) if b else 0)
            + phi(9, a+b)+direct(8, c)+phi(8, c)+direct(7, d))


def J(n):
    return max(2*n-6, 4*n-192)


def main():
    assert (phi(9, 120)+17) == 4*204
    for n in range(9, 24):
        assert all(K(a, 0, c, d) == 4*n-17
                   for a in range(1, 9) for c in range(1, 8)
                   for d in range(6, 9) if a+c+d == n)
        assert any(1 <= n-c-d <= 8 for c in range(1, 8) for d in range(6, 9))
    for mu in (4, 8, 16):
        # The two end inequalities force exactly these equality parameters.
        candidates = []
        for g in range(1, 2*mu+5):
            upper = 2*g-1 if g < 9 else 4*g-17
            for h in range(4, g+1):
                for rho in range(4*mu-2, 5*mu+4-g):
                    if rho <= (mu-1)*h and rho+h <= upper:
                        candidates.append((g, h, rho))
        assert candidates == [(mu+5, 5, 4*mu-2)]
    assert all(phi(9, s)+1 == 4*s-16 for s in range(8, 35))
    assert 3*16+22 < 4*16+13
    rows = [(8, 0, 7, 12), (8, 0, 11, 16), (4, 13, 13, 16),
            (8, 13, 14, 21), (8, 19, 19, 21), (15, 19, 19, 25),
            (15, 21, 26, 26), (20, 25, 28, 26), (22, 25, 30, 31)]
    lower = 3*32+3
    for i, (a, b, c, d) in enumerate(rows):
        n = a+b+c+d
        top = K(a, b, c, d)
        if i:
            for r in range(sum(rows[i-1])+2, n+1):
                assert d+r-n >= 1
                assert K(a, b, c, d+r-n)-J(r) <= top-J(n) < lower
            lower += J(n+1)
        else:
            assert top < lower
        print(i, n, top, top-J(n), n+1, lower)
    assert n+1 == 109 and 192-2*(n+1) < 0 and 63-23*4 < 0
    assert 63*(n+1)-23*(4*(n+1)-192) == 1255 < lower == 1267


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    main()
