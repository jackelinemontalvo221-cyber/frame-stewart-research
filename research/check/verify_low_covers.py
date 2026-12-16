"""Arithmetic of zero-all.md and one-40.md, without any optimization library.

This script checks the finite case splits of those arguments. It assumes the
proved projection and move-count lemmas. It does not enumerate Hanoi paths.
"""
from itertools import product
from verify_40 import recurrence


def zero():
    phi = [0, 1, 3, 5, 7, 11, 15, 19, 23, 27]
    delta = [v-4*m+9 for m, v in enumerate(phi)]
    assert delta == [9, 6, 4, 2]+[0]*6
    # Check the elimination in section 6 on all nonnegative integer tuples
    # under the upper bound on G in the respective contradiction.
    for s, ceiling, loss in [(3, 5, 30), (4, 13, 14)]:
        bins = 0
        for p, q, i in product(range(13), repeat=3):
            if 2*(p+q+i)-12 > ceiling or 2*(p+q)-4 > ceiling:
                continue
            for lam, h, t in product(range(i+1), (0, 1), (0, 1)):
                if h+lam > i or t > i:
                    continue
                dh = max(0, i-4-h)
                dt = max(0, i-4-t)
                jmin = max(dh, 4-2*q+3*lam) if s == 4 else dh
                gmin = 2*q-2+t+dt + jmin + max(p-h, 2*p-2+h)
                if gmin > ceiling:
                    continue
                if s == 4:
                    assert lam <= 3
                ell = min(i-lam, 9-p-q) if s == 4 else 0
                m = p+q+ell
                assert 0 <= m <= 9 and 0 <= ell <= i-lam
                assert 4*i-2*ell+delta[m]-dh-dt-2*h-jmin <= loss
                bins += 1
        print(f"zero covers: s={s}, checked {bins} admissible parameter tuples")

    for s, e in [(3, 4), (4, 3), (4, 4)]:
        for d, xi in [(e-1, 0), (e-2, 0), (1, 2**(e-2))]:
            for k in range(26, 35):
                n = k+d
                g = min(6, 2*n-66) if s == 3 else min(14, 2*n-58)
                paid = 4*n-42+g-(2**d-1)+xi+2**s+2**e-2
                required = 16*(s+e)+15-8*(34-k)
                assert paid >= required
    for s in range(2, 5):
        e = 6-s
        base = 4*34-48+(3 if s == 2 else 4)+4+2**s+2**e-2
        if s == 3:
            base += min(3, 20-14)
        assert base >= 111
    assert 2*34-6+3 >= 63
    assert 4*34-48+10 >= 95
    assert 4*34-53 >= 79


def one():
    fs4 = recurrence(16)[4]
    for h, j in product(range(1, 5), range(1, 7)):
        tail = (2**h-1)*2**(j-1)
        if j > (4, 3, 1, 0)[h-1]:
            assert tail + min(2, j) >= 16
        if h+j == 5 and h <= 2:
            assert 15-tail == 2**(j-1)-1
    for h, j, s in product(range(1, 5), range(5), range(5)):
        if j > (4, 3, 1, 0)[h-1]:
            continue
        r = s+h+j
        lower = 2**s-1 + fs4[j] + (2**h-1)*2**j
        if r == 8 and (h, j) != (1, 3):
            assert lower >= 30
        if r in (7, 8) and s+j <= 5 and s <= 3:
            assert r == 7 and lower >= 22
    for k in range(80):
        assert min(4*k-76, 196-4*k) <= min(60, k+26)
        assert max(-5, 4*k-42) >= k-14
    print("one cover: tail and short-block tables passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    zero()
    one()
    print("Arithmetic checks passed.")
