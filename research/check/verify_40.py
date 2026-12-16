"""Arithmetic checks for the five-peg notes through N = 40.

This checks the arithmetic consequences of the stated lemmas. It cannot
test all legal paths and does not establish the combinatorial lemmas.
Python 3, standard library only. Run without Python's -O option.
"""

from fractions import Fraction
from itertools import product


def recurrence(bound):
    fs = {3: [(1 << n)-1 for n in range(bound + 1)]}
    for pegs in (4, 5):
        row = [0, 1]
        for n in range(2, bound + 1):
            row.append(min(2 * row[k] + fs[pegs-1][n-k] for k in range(1, n)))
        fs[pegs] = row
    return fs


def arithmetic():
    fs = recurrence(56)
    for i in range(35, 57):
        assert fs[5][i] == 32*i-769
    for n in range(35, 40):
        assert fs[5][n+1] == 2*fs[5][20] + fs[4][n-19]
        print(f"N={n+1}, evacuation={(fs[5][n+1]-1)//2}, FS={fs[5][n+1]}")
    alpha = {3: Fraction(1, 4), 4: Fraction(1, 3)}
    for i in range(5, 23):
        alpha[i] = alpha[i-2]*Fraction(7, 4)
    for i, length in product((3, 4), range(1, 6)):
        assert alpha[i+length]*(6-length) <= 7*alpha[i]
    assert max(alpha[i]*(7-i) for i in range(3, 7)) <= 1
    assert max(alpha[i]*(8-i) for i in range(3, 8)) <= Fraction(3, 2)

    def gap(r, b, extra):
        return (fs[4][r+extra+1]-1)//2 - (b+2)*fs[4][extra] - 16*r+160

    for n in range(35, 40):
        residues = []
        for r in range(n):
            k = n-1-r
            # One cover, using the improvement for a short last block.
            assert 8*k-96+4*k-30+16*r-160+max(gap(r, 1, d) for d in (3, 6)) >= 16*n-369
            # Two covers, keeping just the two uniform estimates in section 3.
            if k+2 < 4*(k-19) and k-28+116-8*r < 4*(k-19):
                assert (n, k, r) == (39, 27, 11)
                assert gap(r, 2, 3) == gap(r, 2, 6) == 28
            for b in range(3, 15):
                need = (k-19)//alpha[b]
                bound = max(16*s-(b+2)*fs[4][s]+8*max(0, 14-r-s) for s in range(4))
                if bound < need:
                    residues.append((b, r))
                if b == 14:
                    assert max(0, 8*(14-r)) >= need
        print("remaining weighted cases n =", n, sorted(residues))
        if n <= 37:
            assert residues == []
        if n == 38:
            assert sorted(residues) == [(3, 11), (3, 12)]
        if n == 39:
            assert sorted(residues) == [(3, 10), (3, 11), (3, 12),
                                        (3, 13), (4, 12), (6, 13)]
    # Zero covers. This applies to the 15-move cap and the separate cases in zero-plus.
    rho = lambda d: 2*d-(2**d-1)
    eta = lambda d: 4*d-(2**d-1)
    for s, e in product(range(2, 5), repeat=2):
        if s+e < 6:
            continue
        add = 2*rho(s-2)+(eta(e-2) if s+e >= 7 else 0)
        if s == e == 4:
            add += 3
        assert add >= 12*(s+e)-(2**s+2**e-2)-57
    # Final six-cover inequalities have no feasible nonnegative integer tuple.
    for x, y, z, i, j, k in product(range(4), repeat=6):
        if x+y+z+i+j+k <= 3:
            assert 3*x+i < 2+y+z+j+k or 2*y+i+2*j < 2+z+k or z+i+2*j+3*k < 4
    print("All arithmetic checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run the program without -O.")
    arithmetic()
