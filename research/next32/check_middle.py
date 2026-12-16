"""Re-evaluate the checked trajectory certificates with k in place of 34."""
from fractions import Fraction
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "next"))
sys.path.insert(0, str(BASE / "check"))
from check_trajectories import dot, limits, read_certificates
from verify_40 import recurrence


def bounds(b, coeffs):
    s = min(8, b)
    capacity = limits(s)
    if s == 3:
        capacity[-2:] = [8, 4]  # no short-block savings used
    for j in range(1, s+1):
        den, weights = coeffs[s, j]
        yield (Fraction(dot(capacity, weights), den)-97,
               Fraction(weights[2*s+2], den))


def run():
    coeffs = read_certificates()
    f = recurrence(70)[4]
    last = {3: 59, 4: 59, 5: 59, 6: 58, 7: 58, 8: 58, 9: 57}
    for b in range(3, 10):
        rows = tuple(bounds(b, coeffs))
        for n in range(56, last[b]+1):
            margin = []
            for r in range(n):
                k = n-1-r
                deficit = max((a+c*(k-34))//1 for a, c in rows)
                delta = max((f[r+t+1]-1)//2-(b+2)*f[t]-16*r+160 for t in (0, 1, 3, 6))
                paid = (16*k-368)+(8*k-97-deficit)+(16*r-160+delta)
                gap = paid-(32*n-1249)
                assert gap == delta+8*(75-n-r)-deficit
                assert gap >= 0, (b, n, r, deficit, delta)
                margin.append(gap)
            print(f"b={b}, n={n}, minimum margin={min(margin)}, first at r={margin.index(min(margin))}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    run()
