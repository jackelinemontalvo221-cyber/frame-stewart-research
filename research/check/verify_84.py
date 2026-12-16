"""Reproduce the finite checks for the five-peg extension through N = 84."""
from pathlib import Path
import subprocess
import sys

from verify_40 import recurrence


def check():
    base = Path(__file__).resolve().parents[1]
    # Rerun the base checks and the final cases directly. Intermediate
    # extensions through 63, 65 and 67 disks have separate scripts.
    for script in ("covers/phase_bound.py", "check/verify_56.py",
                   "next32/check_zero_all.py", "next32/check_one_all.py",
                   "next32/check_two_all.py", "next32/check_two_long.py",
                   "next32/check_three_small.py", "next32/check_three13.py",
                   "next32/check_three_still.py", "next32/check_three_many.py",
                   "next32/check_three_86.py", "next32/check_four_all.py",
                   "next32/check_five_seven.py", "next32/check_high_all.py"):
        print("Running", script, flush=True)
        subprocess.run([sys.executable, "-B", str(base / script)], check=True)

    fs = recurrence(85)
    # Cut just before the first disk that starts in the tail.
    def evacuation4(n):
        return (fs[4][n+1]-1)//2

    for h in (1, 2, 3):
        suffix = (2**h-1)*2**(6-h)
        assert suffix >= 32
        for saving in (0, 5):
            prefix = max(evacuation4(14-h), evacuation4(20-h)-85+saving)
            assert prefix + suffix + 32 >= 123 + saving
    assert fs[5][85] == 2943 and 2*(32*84-1249)+1 == 2879
    for n in range(55, 84):
        parked = max(35, n-27)
        rest = n-parked
        cost = 32*n-1249
        assert 35 <= parked <= 56 and 20 <= rest <= 27
        assert fs[5][parked] == 32*parked-769
        assert (fs[4][rest+1]-1)//2 == 32*rest-480
        assert cost == fs[5][parked]+(fs[4][rest+1]-1)//2
        assert 2*cost+1 == fs[5][n+1] == 64*(n+1)-2561
        for k in range(n):
            r = n-1-k
            prefix = max(16*k-368, 32*k-1248)
            assert prefix + 16*min(k, 55)-369+32*r-480 == cost
            assert 16*min(k, 55)-369+32*r-480 == 31+32*r-16*max(55-k, 0)
        print(f"N={n+1} park={parked} four-peg={rest} evacuation={cost} FS={2*cost+1}")
    print("N <= 84 extension: finite checks passed. Path arguments need separate review.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
