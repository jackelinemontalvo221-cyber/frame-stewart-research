"""Reproduce the finite steps of the five-peg proof draft through N=63."""
from pathlib import Path
import subprocess
import sys

from verify_40 import recurrence


def check():
    base = Path(__file__).resolve().parents[1]
    for script in ("check/verify_56.py", "next32/check_two_62.py",
                   "next32/check_short_62.py", "next32/check_many_flow.py"):
        print("Checking", script, flush=True)
        subprocess.run([sys.executable, "-B", str(base / script)], check=True)

    fs = recurrence(63)
    for n in range(55, 63):
        cost = 32*n-1249
        assert fs[5][35] == 351
        assert (fs[4][n-34]-1)//2 == 32*(n-35)-480
        assert cost == 351+(fs[4][n-34]-1)//2
        assert 2*cost+1 == fs[5][n+1] == 64*(n+1)-2561
        for k in range(n):
            r = n-1-k
            prefix = 16*k-368
            # b=0,1; b=2; b>=3, respectively.
            assert prefix + 8*k+24*r-361 >= cost
            assert prefix + 8*k+16*r-160-201+8*r >= cost
            assert prefix + 16*k-369+32*r-480 == cost
        print(f"N={n+1} evacuation={cost} FS={2*cost+1}")
    print("All finite checks in the N <= 63 extension passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
