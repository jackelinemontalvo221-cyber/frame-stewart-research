"""Reproduce the new finite checks in the five-peg slope-16 argument.

Run with Python 3.9 or newer. No third party packages required.
The combinatorial inputs, including the previous slope-8 proof, require
mathematical review in addition to the finite checks here.
"""
from pathlib import Path
import subprocess
import sys

from verify_40 import recurrence


def run_checks():
    root = Path(__file__).resolve().parents[1]
    for script in ("check/verify_low_covers.py",
                   "next/check_virtual_six.py",
                   "next/check_two_trajectories.py",
                   "check/verify_two_independent.py",
                   "next/check_trajectories.py",
                   "check/verify_trajectories_dp.py"):
        print("Running", script, flush=True)
        subprocess.run([sys.executable, "-B", str(root/script)], check=True)

    fs = recurrence(56)
    for n in range(34, 56):
        parked = max(20, n-20)
        rest = n-parked
        assert 20 <= parked <= 35 and 14 <= rest <= 20
        assert fs[5][parked] == 16*parked-209
        assert (fs[4][rest+1]-1)//2 == 16*rest-160
        cost = fs[5][parked] + (fs[4][rest+1]-1)//2
        assert cost == 16*n-369
        assert fs[5][n+1] == 2*cost+1 == 32*(n+1)-769
        for k in range(n):
            r = n-1-k
            prefix = max(8*k-96, 16*k-368)
            suffix = 8*min(k, 34)-97 + 16*r-160
            assert prefix+suffix == cost
        print(f"N={n+1}  parked={parked}  four-peg={rest}  evacuation={cost}  FS={2*cost+1}")
    print("All new slope-16 numerical checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    run_checks()
