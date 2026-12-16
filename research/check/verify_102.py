"""Reproduce the finite checks for the five-peg extension through 102 disks."""
from pathlib import Path
import subprocess
import sys

from verify_40 import recurrence


def check():
    base = Path(__file__).resolve().parents[1]
    scripts = ("check/verify_84.py", "next64/check_zero.py",
               "next64/check_one.py", "next64/check_two.py",
               "next64/check_height_split.py", "next64/check_height_two_all.cjs",
               "next64/check_height_budget.cjs", "next64/check_height_activation.cjs",
               "next64/check_height_seven.cjs", "next64/check_height_eight.cjs",
               "next64/check_persistent_100.cjs", "next64/check_persistent_many.cjs")
    for script in scripts:
        print("Running", script, flush=True)
        command = ["node"] if script.endswith(".cjs") else [sys.executable, "-B"]
        subprocess.run(command + [str(base / script)], check=True)

    fs = recurrence(121)
    # The construction covers the entire slope. Its matching lower bound
    # here is proved only through N=102.
    for n in range(83, 120):
        a = max(56, n-35)
        r = n-a
        assert 56 <= a <= 84 and 27 <= r <= 35
        assert fs[5][a] == 64*a-2561
        assert (fs[4][r+1]-1)//2 == 64*r-1344
        assert fs[5][a]+(fs[4][r+1]-1)//2 == 64*n-3905
        assert fs[5][n+1] == 128*(n+1)-7937
    print("Construction for N=84..120 checked.")
    print("Lower-bound checks for N=84..102 completed.")
    print([(n,fs[5][n]) for n in range(84,103)])


if __name__ == "__main__":
    check()
