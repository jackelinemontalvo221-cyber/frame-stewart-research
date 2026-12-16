"""The first point of the slope-64 bound. Run without Python optimization."""
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"next32"))
sys.path.insert(0, str(ROOT/"check"))
from verify_40 import recurrence
from check_high_all import expanded, read, upper, DEN, verify_path, check_tree
from check_mid64_flow import bound


def short():
    seen = set()
    for line in Path(__file__).with_name('weights85.txt').read_text(encoding='ascii').splitlines():
        tag, size, *entries = line.split()
        b, d = int(tag), int(size)
        assert 2 <= b <= 17 and b not in seen
        seen.add(b)
        assert d == (10 if b <= 3 else 6 if b <= 9 else 3)
        w = {}
        for entry in entries:
            key, value = entry.split('=')
            assert key not in w and int(value) > 0
            w[key] = int(value)
        # Charge U+2W <= 6 as U <= 2 and W <= 2. No short-block bonus.
        weights = expanded(b, w)
        verify_path(b, (), weights)
        k = 56+d
        price = bound(b, k, 0, weights)
        baseline = 64*d-(b+2)*{10:49, 6:17, 3:5}[d]
        goal = baseline-16*(k-55)
        assert price < goal+1
        print(f'b={b} K={k} floor={price//1} budget={goal} strict gap={goal+1-price}')
    assert seen == set(range(2, 18))


def long():
    rows = read()[18]
    check_tree(18, rows)
    mx = 0
    for splits, w in rows.items():
        verify_path(18, splits, expanded(18, w))
        price = upper(18, w) + Fraction(2*w.get('n', 0), DEN)
        assert price < 13
        mx = max(mx, price)
    print('b >= 18:', len(rows), 'rows, maximum', mx)


def arithmetic():
    fs = recurrence(120)
    assert fs[5][85] == 2943
    assert fs[5][56]+(fs[4][29]-1)//2 == 1471
    assert all(fs[5][n] == 128*n-7937 for n in range(84,121))
    for k in range(84):
        r = 83-k
        assert 32*k-1248+32*k+64*r-2593 == 1471
        for d in (1, 3, 6, 10):
            assert max(0, k-56-d) == max(0, 27-r-d)
            assert (fs[4][r+d+1]-1)//2 >= 64*(r+d)-1344+32*max(0,27-r-d)
    for s in range(7):
        for e in range(7):
            r = s+e
            c = 305 if r <= 8 else 236
            assert (2**s+2**e-2)-c >= 40*r-601
    assert -416 >= -601
    for r in range(14):
        assert 32*r-307 >= 40*r-420
    print("Arithmetic and 85-disk certificates passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    short()
    long()
    arithmetic()
