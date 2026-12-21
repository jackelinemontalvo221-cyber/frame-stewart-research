"""Certified bounds for binary-log geodesic rates. Python 3.10+, no -O."""
from collections import Counter
from pathlib import Path
import sys

paths = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(paths))
from four_count import (B, C, D, LEFT, SWAP_AUX, attach, compressed, full_count,
                        relabel, splits)


class Dyad:
    """Nonnegative m * 2**e with m rounded to 96 significant binary digits."""
    __slots__ = ("m", "e")
    bits = 96
    up = False

    def __init__(self, m, e=0):
        assert m >= 0 and e >= 0
        shift = m.bit_length() - self.bits
        if shift > 0:
            m = (m + ((1 << shift)-1 if self.up else 0)) >> shift
            e += shift
            if m == 1 << self.bits:
                m >>= 1
                e += 1
        self.m, self.e = (m, e) if m else (0, 0)

    @classmethod
    def convert(cls, v):
        return v if isinstance(v, cls) else cls(v)

    def __add__(self, other):
        a, b = self, self.convert(other)
        if not a.m:
            return b
        if not b.m:
            return a
        if a.e < b.e:
            a, b = b, a
        diff = a.e-b.e
        if diff >= self.bits:
            # 0 < b < 2**a.e
            return Dyad(a.m + int(self.up), a.e)
        return Dyad((a.m << diff) + b.m, b.e)

    __radd__ = __add__

    def __mul__(self, other):
        b = self.convert(other)
        return Dyad(self.m * b.m, self.e + b.e)

    __rmul__ = __mul__

    def floor_log2(self):
        assert self.m
        return self.e + self.m.bit_length() - 1


def layer(t, up):
    Dyad.up = up
    table = {}
    for n in range(1, (t+1)*(t+2)//2+1):
        if n <= 5:
            table[n] = [Counter({key: Dyad(c) for key, c in v.items()})
                        for v in compressed(n)]
        else:
            data = []
            for u in splits(n):
                k = n-1-u
                pattern = (C, D, B) if k % 2 else (D, C, B)
                total = Counter()
                for v in table[u]:
                    h = v[()] + v[pattern]
                    r = v[()] + v[B,] + v[(B,) + pattern]
                    total.update(attach(relabel(v, LEFT), C, h, r))
                data.extend((total, relabel(total, SWAP_AUX)))
            table[n] = data
        if n <= 100:
            val = sum(v[()]*v[()] for v in table[n])
            if up:
                assert (val.m << val.e) >= full_count(n)
            else:
                assert (val.m << val.e) <= full_count(n)
    return [sum(v[()]*v[()] for v in table[n]).floor_log2() + int(up)
            for n in range(t*(t+1)//2, (t+1)*(t+2)//2+1)]


def show_bound(name, low, high, den, places=13):
    scale = 10**places

    def dec(z):
        return f"{z//scale}.{z%scale:0{places}d}"

    print(f"{name} in [{dec(low*scale//den)}, {dec(-(-high*scale//den))}]")


def main(t):
    assert 3 <= t <= 128
    low, high = layer(t, False), layer(t, True)
    tail = 12*(t*t+4*t+6)
    den = 1 << t
    print(f"t={t}, tail upper bound={tail}/{den}")
    assert all(l <= h for l, h in zip(low, high))
    for side in "LR":
        intervals = []
        for i in range(min(t+2, 7)):
            a, b = (0, i+1) if side == "L" else (t+1-i, t+2)
            intervals.append((max(low[a:b]), max(high[a:b])+tail))
            show_bound(f"{side}[{i}]", *intervals[-1], den)
        if t >= 60:
            for j in range(6):
                assert 2*intervals[j+1][0] > max(high)+tail+intervals[j][1]
            for j in range(5):
                assert 2*intervals[j+1][0] > intervals[j][1]+intervals[j+2][1]
    show_bound("m", max(low), max(high)+tail, den)
    if t >= 18:
        assert 2*(high[0]+tail) < max(low)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions should be enabled")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 60)
