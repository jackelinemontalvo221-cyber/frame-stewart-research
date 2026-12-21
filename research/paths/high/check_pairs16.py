"""Fifteen cuts using the order of peg pairs. See pairs16.md.

Integer relaxation, not a search of Hanoi paths. Use Python 3.10+ without -O.
Only equal keys are merged. All arithmetic is integral.
"""
from check_all8 import alpha, gamma


def cut_floors():
    floors = {15: 26}
    for i in range(15, 1, -1):
        r = floors[i]
        h = -((2-r)//12) if i >= 3 else -((-r)//13)
        floors[i-1] = r + max(h, 2*h-3)
    return floors


def solve():
    u = 56
    floors = cut_floors()
    top = max(alpha(5, m) + 3 - gamma(5, m+3) for m in range(35, u+1))
    cap = [alpha(5, u) - alpha(5, u-h) - h for h in range(u)]
    assert top == 209 and floors[2] == 102
    assert all(alpha(5, m) - alpha(5, m-h) - h <= cap[h]
               for h in range(1, u) for m in range(max(35, h+1), u+1))
    F = [max(m, 2*m-2) for m in range(u)]
    print("B1 <=", top)
    print("r floors:", *(floors[i] for i in range(1, 16)))
    current = {}
    for h in range(1, u):
        v = (1,)*min(3, h) + (2,)*max(h-3, 0)
        r = min(top-h, cap[h]-sum(v))
        if r >= floors[1]:
            current[v, 0] = r
    print(1, len(current))
    for i in range(2, 16):
        floor = floors[i]
        following = {}
        for (v, promised), prev in current.items():
            a = len(v)
            assert bool(promised) == bool(i % 2)
            retain = tuple(x+1 for x in v)
            for limit in ((promised,) if promised else (2, 3)):
                tag = 0 if promised else 5-limit
                for c in range(a+1):
                    kept = retain[:c]
                    old_cost = F[a-c] + max(c, 2*c-limit) - a
                    for born in range(0 if c else 1, u-c):
                        h = c+born
                        charge = old_cost + F[born] + h
                        if prev-charge < floor:
                            break
                        for quick in ((False, True) if born else (False,)):
                            r = prev - charge
                            if quick:
                                new = (2,)*min(born, 2) + (3,)*max(0, born-2)
                                # At least h2+1 >= 9 disks outside immediately
                                # after this short trajectory exits Y.
                                if i >= 4:
                                    r -= 2*max(0, 9-a-born)
                            else:
                                new = (4,)*born
                            if r < floor:
                                continue
                            w = tuple(sorted(kept + new))
                            r = min(r, cap[h] - sum(w))
                            key = (w, tag)
                            if r >= floor and r > following.get(key, -1):
                                following[key] = r
        current = following
        print(i, len(current))
        if not current:
            return i
    return None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    assert solve() == 15
