"""Prefix-sum relaxation for thirty-one cuts. See pairs32.md.

Only integer arithmetic. No search over the Hanoi graph. Run with Python
3.10 or later without -O. Values of r are grouped in width-four intervals.
"""
from check_all8 import alpha, gamma


def single(m, limit):
    return max(m, 2*m - limit)


def quick(m):
    return max(2*m, 3*m - 2)


def solve(u=66, final=57, width=4):
    U = max(alpha(5, m) + 3 - gamma(5, m+3) for m in range(56, u+1))
    C = [alpha(5, u) - alpha(5, u-h) - h for h in range(u)]
    F = [single(m, 2) for m in range(u)]
    fast = [quick(m) for m in range(u)]
    slow = [4*m for m in range(u)]
    floor = {31: final}
    hmin = {}
    for i in range(31, 0, -1):
        hmin[i] = h = next(h for h in range(1, u)
                           if C[h] - (fast[h] if i >= 3 else
                                      2*h if i == 2 else single(h, 3)) >= floor[i])
        floor[i-1] = floor[i] + max(h, 2*h-3)
    print("B1 <=", U)
    print("r floors:", *(floor[i] for i in range(1, 32)))
    print("h floors:", *(hmin[i] for i in range(1, 32)))
    current = {}
    for h in range(hmin[1], u):
        low = [single(b, 3) for b in range(h+1)]
        r = min(U - h, C[h] - low[h])
        if r >= floor[1]:
            current[h, 0, r // width] = [r, low]
    print(1, len(current))
    for i in range(2, 32):
        following = {}
        for (a, promise, _), (prev, low) in current.items():
            assert bool(promise) == bool(i % 2)
            for limit in ((promise,) if promise else (2, 3)):
                tag = 0 if promise else 5-limit
                keep = [v + single(b, limit) for b, v in enumerate(low)]
                for c in range(a+1):
                    old = F[a-c] + single(c, limit) - a
                    for n in range(max(0, hmin[i]-c), u-c):
                        h = c+n
                        charge = old + F[n] + h
                        if prev - charge < floor[i]:
                            break
                        penalty = 2*max(0, 1+hmin[2]-a-n) if i >= 4 and n else 0
                        options = ((fast, penalty), (slow, 0)) if penalty else ((fast, 0),)
                        for new, extra in options:
                            r = min(prev-charge-extra, C[h]-keep[c]-new[n])
                            if r < floor[i]:
                                continue
                            key = (h, tag, r // width)
                            if key not in following:
                                following[key] = [r, [10**9]*(h+1)]
                            dest = following[key]
                            dest[0] = max(dest[0], r)
                            out = dest[1]
                            for b in range(h+1):
                                val = out[b]
                                for s in range(max(0, b-n), min(b, c)+1):
                                    x = keep[s] + new[b-s]
                                    if x < val:
                                        val = x
                                out[b] = val
        current = following
        print(i, len(current))
        if not current:
            return i
    return None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    assert solve() == 31
