"""Prefix sums of move counts at four-peg cuts. No other project imports."""
from itertools import accumulate
from math import comb
from functools import cache


def layer(n, p):
    j = 0
    while comb(j+p-2, p-2) <= n:
        j += 1
    return j


@cache
def phi(n, p=5):
    return sum(1 << layer(i, p) for i in range(n))


def activation(n):
    return (phi(n)+1)//2


def essential(n):
    return (phi(n)+9)//4


def arithmetic(ell, top, final):
    rate = 1 << (ell-2)
    start = comb(ell+1, 3)
    ceiling = max(activation(i)+3-essential(i+3) for i in range(start, top+1))
    caps = [activation(top)-activation(top-t)-t for t in range(top)]
    need = [final]*rate
    min_active = [0]*rate
    for i in range(rate-1, 0, -1):
        def expense(m):
            if i == 1:
                return 2*m-min(3, m)
            if i == 2:
                return 2*m
            return 3*m-min(2, m)
        size = next((t for t in range(1, top) if caps[t]-expense(t) >= need[i]), top)
        min_active[i] = size
        need[i-1] = need[i]+max(size, 2*size-3)
    return ceiling, caps, need, min_active


def dominates(pref, other):
    return all(x <= y for x, y in zip(pref, other))


def simplify(lines):
    # Each line consists of a score and a vector of sorted counts.
    # A higher score and pointwise smaller prefix sums are favourable.
    keep = []
    for value, profile in sorted(lines, key=lambda x: (-x[0], x[1])):
        prefix = tuple(accumulate(profile))
        if any(dominates(before, prefix) for before in keep):
            continue
        keep.append(prefix)
        yield value, profile


def execute(ell, top, final, trace=True):
    ceiling, caps, need, min_active = arithmetic(ell, top, final)
    if trace:
        print('level, upper size, terminal r', ell, top, final)
        print('ceiling, required scores', ceiling, need[1:])
        print('required heights', min_active[1:])
    batch = {}
    steps = [m+max(0, m-2) for m in range(top)]
    for m in range(min_active[1], top):
        profile = tuple(1 if i < 3 else 2 for i in range(m))
        value = min(ceiling-m, caps[m]-sum(profile))
        if value >= need[1]:
            batch[m, 0] = [(value, profile)]
    widths = [len(batch)]
    for i, target in enumerate(need[2:], start=2):
        pool = {}
        for (old, promised), rows in batch.items():
            for value, history in rows:
                spare = value-target
                for limit in ([promised] if promised else [3, 2]):
                    tail = 0 if promised else 5-limit
                    for retained in range(min(old, spare)+1):
                        remaining = tuple(x+1 for x in history[:retained])
                        # Among retained disks, no more than limit move once.
                        lost = old-retained
                        base = steps[lost]-lost+retained+max(0, retained-limit)
                        if base > spare:
                            continue
                        for total in range(max(retained, min_active[i]), min(top, 1+spare)):
                            fresh = total-retained
                            cost = base+steps[fresh]+fresh
                            if cost > spare:
                                break
                            for quick in ([False, True] if fresh else [False]):
                                bonus = 0
                                if quick:
                                    new = (2,)*min(fresh, 2)+(3,)*max(fresh-2, 0)
                                    if i >= 4:
                                        bonus = 2*max(0, min_active[2]+1-old-fresh)
                                else:
                                    new = (4,)*fresh
                                row = tuple(sorted(remaining+new))
                                score = min(value-cost-bonus, caps[total]-sum(row))
                                if score >= target:
                                    bucket = pool.setdefault((total,tail), {})
                                    if score > bucket.get(row,-1):
                                        bucket[row] = score
        batch = {k:list(simplify((r,w) for w,r in group.items()))
                 for k,group in pool.items()}
        widths.append(sum(map(len,batch.values())))
        if trace:
            print(i, widths[-1], max((v for a in batch.values() for v,w in a), default=0), flush=True)
        if not batch:
            break
    return widths,batch

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    result, survivors = execute(6, 56, 26)
    assert result == [47,60,200,523,150,201,85,69,29,58,20,15,4,3,0]
    assert not survivors
    print('No state after 15 cuts')
