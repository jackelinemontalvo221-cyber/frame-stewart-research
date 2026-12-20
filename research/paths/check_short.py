"""Check short.md against a BFS that uses no two-move assumption.

States list pegs of disks in increasing order. Peg 0 is the source.
Nonzero pegs are canonicalized for the BFS only, including the future target.
"""
from collections import defaultdict
from functools import cache
from math import comb, factorial, perm

from check_stability import neighbors


def normalize(a):
    mapping = {0: 0}
    return tuple(mapping.setdefault(x, len(mapping)) for x in a)


def face_bfs(p, n):
    """Per labeled endpoint multiplicity, one representative per peg orbit."""
    front = {(0,) * n: 1}
    seen = set(front)
    depth = 0
    while front:
        good = {a: total for a, total in front.items() if 0 not in a and max(a, default=0) < p-1}
        if good:
            result = {}
            for a, total in good.items():
                size = perm(p-1, len(set(a)))
                assert total % size == 0
                result[a] = total//size
            return depth, result
        new = defaultdict(int)
        for a, total in front.items():
            for _, b in neighbors(p, a):
                b = normalize(b)
                if b not in seen:
                    new[b] += total
        seen.update(new)
        front = new
        depth += 1
    raise AssertionError('face unreachable')


def partitions(n, h, a=(), used=0):
    if len(a) == n:
        if used == h:
            yield a
        return
    if n-len(a) >= h-used:
        for y in range(1, min(h, used+1)+1):
            yield from partitions(n, h, a+(y,), max(used, y))


def test(a, p):
    assert set(a) == set(range(1, p-1))
    b = {y: d for d, y in enumerate(a, 1)}
    return all(b[y] - sum(a.count(z) for z in b if b[z] < b[y]) <= p-j
               for j, y in enumerate(sorted(b, key=b.get), 1))


def construct(p, a):
    """A canonical schedule, no graph search."""
    n = len(a)
    b = {y: d for d, y in enumerate(a, 1)}
    seq = sorted(b, key=b.get)
    h = len(seq)
    targets = [None]+seq+[p-1]
    ends = [0]+[b[y] for y in seq]
    intervals = {d: (next(i for i, x in enumerate(ends) if x > d), targets.index(y))
                 for d, y in enumerate(a, 1) if b[y] != d}
    colors = {}
    for d, (i, k) in sorted(intervals.items(), key=lambda item: -item[1][1]):
        used = {color for e, color in colors.items() if intervals[e][0] <= k}
        colors[d] = next(c for c in range(k+1, h+2) if c not in used)
    state = [0]*n

    def move(d, y):
        x = state[d-1]
        assert x != y and not {x, y}.intersection(state[:d-1])
        state[d-1] = y
        return d, x, y

    word = []
    for i in range(1, h+1):
        for d in range(ends[i-1]+1, ends[i]):
            word.append(move(d, targets[colors[d]]))
        word.append(move(ends[i], targets[i]))
        for d in sorted((d for d, (_, k) in intervals.items() if k == i), reverse=True):
            word.append(move(d, targets[i]))
    assert tuple(state) == a and len(word) == 2*n-h
    return word


def schedules(p, a):
    """Count all ways to place first and second moves per short.md section 4."""
    bottom = {y: d for d, y in enumerate(a, 1)}
    rank = {x: i for i, x in enumerate(sorted(bottom, key=bottom.get), 1)}
    rank[p-1] = p-1
    below = {d: max((i for i, t in enumerate(a[:d-1], 1) if t == y), default=0)
             for d, y in enumerate(a, 1)}
    above = {z: d for d, z in below.items() if z}

    @cache
    def count(next_disk, waiting):
        if next_disk > len(a) and not any(waiting):
            return 1
        total = 0
        if next_disk <= len(a):
            y = a[next_disk-1]
            if next_disk == bottom[y]:
                if not waiting[y]:
                    total += count(next_disk+1, waiting)
            else:
                for z in range(1, p):
                    if rank[z] > rank[y] and not waiting[z]:
                        total += count(next_disk+1, waiting[:z]+(next_disk,)+waiting[z+1:])
        for z, d in enumerate(waiting):
            if d and above[d] < next_disk and above[d] not in waiting:
                total += count(next_disk, waiting[:z]+(0,)+waiting[z+1:])
        return total

    ans = count(1, (0,)*p)
    count.cache_clear()
    return ans


def check(p, n, count=True):
    h = p-2
    distance, actual = face_bfs(p, n)
    assert distance == 2*n-h
    allowed = {a for a in partitions(n, h) if test(a, p)}
    assert allowed == set(actual)
    for a in allowed:
        construct(p, a)
        if count:
            assert actual[a] == schedules(p, a)
    if n == comb(p, 2)-1:
        assert len(allowed) == 1
    if h < n < comb(p, 2)-1:
        # Pick one admissible mixed stack with the first disks separated throughout.
        def never_together(a):
            x = [0]*n
            for d, _, y in construct(p, a):
                x[d-1] = y
                if x[0] == x[1] and x[0] not in (0, p-1):
                    return False
            return max(i for i, v in enumerate(a, 1) if v == a[0]) > max(
                i for i, v in enumerate(a, 1) if v == a[1])
        assert any(never_together(a) for a in allowed)
    return len(allowed)*factorial(h), sum(x*x for x in actual.values())*factorial(h)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print('p N labeled-midpoints labeled-paths')
    for p in range(3, 8):
        for n in range(p-2, min(10, comb(p, 2))):
            print(p, n+1, *check(p, n))
