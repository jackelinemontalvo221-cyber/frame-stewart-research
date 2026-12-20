"""Finite checks for stability.md. Disk labels in the code start at 1."""
from collections import Counter, deque
from functools import cache
from itertools import product
from math import comb, factorial


@cache
def phi(p, n):
    if n <= 1:
        return n
    if p == 3:
        return 2**n - 1
    return min(2*phi(p, t) + phi(p-1, n-t) for t in range(1, n))


def s(q, level):
    return comb(level + q - 3, q - 2)


def level_of(p, n):
    level = 1
    while s(p, level+1) <= n:
        level += 1
    return level


def neighbors(p, state):
    top = [None] * p
    for d, x in enumerate(state, 1):
        if top[x] is None:
            top[x] = d
    for x, d in enumerate(top):
        if d is None:
            continue
        for y, t in enumerate(top):
            if t is None or d < t:
                yield (d, x, y), state[:d-1] + (y,) + state[d:]


def bfs(p, roots, max_depth=None):
    depth = dict.fromkeys(roots, 0)
    ways = Counter(depth.keys())
    todo = deque(depth)
    while todo:
        a = todo.popleft()
        if max_depth is not None and depth[a] >= max_depth:
            continue
        for _, b in neighbors(p, a):
            if b not in depth:
                depth[b] = depth[a]+1
                todo.append(b)
            if depth[b] == depth[a]+1:
                ways[b] += ways[a]
    return depth, ways


def bottoms(a):
    return tuple(sorted({x: d for d, x in enumerate(a, 1)}.values()))


def predicted(p, n):
    level = level_of(p, n)
    boxes = [range(s(q, level-1), s(q, level)+1) for q in range(p, 2, -1)]
    for gaps in product(*boxes):
        if sum(gaps) == n-1 and sorted(gaps, key=bool, reverse=True) == list(gaps):
            yield tuple(sum(gaps[:i+1]) for i, x in enumerate(gaps) if x)


def check_faces(p, n):
    # Distances to the face are computed with no Frame-Stewart pruning.
    root = (0,) * (n-1)
    dist, ways = bfs(p, [root])
    face = {a: d for a, d in dist.items() if min(a, default=2) >= 2}
    best = min(face.values())
    mids = {a for a, d in face.items() if d == best}
    assert 2*best+1 == phi(p, n)
    assert {bottoms(a) for a in mids} == set(predicted(p, n))
    paths = sum(ways[a]**2 for a in mids)
    h = min(n-1, p-2)
    orbit = factorial(p-2)//factorial(p-2-h)
    assert paths % orbit == 0
    assert (paths == orbit) == (p == 3 or n <= p-1)
    if p**n <= 100000:
        full_dist, full_ways = bfs(p, [(0,)*n])
        assert full_dist[(1,)*n] == 2*best+1
        assert full_ways[(1,)*n] == paths
    return best, len(mids), paths, paths//orbit


def replay(state, actions):
    a = list(state)
    for d, x, y in actions:
        assert a[d-1] == x and x != y and not {x, y}.intersection(a[:d-1])
        a[d-1] = y
    return tuple(a)


def clip(p, n, moves, end):
    # Branch over every tie, starting from the actual history of this path.
    def group(q, lower, starts, sizes, loss, deleted):
        if lower == n-1:
            w = [m for j, m in enumerate(moves) if j not in deleted]
            assert {d for d, _, _ in w} == set(range(1, n+1))
            assert replay(starts + (0,), w) == end + (1,)
            gamma = max(n, (phi(p, n)+2*p-1)//4) if n >= p-1 else n
            v = (phi(p, n)-1)//2
            delta = len(moves)-1-v
            d = sum(phi(p-i, k) for i, k in enumerate(sizes))-v
            eps = len(w)-gamma
            missing = min(n-1, p-2)-len(sizes)
            assert min(d, missing, loss, eps) >= 0
            assert 2*delta == d + missing + 2*loss + 2*eps
            gaps = sizes + (0,)*(q-2)
            level = level_of(p, n)
            if n == s(p, level) and level >= 3:
                dev = sum(abs(k-s(p-i, level-1)) for i, k in enumerate(gaps))
                assert dev//2 <= delta//(2**(level-3))
            yield gaps
            return
        visitors = {y: max(d for d, _, z in moves if z == y and d > lower)
                    for y in set(end[lower:])}
        b = min(visitors.values())
        size = b-lower
        cutoff = next(i for i, (d, _, _) in enumerate(moves) if d == b)
        head = {i for i in range(cutoff) if moves[i][0] > lower}
        state = replay((0,)*n, moves[:cutoff])
        excess = len(head)-(phi(q, size)-1)//2
        assert excess >= 0
        for y, top in visitors.items():
            if top == b:
                assert all(y not in (x, z) for d, x, z in moves if d > b)
                yield from group(q-1, b, starts+state[lower:b], sizes+(size,),
                                 loss+excess, deleted | head)
    yield from group(p, 0, (), (), 0, set())


def repair(n, moves):
    word = list(moves)
    while True:
        end = replay((0,)*n, word)
        for y in set(end[:-1]):
            b = max(d for d, _, z in word if z == y)
            i = next(j for j, a in enumerate(word) if a[0] == b and a[2] == y)
            if any(d == b for d, _, _ in word[i+1:]):
                word = word[:i+1] + [a for a in word[i+1:] if a[0] != b]
                break
        else:
            return word, end[:-1]


def near(p, n, extra):
    # Exact lower bounds from the target set keep every walk within the budget.
    root = (0,)*(n-1)
    rev, _ = bfs(p, product(range(2, p), repeat=n-1))
    count = Counter()
    def walk(a, moves):
        delta = len(moves)-rev[root]
        if rev[a] == 0:
            word = moves+[(n, 0, 1)]
            raw = list(clip(p, n, word, a))
            fixed, result = repair(n, word)
            change = len(word)-len(fixed)
            assert sum(u != v for u, v in zip(a, result)) <= change <= delta
            checked = list(clip(p, n, fixed, result)) if change else raw
            u, = checked
            assert tuple(sum(u[:i+1]) for i, k in enumerate(u) if k) == bottoms(result)
            count[delta] += 1
            count['ties'] += len(raw) > 1
            count['repaired'] += change > 0
        if delta < extra:
            for m, b in neighbors(p, a):
                if delta+1+rev[b] <= extra:
                    walk(b, moves+[m])
    walk(root, [])
    return count


if __name__ == '__main__':
    print('p n V midpoints paths orbits')
    for pegs, limit in [(3, 9), (4, 10), (5, 8), (6, 7), (7, 6)]:
        for disks in range(1, limit+1):
            print(pegs, disks, *check_faces(pegs, disks))
    total = Counter()
    for pegs, limit in [(3, 6), (4, 6), (5, 5)]:
        for disks in range(1, limit+1):
            total.update(near(pegs, disks, 2))
    print('walks by excess and diagnostic counts:', dict(total))
