"""Finite cross-checks for towers.md. Python 3.10+, standard library only.

Run from the repository root with python -B research/2026-12-20/check_towers.py.
The tests reconstruct concrete moves. The all-parameter argument is in the text.
"""

from collections import deque
from functools import cache
from itertools import product
from math import comb


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def start(p, level):
    return comb(level + p - 3, p - 2)


def width(p, level):
    return comb(level + p - 3, p - 3)


def base(p, level):
    return sum((1 << j) * width(p, j) for j in range(level))


@cache
def cap(t, p):
    if t == 0 or p == 0:
        return 0
    return cap(t, p - 1) + 2 * cap(t - 1, p) + p - 1


@cache
def spec(p, n):
    """Frame-Stewart cost and a minimizing number of parked disks, positive splits."""
    if n <= 1 or p == 3:
        return (1 << n) - 1, None
    return min((2 * spec(p, j)[0] + spec(p - 1, n - j)[0], j)
               for j in range(1, n))


def fs(p, n):
    return spec(p, n)[0]


def four_gamma(p, n):
    return 4 * n if n < p - 1 else fs(p, n) + 2 * p - 1


def check_identities():
    for p in range(15):
        for t in range(14):
            c = cap(t, p)
            require(c == sum((1 << j) * comb(p + j, j + 2) for j in range(t)), p, t)
            if p >= 3:
                a = t + 2
                require(4 * c + base(p, a) + 2 * p - 1 == (1 << a) * start(p, a), p, t)
                require(1 + sum(start(q, a - 1) for q in range(3, p + 1)) == start(p, a))
                require(1 + 2 * sum(base(q, a - 1) for q in range(3, p + 1)) == base(p, a))
                require(sum(width(q, a - 1) for q in range(3, p + 1)) == width(p, a))
    for p in range(3, 13):
        level = 0
        for n in range(221):
            while n >= start(p, level + 1):
                level += 1
            expected = base(p, level) + (1 << level) * (n - start(p, level))
            require(expected == fs(p, n), p, n, level)
            if p > 3:
                require(fs(p, n) <= fs(p - 1, n), p, n)
            require(four_gamma(p, n) % 4 == 0, p, n)
    print("Constants for p=0..14, t=0..13 and split costs for p=3..12, n=0..220 passed.")


def transfer(pegs, n, source, target, lo=0):
    """Produce (disk, source, target) triples, smallest index = 0."""
    if n == 0:
        return
    if n == 1:
        yield lo, source, target
        return
    spare = next(x for x in pegs if x not in (source, target))
    j = n - 1 if len(pegs) == 3 else spec(len(pegs), n)[1]
    yield from transfer(pegs, j, source, spare, lo)
    yield from transfer(tuple(x for x in pegs if x != spare), n - j, source, target, lo + j)
    yield from transfer(pegs, j, spare, target, lo)


def play(pegs, initial, moves, *, active=False):
    pos = list(initial)
    require(all(x in pegs for x in pos))
    moved = set()
    for d, x, y in moves:
        require(0 <= d < len(pos) and pos[d] == x and x != y and y in pegs, d, x, y)
        require(not any(v == x or v == y for v in pos[:d]), d, x, y)
        pos[d] = y
        moved.add(d)
    if active:
        require(len(moved) == len(pos), "some disk idle")
    return tuple(pos)


def reverse(moves):
    return [(d, y, x) for d, x, y in reversed(moves)]


def essential_example(p, level, e, *, lower_first=False):
    """Extend through p pegs with total offset e at level level + 1."""
    require(p >= 3 and level >= 1 and 0 <= e <= width(p, level + 1))
    sizes = {}
    rest = e
    order = range(3, p + 1) if lower_first else range(p, 2, -1)
    for q in order:
        add = min(rest, width(q, level))
        rest -= add
        sizes[q] = start(q, level) + add
    require(rest == 0)
    initial = (0,)
    moves = [(0, 0, 1)]
    for q in range(3, p + 1):
        u = sizes[q]
        pegs = tuple(range(q))
        new, hole = q - 1, q - 2
        require(hole not in initial)
        xs = list(transfer(pegs, u, new, hole))
        require(len(xs) == fs(q, u))
        require(play(pegs, (new,) * u, xs, active=True) == (hole,) * u)
        cut = next(i for i, step in enumerate(xs) if step[0] == u - 1)
        require(xs[cut] == (u - 1, new, hole) and 2 * cut + 1 == len(xs))
        evac = xs[:cut]
        small = play(pegs, (new,) * (u - 1), evac)
        require(new not in small and hole not in small)
        initial = small + initial + (hole,)
        moves = ([(len(initial) - 1, hole, new)] + reverse(evac)
                 + [(d + u - 1, x, y) for d, x, y in moves])
        final = play(pegs, initial, moves, active=True)
        require(new not in initial and all(x != y for x, y in zip(initial, final)))
    n = start(p, level + 1) + e
    require(len(initial) == n and 4 * len(moves) == four_gamma(p, n))
    require(1 + 2 * sum(fs(q, u) for q, u in sizes.items()) == fs(p, n))
    return n, len(moves)


def clip(pegs, initial, moves):
    """A concrete replay for the stronger variant retaining oriented moves.

    Return the new initial board and the retained indices into moves.
    The input starts from a tower and must activate all disks.
    """
    n, p = len(initial), len(pegs)
    require(len(set(initial)) <= 1)
    play(pegs, initial, moves, active=True)
    if n <= 1:
        return initial, list(range(len(moves)))
    require(p >= 3)
    last = next(i for i, (d, _, _) in enumerate(moves) if d == n - 1)
    before = play(pegs, initial, moves[:last])
    source, target = moves[last][1:]
    require(source not in before[:-1] and target not in before[:-1])
    high_visit = {source: n - 1}
    for disk, _, y in moves[:last]:
        high_visit[y] = max(disk, high_visit.get(y, -1))
    d, omit = min((high_visit[y], y) for y in set(before[:-1]))
    r = d + 1
    first = next(i for i, step in enumerate(moves) if step[0] == d)
    small = play(pegs, initial, moves[:first])[:r]
    loc = [i for i in range(last + 1) if moves[i][0] >= r]
    require(all(i >= first and omit not in moves[i][1:] for i in loc))
    upper = [(moves[i][0] - r, *moves[i][1:]) for i in loc]
    big, chosen = clip(tuple(y for y in pegs if y != omit), initial[r:], upper)
    keep = sorted([loc[i] for i in chosen]
                  + [i for i in range(first, last + 1) if moves[i][0] < r])
    play(pegs, small + big, [moves[i] for i in keep], active=True)
    require(4 * len(keep) + fs(p, n) <= 4 * len(moves) + 2 * p - 3, p, n)
    return small + big, keep


def check_paths():
    for p, maximum in [(3, 10), (4, 18), (5, 42), (6, 27)]:
        pegs = tuple(range(p))
        for n in range(maximum + 1):
            xs = list(transfer(pegs, n, 0, 1))
            require(len(xs) == fs(p, n))
            first = next((i for i, a in enumerate(xs) if a[0] == n - 1), -1)
            front = xs[:first + 1]
            _, keep = clip(pegs, (0,) * n, front)
            require(4 * len(keep) == four_gamma(p, n))
            # Also try a deliberately nonshortest path, including a return
            # of the largest disk, to test the cutoff at the first departure.
            clip(pegs, (0,) * n, xs + reverse(xs) + xs)
    for p in range(3, 8):
        for level in range(1, 5):
            for e in range(width(p, level + 1) + 1):
                for lower_first in [True, False]:
                    essential_example(p, level, e, lower_first=lower_first)
    print("All concrete extension and clipping examples passed.")
    print("p n level e FS(n) N FS(N) Gamma(N) Gamma(n)")
    for n in (27, 120, 121, 122, 165):
        level = 1
        while start(5, level + 1) <= n:
            level += 1
        e = n - start(5, level)
        big, length = essential_example(5, level, e)
        xs = list(transfer(tuple(range(5)), n, 0, 1))
        first = next(i for i, a in enumerate(xs) if a[0] == n - 1)
        _, keep = clip(tuple(range(5)), (0,) * n, xs[:first + 1])
        require(4 * len(keep) == four_gamma(5, n))
        print(5, n, level, e, fs(5, n), big, fs(5, big), length, len(keep))


def bfs(p, n):
    """Independent exact minima. State = configuration and activation mask."""
    states = p ** n
    weight = [p ** j for j in range(n)]
    edges = [[] for _ in range(states)]
    for c in range(states):
        free = set(range(p))
        for d, w in enumerate(weight):
            x = c // w % p
            if x in free:
                free.remove(x)
                for y in free:
                    edges[c].append((c + (y - x) * w, 1 << d))
    target = sum(weight)
    q = deque([0])
    dist = [-1] * states
    dist[0] = 0
    while q:
        c = q.popleft()
        if c == target:
            break
        for new, _ in edges[c]:
            if dist[new] == -1:
                dist[new] = dist[c] + 1
                q.append(new)
    require(dist[target] == fs(p, n), p, n, "tower", dist[target])
    full = (1 << n) - 1
    seen = bytearray(states << n)
    frontier = [c << n for c in range(states)]
    for key in frontier:
        seen[key] = 1
    depth = 0
    while frontier:
        following = []
        for key in frontier:
            mask = key & full
            if mask == full:
                require(4 * depth == four_gamma(p, n), p, n, "essential", depth)
                return
            for new, bit in edges[key >> n]:
                after = (new << n) | mask | bit
                if not seen[after]:
                    seen[after] = 1
                    following.append(after)
        depth += 1
        frontier = following
    raise AssertionError(("no essential path", p, n))


if __name__ == "__main__":
    check_identities()
    check_paths()
    for p, n in product(range(3, 6), range(7)):
        bfs(p, n)
    print("Both exact minima checked by BFS for p=3..5, n=0..6.")
