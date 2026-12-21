"""Check the half-path claims in rigidity.md and breakpoints.md. Disks are 1-based.

Python >= 3.10, standard library only.  No optimization (-O) since
assertions are checks. Search until the first goal *layer* in the
(N-1)-disk graph, with no assumed Frame-Stewart bound.
"""
from collections import Counter, deque
from functools import cache
from itertools import combinations
from math import comb, factorial
from random import Random


@cache
def phi(p, n):
    if n <= 1:
        return n
    if p == 3:
        return 2**n - 1
    return min(2 * phi(p, r) + phi(p - 1, n - r) for r in range(1, n))


def neighbors(state, p):
    m = len(state)
    top = [m] * p
    for i in range(m - 1, -1, -1):
        top[state[i]] = i
    for x, y in combinations(range(p), 2):
        i = min(top[x], top[y])
        if i < m:
            z = y if i == top[x] else x
            yield state[:i] + (z,) + state[i + 1:], (i + 1, z, state[i])


def search(p, n):
    start = (0,) * (n - 1)
    queue = deque([start])
    distance = {start: 0}
    while queue:
        end = []
        for _ in range(len(queue)):
            state = queue.popleft()
            if 0 not in state and 1 not in state:
                end.append(state)
            elif not end:
                for later, _ in neighbors(state, p):
                    if later not in distance:
                        distance[later] = distance[state] + 1
                        queue.append(later)
        if end:
            return end, distance
    raise AssertionError("unreachable goal")


def paths(p, state, distance):
    if distance[state] == 0:
        yield []
        return
    for before, last in neighbors(state, p):
        if distance.get(before) == distance[state] - 1:
            for prefix in paths(p, before, distance):
                yield prefix + [last]


def cyclic_word(k, source, target, third):
    a, b, c = map(frozenset, [(source, target), (source, third), (target, third)])
    return (a, b, c) if k % 2 else (b, a, c)


def check(p, n, moves, end):
    assert n >= p - 1
    assert len(moves) * 2 - 1 == phi(p, n)
    assert moves[-1] == (n, 0, 1)
    bottoms = sorted((d, col) for col, d in
                     {col: d for d, col in enumerate(end, 1)}.items())
    assert len(bottoms) == p - 2
    freq = Counter(d for d, x, y in moves)
    levels = []
    level = 3
    while comb(level + p - 3, p - 2) <= n:
        if n <= comb(level + p - 2, p - 2):
            levels.append(level)
        level += 1
    lengths = []
    low = 0
    for i, (b, col) in enumerate(bottoms):
        q = p - i
        r = b - low
        assert freq[b] == 1 and (b, 0, col) in moves
        for level in levels:
            if i and (all(u == comb(level + p - t - 4, p - t - 2)
                           for t, u in enumerate(lengths))
                      or r == comb(level + q - 3, q - 2)):
                h = moves.index((b, 0, col))
                assert all(d > low for d, x, y in moves[h:])
                assert set(end[:low]) == {a for _, a in bottoms[:i]}
                assert end[low - lengths[-1]:low] == (bottoms[i - 1][1],) * lengths[-1]
                assert sum(freq[d] for d in range(low + 1, n + 1)) * 2 - 1 == phi(q, n - low)
        lengths.append(r)
        if comb(p, 2) <= n <= comb(p + 1, 3):
            assert q - 1 <= r <= comb(q, 2)
            assert end[low:b] == (col,) * r
            assert sum(freq[d] for d in range(low + 1, b + 1)) == phi(q, r)
            assert sum(freq[d] for d in range(low + 1, n + 1)) * 2 - 1 == phi(q, n - low)
            h = moves.index((b, 0, col))
            tail = Counter(d for d, x, y in moves[h:] if low < d <= b)
            assert Counter(tail.values()) == Counter({1: q - 1, 2: r - q + 1})
        if levels:
            assert all(comb(l + q - 4, q - 2) <= r <= comb(l + q - 3, q - 2)
                       for l in levels)
        if q > 3 and levels:
            pivot = moves.index((b, 0, col))
            b_next, col_next = bottoms[i+1]
            start = moves.index((b_next, 0, col_next))
            after = Counter(d for d, _, _ in moves[start:] if low < d <= b)
            retained = Counter(d for d, _, _ in moves[pivot:] if low < d <= b)
            if 4 in levels:
                assert end[low:b] == (col,) * r
                assert sum(freq[d] for d in range(low + 1, b + 1)) == phi(q, r)
                assert all(retained[d] == 4 and count == 1
                           for d, count in after.items())
                # Both subwords, sharing the first full-cover move, must cover.
                board = {0, 1} | {y for _, y in bottoms[i+1:]}
                word = [(x, y) for d, x, y in moves[:start+1] if b < d <= b_next]
                seen = set()
                for j, pair in enumerate(word):
                    seen.update(pair)
                    if seen == board:
                        break
                assert seen == board == {v for pair in word[j:] for v in pair}
            for l in levels:
                # When earlier groups have already been removed, apply the
                # one-extra-disk estimate only if the residual is optimal.
                if 2*sum(freq[d] for d in range(low+1, n+1))-1 != phi(q, n-low):
                    continue
                excess = r - comb(l+q-4, q-2)
                shortfall = comb(l+q-4, q-3) - (b_next-b)
                x = sum(freq[d] for d in range(b+1, n+1))-(phi(q-1, n-b)+1)//2
                assert 0 <= x and x + sum(after.values()) <= (1 << (l-3))*min(excess, shortfall)
                if min(excess, shortfall) <= 2:
                    assert x == 0 and end[low:b] == (col,) * r
        if q == 3 and n >= comb(p, 2):
            k = r + 1
            assert end[low:b] == (col,) * r
            projected = [(time, frozenset((x, y)))
                         for time, (d, x, y) in enumerate(moves) if d > low]
            assert len(projected) == 2**(k - 1)
            pattern = cyclic_word(k, 0, 1, col)
            assert all(pair == pattern[j % 3] for j, (_, pair) in enumerate(projected))
            stop = projected[2**(k - 2)][0]
            assert all(d > low for d, x, y in moves[stop:])
            assert all(z not in {0, 1, col} for z in end[:low])
        low = b


def all_shortest(p, n):
    ends, distance = search(p, n)
    normalized = [end for end in ends
                  if tuple(dict.fromkeys(end)) == tuple(range(2, p))]
    assert len(ends) == len(normalized) * factorial(p - 2)
    count = 0
    for end in normalized:
        for actions in paths(p, end, distance):
            check(p, n, actions + [(n, 0, 1)], end)
            count += 1
    print(f"{p:2}  {n:2}  {len(normalized):4}  {count:8}", flush=True)
    return count


def constructed(groups, rng):
    p = len(groups) + 2
    n = sum(groups) + 1
    pos = [0] * n
    moves = []

    def tower(offset, size, s, t, pegs):
        if not size:
            return
        if size == 1:
            assert pos[offset] == s and {s, t}.isdisjoint(pos[:offset])
            moves.append((offset + 1, s, t))
            pos[offset] = t
            return
        q = len(pegs)
        aux = rng.choice([v for v in pegs if v not in (s, t)])
        r = size - 1 if q == 3 else rng.choice(
            [a for a in range(1, size)
             if 2 * phi(q, a) + phi(q - 1, size - a) == phi(q, size)])
        tower(offset, r, s, aux, pegs)
        tower(offset + r, size - r, s, t, [v for v in pegs if v != aux])
        tower(offset, r, aux, t, pegs)

    offset = 0
    for i, size in enumerate(groups):
        tower(offset, size, 0, i + 2, [0, 1, *range(i + 2, p)])
        offset += size
    tower(n - 1, 1, 0, 1, [0, 1])
    check(p, n, moves, tuple(pos[:-1]))
    # Replay the same group words, always taking the largest available
    # group first. This keeps each projection fixed but permits shuffling.
    buckets = []
    first = 0
    for size in groups + [1]:
        buckets.append(deque(m for m in moves if first < m[0] <= first + size))
        first += size
    shuffled = []
    state = [0] * n
    while len(shuffled) < len(moves):
        for bucket in reversed(buckets):
            if not bucket:
                continue
            d, x, y = bucket[0]
            assert state[d-1] == x
            if {x, y}.isdisjoint(state[:d-1]):
                state[d-1] = y
                shuffled.append(bucket.popleft())
                break
        else:
            raise AssertionError("No legal next step")
    assert state == pos
    check(p, n, shuffled, tuple(state[:-1]))
    return moves != shuffled


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print(" p   N  mids    halves (up to auxiliary peg permutations)")
    total = sum(all_shortest(p, n)
                for p, last in [(3, 10), (4, 11), (5, 11), (6, 8)]
                for n in range(p - 1, last + 1))
    rng = Random(20261220)
    examples = 0
    changed = 0
    for p in range(3, 9):
        for level in range(3, 9):
            lo = [comb(level + q - 4, q - 2) for q in range(p, 2, -1)]
            hi = [comb(level + q - 3, q - 2) for q in range(p, 2, -1)]
            if sum(hi) > 250:
                continue
            for e in range(6):
                sizes = [rng.randint(a, b) for a, b in zip(lo, hi)]
                changed += constructed(lo if e == 0 else hi if e == 1 else sizes, rng)
                examples += 1
    print(f"OK: {total} BFS halves, {examples} recursive samples")
    print(f"Changed order in {changed} samples; checked all shuffled replays.")
