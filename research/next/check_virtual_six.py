"""Four-peg virtual transfers, 6 small disks. Pure Python, no data files.

The word lists the pairs of pegs forbidden to the six disks at the moments
when a larger disk moves. Distances between these events have no restrictions.
"""
from collections import deque
from itertools import combinations, product

RODS = range(4)
EDGES = tuple(combinations(RODS, 2))
FIRST = (0, 1)
TOWERS = tuple((r,)*6 for r in RODS)
# Values are savings from (block count + 1) transfers of a six-disk tower.
SINGLE = (10, 7, 4, 3, 2, 1)
DOUBLE = ((18, 15, 14, 13), (15, 12, 9, 8),
          (14, 9, 7, 6), (13, 8, 6, 5))
TRIPLE = (28, 25, 22, 19)


def neighbours(state):
    # Positions are indexed from the smallest to the largest disk.
    free = set(RODS)
    for i, src in enumerate(state):
        if src in free:
            free.remove(src)
            for dst in sorted(free):
                yield state[:i] + (dst,) + state[i+1:]


def prepare():
    states = list(product(RODS, repeat=6))
    ids = {p: i for i, p in enumerate(states)}
    edges = [[ids[u] for u in neighbours(p)] for p in states]
    assert all(i in edges[j] for i, row in enumerate(edges) for j in row)
    tower = [ids[p] for p in TOWERS]
    choices = {e: [ids[p] for p in product(sorted(set(RODS)-set(e)), repeat=6)]
               for e in EDGES}
    dist = {}
    for start in set().union(*choices.values()):
        row = bytearray([255])*len(states)
        row[start] = 0
        q = deque([start])
        while q:
            s = q.popleft()
            for v in edges[s]:
                if row[v] == 255:
                    row[v] = row[s]+1
                    q.append(v)
        assert max(row) < 255
        dist[start] = row
    assert len(dist) == 4 + 6*(2**6 - 2)
    assert all(dist[x][y] == (0 if x == y else 17) for x in tower for y in tower)
    return dist, choices, tower


def bound(lengths):
    if len(lengths) == 1:
        return SINGLE[lengths[0]-1]
    if len(lengths) == 2:
        return DOUBLE[lengths[0]-1][lengths[1]-1]
    return TRIPLE[lengths.count(2)]


def certify():
    dist, allowed, tower = prepare()
    costs = {}
    counts = {}

    def extend(active, last, lengths, prices):
        # Costs just after a larger disk event. All current positions are legal.
        here = allowed[last]
        paths = [(price, dist[pos]) for price, pos in zip(prices, here)]

        def best(t):
            return min(fee + ds[t] for fee, ds in paths)

        worst = max(map(best, tower))
        saved = 17*(len(lengths)+1)-worst
        assert saved >= bound(lengths), (lengths, saved)
        costs[lengths] = min(saved, costs.get(lengths, saved))
        counts[lengths] = counts.get(lengths, 0) + 1
        for e in EDGES:
            if e == last:
                continue
            union = active.union(e)
            if len(union) == 4:
                new = lengths + (1,)
                union = set(e)
            else:
                new = lengths[:-1] + (lengths[-1]+1,)
            if len(new) > 3 or max(new) > (6, 4, 2)[len(new)-1]:
                continue
            extend(union, e, new, [best(t) for t in allowed[e]])

    extend(set(FIRST), FIRST, (1,), [dist[tower[0]][t] for t in allowed[FIRST]])
    expected = {seq for i, m in enumerate((6, 4, 2), start=1)
                for seq in product(range(1, m+1), repeat=i)}
    assert set(costs) == expected
    for lengths in sorted(costs, key=lambda t: (len(t), t)):
        assert costs[lengths] == bound(lengths)
        print(lengths, "words", counts[lengths], "minimum saving", costs[lengths])
    print("Checked", sum(counts.values()), "normalized words and",
          4*sum(counts.values()), "endpoints.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    certify()
