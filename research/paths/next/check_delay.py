"""Executable level-3 construction and replay. Run with Python 3.10+, assertions active."""
from functools import cache
from math import comb
from random import Random


@cache
def phi(p, n):
    if n < 2:
        return n
    if p == 3:
        return (1 << n) - 1
    return min(2*phi(p, i)+phi(p-1, n-i) for i in range(1, n))


def max_d(j, u):
    return min(j-3, u[j]-j+1, comb(j-1, 2)-u[j-1])


def vectors(p):
    u, d = {}, {3: 0, p+1: 0}

    def gen(j):
        if j > p:
            yield u.copy(), d.copy()
            return
        for u[j] in range(j-1, comb(j, 2)+1):
            for d[j] in range((max_d(j, u) if j > 3 else 0)+1):
                yield from gen(j+1)

    yield from gen(3)


def construct(p, u, d, rng=None):
    S, T = 0, 1
    # Designate peg j for Y_j. Peg 2 is not used.
    order, blocks, b = {}, {}, {p+1: 0}
    for j in range(p, 2, -1):
        x = list(range(j-1, 2, -1)) + [T]
        if rng and j > 4:
            x[1:] = rng.sample(x[1:], len(x)-1)
        order[j] = x
        e = [d[j]] + [0]*(j-3)
        rem = u[j]-j+1-d[j]
        ids = list(range(j-2))
        if rng:
            rng.shuffle(ids)
        for i in ids:
            cap = j-2-i-int(i < d[j+1])
            add = min(cap-e[i], rem)
            assert add >= 0
            e[i] += add
            rem -= add
        assert rem == 0
        start = b[j+1]+1
        blocks[j] = []
        for z in e:
            blocks[j].append(list(range(start, start+z+1)))
            start += z+1
        b[j] = start
        assert b[j]-b[j+1] == u[j]
    b[2] = N = b[3]+1
    result = []

    def move(disk, a, z):
        result.append((disk, a, z))

    def lift(ids, a, z, temp):
        assert ids and len(temp) >= len(ids)-1
        if rng:
            rng.shuffle(temp)
        for y, v in zip(ids[:-1], temp):
            move(y, a, v)
        move(ids[-1], a, z)
        for y, v in reversed(list(zip(ids[:-1], temp))):
            move(y, v, z)

    for j in range(p, 2, -1):
        # Close all non-first blocks of the previous group, largest first.
        if j < p:
            for i in range(j-2, 0, -1):
                lift(blocks[j+1][i], order[j+1][i], j+1, [S]+order[j+1][i+1:])
        D = d[j+1]
        for i in range(D):
            lift(blocks[j][i], S, order[j][i], order[j][i+1:])
            move(blocks[j+1][0][i], j, order[j][i])
        if j < p:
            lift(blocks[j+1][0][D:], j, j+1, [S]+order[j][D:])
        for i in range(D, j-2):
            lift(blocks[j][i], S, order[j][i], order[j][i+1:]+[j])
        move(b[j], S, j)
        for i in range(D-1, -1, -1):
            move(blocks[j+1][0][i], order[j][i], j+1)
    lift(blocks[3][0], T, 3, [S])
    move(N, S, T)
    return result


def validate(p, u, d, word):
    assert p >= 3
    S, T = 0, 1
    pegs = [S, T]+list(range(3, p+1))
    by_disk = [None]
    groups, at = {}, {}
    for j in range(p, 2, -1):
        groups[j] = list(range(len(by_disk), len(by_disk)+u[j]))
        by_disk.extend([j]*u[j])
        at[groups[j][-1]] = j
    N = len(by_disk)
    by_disk.append(2)
    at[N] = 2
    assert len(word)*2-1 == phi(p, N)
    assert word[-1] == (N, S, T)
    pos = [S]*(N+1)
    stacks = {x: [] for x in pegs}
    stacks[S] = list(range(N, 0, -1))
    costs = [0]*(p+1)
    delayed = {j: [] for j in groups}
    seen = set()
    for y, a, z in word:
        j = by_disk[y]
        assert 1 <= y <= N and max(a, z) <= j
        assert a != z and stacks[a] and stacks[a].pop() == y
        assert not stacks[z] or stacks[z][-1] > y
        stacks[z].append(y)
        pos[y] = z
        costs[j] += 1
        if delayed.get(j):
            assert y == delayed[j].pop() and z == j
        if y in at:
            assert j not in seen and a == S and z == (j if j != 2 else T)
            seen.add(j)
            if j+2 <= p:
                assert not delayed[j+2]
            if j < p:
                L = [x for x in groups[j+1] if pos[x] != j+1]
                assert L == groups[j+1][:d[j+1]]
                loc = [pos[x] for x in L]
                assert len(set(loc)) == len(loc) and not set(loc) & {S, j}
                delayed[j+1] = L
    for j in groups:
        assert stacks[j] == groups[j][::-1]
        assert costs[j] == phi(j, u[j])
    assert len(seen) == p-1
    # Complete the symmetric transfer. Replay the second half.
    swap = {S: T, T: S}
    for y, a, z in reversed(word[:-1]):
        a, z = swap.get(z, z), swap.get(a, a)
        assert stacks[a].pop() == y and (not stacks[z] or stacks[z][-1] > y)
        stacks[z].append(y)
    assert stacks[T] == list(range(N, 0, -1))


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = Random(20261221)
    for p in range(3, 8):
        n, m = 0, 0
        at_size = {}
        for u, d in vectors(p):
            at_size.setdefault(1 + sum(u.values()), set()).add(tuple(d[j] for j in range(4, p+1)))
            word = construct(p, u, d)
            validate(p, u, d, word)
            n += 1
            m += 2*len(word)-1
        from itertools import product
        lo, hi = comb(p, 2), comb(p+1, 3)
        for size in range(lo, hi+1):
            bound = min(size-lo, hi-size)
            expected = {a for a in product(*(range(j-2) for j in range(4, p+1)))
                        if sum(a) <= bound}
            assert expected == at_size[size]
            assert max(map(sum, expected)) == min(bound, comb(p-2, 2))
        print(f"exhaustive p={p}, vectors={n}, moves={m}", flush=True)
    for p in range(8, 14):
        n, m = 0, 0
        for sample in range(128):
            u = {j: rng.randint(j-1, comb(j, 2)) for j in range(3, p+1)}
            d = {p+1: 0, 3: 0}
            for j in range(4, p+1):
                d[j] = max_d(j, u) if sample % 2 else rng.randint(0, max_d(j, u))
            word = construct(p, u, d, rng)
            validate(p, u, d, word)
            n += 1
            m += 2*len(word)-1
        print(f"sampled p={p}, vectors={n}, moves={m}", flush=True)


if __name__ == "__main__":
    main()
