"""Replay the critical examples of sharp4.md. Python 3.10+, standard library."""
from itertools import product

from check_nearby import alpha, encode, four_bfs, gamma, s


def transfer(disks, pegs, start, goal):
    """Generate a shortest transfer by a standard admissible split."""
    n, p = len(disks), len(pegs)
    if not n:
        return
    if n == 1:
        yield disks[0], start, goal
        return
    spare = next(y for y in pegs if y not in (start, goal))
    if p == 3:
        yield from transfer(disks[:-1], pegs, start, spare)
        yield disks[-1], start, goal
        yield from transfer(disks[:-1], pegs, spare, goal)
    else:
        level = 1
        while s(p, level+1) <= n:
            level += 1
        r = min(s(p, level), n-s(p-1, level))
        assert 0 <= r < n
        yield from transfer(disks[:r], pegs, start, spare)
        yield from transfer(disks[r:], tuple(y for y in pegs if y != spare),
                            start, goal)
        yield from transfer(disks[:r], pegs, spare, goal)


def construction(p, level):
    n = s(p, level)
    pegs = tuple(range(p))
    at = 1
    for j in range(p, 4, -1):
        stop = at + s(j, level-1)
        yield from transfer(range(at, stop), pegs, 0, j-1)
        pegs = pegs[:-1]
        at = stop
    assert pegs == (0, 1, 2, 3)
    u = at + s(4, level-1)
    g = at + s(4, level-2)
    assert n-u == level-1
    three = (0, 1, 3)
    inner = list(transfer(range(u+1, n), three, 0, 3)) + [(n, 0, 1)]
    z = 4-inner[0][1]-inner[0][2]
    other = 4-z
    available = (0, 2, other)
    yield from transfer(range(at, g+1), pegs, 0, z)
    yield from transfer(range(g+1, u), available, 0, other)
    yield u, 0, 2
    yield from transfer(range(g+1, u), available, other, 2)
    yield from transfer(range(at, g), pegs, z, 2)
    for i, (disk, a, b) in enumerate(inner):
        new = 4-a-b
        if i:
            assert new != z
            yield g, z, new
        z = new
        yield disk, a, b


def replay(p, level):
    n, w = s(p, level), 1 << (level-2)
    pegs = [list(range(n, 0, -1))] + [[] for _ in range(p-1)]

    def move(disk, a, b):
        assert a != b and pegs[a] and pegs[a][-1] == disk
        assert not pegs[b] or pegs[b][-1] > disk
        pegs[b].append(pegs[a].pop())

    half = list(construction(p, level))
    assert len(half) == alpha(p, n)+w-1
    assert half[-1] == (n, 0, 1)
    for disk, a, b in half[:-1]:
        assert disk != n
        move(disk, a, b)
    assert pegs[0] == [n] and not pegs[1]
    at = n-s(4, level)+1
    g, u = at+s(4, level-2), at+s(4, level-1)
    assert pegs[2] == [d for d in range(u, at-1, -1) if d != g]
    assert pegs[3] == list(range(n-1, u, -1)) + [g]
    assert at == 1+sum(s(j, level-1) for j in range(5, p+1))
    move(*half[-1])
    swap = [1, 0] + list(range(2, p))
    for disk, a, b in reversed(half[:-1]):
        move(disk, swap[b], swap[a])
    assert pegs[1] == list(range(n, 0, -1))
    assert 2*len(half)-1 == 2*alpha(p, n)-1 + 2*w-2


def endpoint_check():
    dist = four_bfs([0], 9)
    centers = [encode([x]*6 + [5-x]*3) for x in (2, 3)]
    near = four_bfs(centers, 9)
    ends = list(product((2, 3), repeat=9))
    opt = min(dist[encode(z)] for z in ends)
    wrong = []
    for z in ends:
        if max((i+1 for i, y in enumerate(z) if y != z[-1]), default=0) != 6:
            wrong.append(z)
    assert min(dist[encode(z)]-opt for z in wrong) == 3
    example = encode([2, 2, 2, 3, 2, 2, 2, 3, 3])
    assert (dist[example]-opt, near[example]) == (3, 22)
    print("4 pegs, 10 disks: 512 endpoints; minimum excess changing bases 3;"
          " example excess 3, distance 22")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for level in range(4, 65):
        l, v = s(4, level-1), level-2
        mu = 1 << (level-3)
        assert gamma(3, v) == mu//2+1
        assert gamma(4, l+v+1) == alpha(4, l)+mu+1
        assert alpha(4, l+1) == alpha(4, l)+2*mu
    for p in range(4, 9):
        for level in range(4, 13 if p == 4 else 9):
            replay(p, level)
        print("replay ok:", p, "pegs through level", level)
    endpoint_check()
