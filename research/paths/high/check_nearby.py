"""Arithmetic and full endpoint checks for nearby.md, Python 3.10+."""
from collections import Counter, deque
from functools import cache
from itertools import product
from math import comb


def s(j, t):
    return comb(t + j - 3, j - 2)


@cache
def alpha(j, n):
    assert n > 0
    cost = 0
    t = 0
    while s(j, t) < n:
        cost += (min(n, s(j, t+1)) - s(j, t)) << t
        t += 1
    return (cost+1)//2


def gamma(j, n):
    if n < j-1:
        return n
    return (alpha(j, n)+j-1)//2


def local_checks(p, level):
    q = p-1
    base, l, v0, k0 = s(p, level), s(p, level-1), s(q, level-1), s(q, level)
    w = 1 << (level-2)
    mu, rho = w//2, 3*w//4
    if q >= 4:
        assert alpha(q-1, v0-1) - alpha(q, v0-1) >= w
        assert gamma(q-1, k0-1) - gamma(q, k0-1) >= 3*mu
    for du, dv in product((-1, 0, 1), repeat=2):
        if abs(du + dv) > 1 or (q == 3 and du + dv != 0):
            continue
        u, v, k = l+du, v0+dv, k0-du
        loss = 2*alpha(p, u)-1 + alpha(q, k)-alpha(p, base)
        gap = alpha(p, u)+gamma(q, v)-gamma(p, u+v)
        delta = gamma(q, k+1)-gamma(q, k)
        inner = w if not du and dv else 0
        assert loss == w * abs(du)
        if du < 0 or (du == 0 and dv >= 0):
            assert gap == 0
        elif du == 1 and dv == -1:
            assert gap == 3*mu//2
        else:
            assert gap <= mu
        assert rho-1-loss+gap-inner//2 < min(delta, w)
        assert alpha(q, v+1)-alpha(q, v) >= (mu if dv < 0 else w)
    assert alpha(p, l) > w and alpha(3, level-1) == w
    # Additional split loss in the upper-bound construction.
    assert 2*(alpha(4, s(4, level-1)+1)-alpha(4, s(4, level-1))
              + alpha(3, level-2)-alpha(3, level-1)) == w


def four_bfs(starts, m):
    """No assumed distance, midpoint or split in the BFS itself."""
    count = 4**m
    steps = [-1] * count
    queue = deque(starts)
    for z in starts:
        steps[z] = 0
    while queue:
        u = queue.popleft()
        free = {0, 1, 2, 3}
        place = 1
        while place < count and free:
            x = (u // place) % 4
            if x in free:
                free.remove(x)
                for y in free:
                    v = u + (y-x) * place
                    if steps[v] == -1:
                        steps[v] = steps[u]+1
                        queue.append(v)
            place *= 4
    assert min(steps) == 0
    return steps


def encode(pegs):
    return sum(x * 4**i for i, x in enumerate(pegs))


def endpoint_check():
    dist = four_bfs([0], 9)
    centers = [encode([x]*6 + [5-x]*3) for x in (2, 3)]
    near = four_bfs(centers, 9)
    ends = [encode(z) for z in product((2, 3), repeat=9)]
    opt = min(dist[z] for z in ends)
    assert opt == alpha(4, 10) - 1
    for z in ends:
        assert min(dist[z]-opt, 3) == min(near[z], 3)
    example = encode([2]*7 + [3]*2)
    assert dist[example]-opt <= 4 < near[example]
    print("4 pegs, 10 disks:", len(ends), "endpoints, near counts",
          sorted(Counter(dist[z]-opt for z in ends if dist[z]-opt < 3).items()))
    print("shifted endpoint: excess", dist[example]-opt, "distance", near[example])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for p, level in product(range(4, 17), repeat=2):
        local_checks(p, level)
    print("4..16 pegs, levels 4..16: local bounds OK")
    endpoint_check()
