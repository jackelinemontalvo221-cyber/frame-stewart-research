"""Endpoint counts by exact evacuation excess. Python 3.10+, standard library.

These are counts of distinct disk placements, not of move sequences.
"""
from collections import Counter, deque
from functools import cache
from itertools import product
from math import comb, factorial


def abundant(j, n):
    """For n < j+3, count labeled target words with cost 2*t-g."""
    if n == 0:
        return 1
    assert n < j+3
    result = 0
    for t in range(1, n+1):
        g = 2*t - n
        if 1 <= g <= min(t, j-3):
            choices = sum((-1)**i * comb(g-1, i) * (g+1-i)**(t-1)
                          for i in range(g))
            result += comb(j-3, g) * g * choices
    return result


def bfs(j, t, cap):
    """From an actual tower, histogram only goals avoiding pegs 1 and 2."""
    visited = bytearray(j**t)
    queue = deque([0])
    visited[0] = 1
    hist = []
    for depth in range(cap+1):
        count = 0
        for _ in range(len(queue)):
            u = queue.popleft()
            x = u
            free = set(range(j))
            unit = 1
            for _ in range(t):
                x, peg = divmod(x, j)
                if peg not in free:
                    unit *= j
                    continue
                free.remove(peg)
                if depth < cap:
                    for dest in free:
                        v = u + (dest-peg)*unit
                        if not visited[v]:
                            visited[v] = 1
                            queue.append(v)
                if not free:
                    break
                unit *= j
            if 1 in free and 2 in free:
                count += 1
        hist.append(count)
    return hist


@cache
def factors(j, n):
    if j == 3:
        return [1] + [0]*n
    if n < j+3:
        return [abundant(j, k) for k in range(n+1)]
    t = (n + j - 3)//2
    if j**t > 1_000_000:
        raise ValueError("This small reference BFS would exceed one million boards.")
    return bfs(j, t, n)


def coefficients(p, n):
    a = [1] + [0]*n
    for j in range(3, p+1):
        f = factors(j, n)
        a = [sum(f[k] * a[i-k] for k in range(i+1)) for i in range(n+1)]
    return a


def check():
    for j in range(3, 9):
        n = j+2
        t = min(j-1, 6)
        cap = min(n, 2*t - (j-3)+1)
        assert j**t <= 1_000_000
        assert bfs(j, t, cap) == [abundant(j, k) for k in range(cap+1)]
    print("single towers: 3..8 pegs checked")
    # At p=4, N=10 the radius is 3. Verify the product directly using
    # all 2**9 possible positions of the nine smaller disks.
    from check_nearby import encode, four_bfs
    distances = four_bfs([0], 9)
    valid = [distances[encode(w)] for w in product((2, 3), repeat=9)]
    counts = Counter(d-min(valid) for d in valid)
    assert [counts[i] for i in range(3)] == [2*a for a in coefficients(4, 2)]
    for n in range(1, 8):
        begin = max(4, n-3)
        values = [coefficients(p, n)[n] for p in range(begin, begin+2*n+3)]
        for _ in range(2*n):
            values = [b-a for a, b in zip(values, values[1:])]
        assert values == [factorial(2*n)//(2**n*factorial(n))]*3
    print("polynomial leading differences: 1..7 checked")
    a = coefficients(5, 15)
    print("n four_factor five_factor normalized labeled")
    for i, value in enumerate(a):
        print(i, factors(4, 15)[i], factors(5, 15)[i], value, 6*value)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check()
