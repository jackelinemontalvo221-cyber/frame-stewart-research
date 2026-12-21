"""Audit the distance differences in ../high/firstsolo.md on labeled boards.

No symmetry reduction. Disk i occupies column (board // 5**i) % 5.
"""
from collections import deque


def distances(n):
    dist = bytearray([255]) * (5 ** n)
    dist[0] = 0
    queue = deque([0])
    while queue:
        v = queue.popleft()
        tops = [n] * 5
        tmp = v
        for i in range(n):
            tmp, peg = divmod(tmp, 5)
            if tops[peg] == n:
                tops[peg] = i
        # For each two columns with distinct tops only the smaller can move.
        for b in range(1, 5):
            for a in range(b):
                i, j = tops[a], tops[b]
                if i == j:
                    continue
                w = v + ((b-a)*5**i if i < j else (a-b)*5**j)
                if dist[w] == 255:
                    dist[w] = dist[v]+1
                    queue.append(w)
    assert 255 not in dist
    return dist


def check():
    small = distances(0)
    for s, expected in enumerate((1, 2, 2, 2, 4, 5, 6, 7, 8)):
        big = distances(s+1)
        # Fix the three allowed non-target columns in advance by symmetry.
        boards = [0]
        for _ in range(s+1):
            boards = [5*v+c for v in boards for c in (1, 2, 3)]
        delta = max(big[v]-small[v % len(small)] for v in boards)
        assert delta == expected
        print(s, len(big), len(boards), delta, flush=True)
        small = big


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
