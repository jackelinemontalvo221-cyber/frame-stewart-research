"""Maximum early prefixes at the five-peg levels through 120.
Python 3.10+, assertions enabled. Default computation uses a four-peg BFS
only on the 5..8 small disks of the projected subproblems.
"""
from collections import defaultdict
from functools import cache
from math import comb
from pathlib import Path
import sys


@cache
def phi(p, n):
    if n <= 1:
        return n
    if p == 3:
        return (1 << n)-1
    return min(2*phi(p, j)+phi(p-1, n-j) for j in range(1, n))


def moves(s):
    """Four labeled pegs, smallest disk first."""
    n = len(s)
    top = [n]*4
    for i in range(n-1, -1, -1):
        top[s[i]] = i
    for a in range(4):
        i = top[a]
        for b in range(4):
            if i < top[b]:
                yield s[:i] + bytes([b]) + s[i+1:], (1 << a) | (1 << b)


@cache
def small_graph(v):
    """Complete shortest transfer DAG, 0 to 2, split at its pivot."""
    start = bytes(v-1)
    depth = {start: 0}
    rows = [[start]]
    h = (phi(4, v)-1)//2
    for k in range(1, h+1):
        row = []
        for s in rows[-1]:
            assert 0 in s or 2 in s
            for z, _ in moves(s):
                if z not in depth:
                    depth[z] = k
                    row.append(z)
        assert row
        rows.append(row)
    mid = [s for s in rows[-1] if 0 not in s and 2 not in s]
    assert mid
    swap = bytes.maketrans(bytes(range(4)), bytes([2, 1, 0, 3]))
    left = lambda s: s + b"\x00"
    right = lambda s: s.translate(swap) + b"\x02"
    links = defaultdict(list)
    for s in mid:
        links[left(s)].append((right(s), 5))
    kept = [mid]
    for k in range(h-1, -1, -1):
        row = set()
        for s in kept[-1]:
            for z, mask in moves(s):
                if depth.get(z) == k:
                    row.add(z)
                    links[left(z)].append((left(s), mask))
                    links[right(s)].append((right(z), (mask & 10) |
                        ((mask & 1) << 2) | ((mask & 4) >> 2)))
        kept.append(sorted(row))
    assert kept[-1] == [start]
    order = [[left(s) for s in row] for row in reversed(kept)]
    order += [[right(s) for s in row] for row in kept]
    assert len(order) == phi(4, v)+1
    assert order[0] == [bytes(v)] and order[-1] == [bytes([2])*v]
    for k, row in enumerate(order[:-1]):
        nxt = set(order[k+1])
        for s in row:
            assert links[s] and all(z in nxt and (z,mask) in set(moves(s))
                                    for z, mask in links[s])
    return order, links


def three(n, a=0, b=3, c=1):
    if n:
        yield from three(n-1, a, c, b)
        yield (1 << a) | (1 << b)
        yield from three(n-1, c, b, a)


def extend(src, dst, edge):
    """Greedy current block mask, with minimum total number of blocks."""
    for mask, k in src.items():
        tmp = mask | edge
        if tmp == 15:
            tmp = edge
        price = k + int(not mask or (mask | edge) == 15)
        dst[tmp] = min(price, dst.get(tmp, 10**9))


def part(v, w, bound=7):
    """Largest attainable prefix for budgets 0..bound at a fixed (v,w)."""
    assert 2*phi(4, v)+phi(3, w+1) == phi(4, v+w+1)
    order, links = small_graph(v)
    big = list(three(w))
    states = defaultdict(dict)
    states[bytes(v), 0][0] = 0
    best = [0]*(bound+1)
    def record(depth, row):
        for cost in row.values():
            if cost <= bound:
                best[cost] = max(best[cost], depth)
    for i, row in enumerate(order):
        for s in row:
            used = sum(1 << z for z in set(s))
            for j in range(len(big)+1):
                cur = states[s,j]
                if not cur:
                    continue
                record(i+j, cur)
                for z, mask in links[s]:
                    extend(cur, states[z,j], mask)
                if j < len(big) and not used & big[j]:
                    extend(cur, states[s,j+1], big[j])
    end = {}
    extend(states[bytes([2])*v, len(big)], end, 3)
    assert min(end.values()) == 8
    record((phi(4, v+w+1)+1)//2, end)
    for i in range(1, len(best)):
        best[i] = max(best[i], best[i-1])
    return tuple(best)


def four_table():
    ans = {}
    for n in range(10, 16):
        candidates = []
        for w in (3, 4):
            v = n-1-w
            if 6 <= v <= 9:
                candidates.append(part(v, w))
            if v == 10:
                # Its complete activation already requires at least 8 blocks.
                candidates.append(ans[10])
        ans[n] = tuple(map(max, zip(*candidates, strict=True)))
        print(f"n4={n} budgets 1..7:", *ans[n][1:])
    return ans


def compare(table):
    """Independent graph generation with the earlier count38 implementation."""
    base = Path(__file__).resolve().parent
    sys.path.insert(0, str(base.parent / "high"))
    from count38 import all_ends
    for n, expected in table.items():
        g = all_ends(4, n)
        depths = [0]*len(g.boards)
        masks = [{} for _ in g.boards]
        masks[0][0] = 0
        best = [0]*8
        for u, s in enumerate(g.boards):
            for k in masks[u].values():
                if k < 8:
                    best[k] = max(best[k], depths[u])
            for v in g.edges[u]:
                (edge,) = [(1<<a) | (1<<b) for a, b in zip(s, g.boards[v]) if a != b]
                extend(masks[u], masks[v], edge)
                depths[v] = depths[u]+1
        for i in range(1, len(best)):
            best[i] = max(best[i], best[i-1])
        assert expected == tuple(best)
    print("count38 graph comparison passed")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    table = four_table()
    if "--check" in sys.argv:
        compare(table)
    def by_v(v, budget):
        ns = [v-a-b for a in (6, 7) for b in (5, 6)
              if 15 <= v-a <= 21 and 10 <= v-a-b <= 15]
        assert set(ns) == set(range(max(10,v-13), min(15,v-11)+1))
        return max(table[n][budget] for n in ns)
    for budget in (5, 6):
        print(f"v=21..28 budget={budget}:", *(by_v(v,budget) for v in range(21,29)))
    for N in (98, 120):
        totals = []
        for v in range(21, 29):
            for w in (6, 7):
                u = N-1-v-w
                if comb(8, 3) <= u <= comb(9, 3):
                    cost = 5 + int(u > comb(8, 3))
                    totals.append(by_v(v, cost))
                    print(f"N={N} (u,v,w)=({u},{v},{w}) max_early={totals[-1]}")
        print(f"N={N} classes={len(totals)} max={max(totals)}")


if __name__ == "__main__":
    main()
