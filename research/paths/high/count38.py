"""Count five-peg shortest transfers for all 42 named midpoints at N=38.

Uses the structural results of next3.md and lower-level lemmas. Concrete
boards are bytes, smallest disk first. A half excludes the largest move.
Run with assertions enabled under Python 3.10+ from any working directory.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / d) for d in ("review", "clip", ".")]
from check_count import Events, HIDDEN, fs, search, three, weave
from check_rigidity import neighbors, search as distances
from count_five import ORDERS, Profile, insertion_sum, relabel, weave as emit
from four_count import halves


def splits(p, n):
    if p == 3:
        yield (n - 1,)
        return
    for t in range(1, n):
        if 2*fs(p, t) + fs(p-1, n-t) == fs(p, n):
            for rest in splits(p-1, n-t):
                yield (t, *rest)


def midpoint(parts):
    return bytes(peg for peg, size in enumerate(parts, 2) for _ in range(size))


def canonical(mu):
    """In successive last occurrences, the peg names must be 2,3,..."""
    return [peg for i, peg in enumerate(mu) if peg not in mu[i+1:]] == [2, 3, 4]


class Graph:
    """A whole union of paths, indexed by forward depth."""

    def __init__(self, p, n, arcs):
        source = bytes(n-1)
        self.boards = [source]
        ids = {source: 0}
        depth = [0]
        self.inc = [[]]
        self.edges = []
        self.mids = {}
        self.ways = [1]
        half = (fs(p, n) - 1)//2
        for u, s in enumerate(self.boards):
            steps = []
            for t in sorted(arcs.get(s, ())):
                disk, = [i for i, (x, y) in enumerate(zip(s, t)) if x != y]
                assert len(s) == len(t) and s[disk] not in s[:disk] and t[disk] not in s[:disk]
                if t not in ids:
                    ids[t] = len(self.boards)
                    self.boards.append(t)
                    self.inc.append([])
                    self.ways.append(0)
                    depth.append(depth[u]+1)
                v = ids[t]
                assert depth[v] == depth[u] + 1
                steps.append(v)
                self.inc[v].append(u)
                self.ways[v] += self.ways[u]
            self.edges.append(steps)
            if not steps:
                assert depth[u] == half and set(s) == set(range(2, p))
                self.mids[s] = u
        assert self.mids and len(ids) == len(arcs) + len(self.mids)

    def renumber(self, order):
        names = bytes.maketrans(bytes(range(len(order))), bytes(order))
        return [s.translate(names) for s in self.boards]

    def events(self, end):
        """Record all paths to one target. Silent nodes emit no occupancy."""
        seen = {end}
        out = Events()
        copy = [0] * len(self.boards)
        for u in range(end, 0, -1):
            if u in seen:
                seen.update(self.inc[u])
        for u in sorted(seen - {0}):
            occupied = set(self.boards[u]) - {0}
            assert occupied
            x = sum(1 << k for k in occupied) if len(occupied) <= 2 else HIDDEN
            copy[u] = out.event(x, Counter(copy[v] for v in self.inc[u]))
        out.end = {copy[end]: 1}
        out.index.clear()
        assert out.count() == self.ways[end]
        return out


def seeds(p, n):
    """Unrestricted BFS, keeping the complete DAG to all optimal midpoints."""
    goals, depth = distances(p, n)
    parents = set(goals)
    arcs = defaultdict(set)
    while parents:
        earlier = set()
        for t in parents:
            for s, _ in neighbors(t, p):
                if depth.get(s) == depth[t]-1:
                    arcs[bytes(s)].add(bytes(t))
                    earlier.add(s)
        parents = earlier
    return Graph(p, n, arcs)


@cache
def all_ends(p, n):
    """Keep every named endpoint of the smaller full transfer."""
    assert (p == 4 and 3 <= n <= 15) or (p == 5 and 4 <= n <= 13)
    if n < (6 if p == 4 else 10):
        return seeds(p, n)
    arcs = defaultdict(set)
    for parts in splits(p, n):
        g = fixed(parts)
        for order in permutations(range(2, p)):
            states = g.renumber((0, 1, *order))
            for u, row in enumerate(g.edges):
                if row:
                    arcs[states[u]].update(states[v] for v in row)
    return Graph(p, n, arcs)


def fixed(parts):
    """Concrete board graph to a single contiguous midpoint."""
    p = len(parts) + 2
    n = 1 + sum(parts)
    r = parts[0]
    arcs = defaultdict(set)
    if p == 3:
        s = bytes(r)
        for d, x, y in three(r, 0, 2, 1):
            assert s[d] == x
            t = s[:d] + bytes([y]) + s[d+1:]
            arcs[s].add(t)
            s = t
    else:
        a = all_ends(p, r)
        b = fixed(parts[1:])
        rest = tuple(range(3, p))
        prefix = [s + bytes(n-r) for s in a.renumber((0, 2, 1, *rest))]
        upper = [s + bytes([2]) for s in a.renumber((2, 0, 1, *rest))]
        lower = b.renumber((0, 1, *rest))
        for u, row in enumerate(a.edges):
            arcs[prefix[u]].update(prefix[v] for v in row)
        todo = {(u, 0) for u in a.mids.values()}
        for u, _ in todo:
            arcs[prefix[u]].add(upper[u] + lower[0])
        while todo:
            nxt = set()
            for i, j in todo:
                s = upper[i] + lower[j]
                for t in a.inc[i]:
                    arcs[s].add(upper[t] + lower[j])
                    nxt.add((t, j))
                for v in b.edges[j]:
                    if all(x == y or (x not in upper[i] and y not in upper[i])
                           for x, y in zip(lower[j], lower[v])):
                        arcs[s].add(upper[i] + lower[v])
                        nxt.add((i, v))
            todo = nxt
    g = Graph(p, n, arcs)
    assert g.mids == {midpoint(parts): len(g.boards)-1}
    if p == 4:
        assert g.ways[-1] == halves(n)[tuple(midpoint(parts))].total()
    return g


def inner_graph(b, c):
    graph = fixed((b, c))
    return graph.renumber((0, 1, 3, 4)), graph.edges


def raw_pairs(small, boards, edges):
    """Direct independent recurrence on the complete, uncompressed boards."""
    steps = []
    for s, row in zip(boards, edges):
        moves = []
        for v in row:
            (x, y), = [(x, y) for x, y in zip(s, boards[v]) if x != y]
            moves.append((v, x, y))
        steps.append(moves)
    total = 0
    for order in permutations((1, 3, 4)):
        upper = small.renumber((2, 0, *order))
        # The pivot disk is on peg 2, which is absent from every large move.
        layer = {(len(upper)-1, 0): 1}
        done = (0, len(boards)-1)
        while done not in layer:
            assert layer
            nxt = defaultdict(int)
            for (i, j), weight in layer.items():
                for t in small.inc[i]:
                    nxt[t, j] += weight
                for v, x, y in steps[j]:
                    if x not in upper[i] and y not in upper[i]:
                        nxt[i, v] += weight
            layer = nxt
        assert len(layer) == 1
        total += layer[done]
    return total * small.ways[-1]


def four_suffixes(b, c):
    """Supply the fixed four-peg graph to the alternative suffix recursion."""
    boards, steps = inner_graph(b, c)
    edges, occupied, ways = {}, {}, {}
    for u in range(len(boards)-1, -1, -1):
        board = boards[u]
        edges[u] = []
        for v in steps[u]:
            (x, y), = [(x, y) for x, y in zip(board, boards[v]) if x != y]
            edges[u].append((v, (1 << x) | (1 << y)))
        occupied[u] = sum(1 << z for z in set(board) if z)
        ways[u] = sum(ways[v] for v, _ in edges[u]) or 1
    return edges, occupied, ways


def word_graph(words):
    p = Profile()
    start = Counter()
    for word, count in words.items():
        suffix = {0: count}
        for x in reversed(word):
            suffix = dict(p.prepend(x, suffix))
        start.update(suffix)
    p.start = tuple(start.items())
    p.index.clear()
    return p, p.reverse()


@cache
def profiles(n):
    """One pair of forward/backward word graphs for each canonical midpoint.

    Use only BFS seed words, exact four-peg graphs and the suffix approach
    of count_five.py. This does not use any larger five-peg board graph.
    """
    if n < 10:
        return [word_graph(w) for mu, w in search(5, n)[1].items() if canonical(mu)]
    result = []
    for a, b, c in splits(5, n):
        lower = four_suffixes(b, c)
        parent = Profile()
        start = Counter()
        for left, right in profiles(a):
            for order in ORDERS:
                suffix = emit(right, relabel((2, 0, *order)), lower, parent)
                start.update(parent.attach(left, relabel((0, 2, *order)), suffix))
        parent.start = tuple(start.items())
        parent.index.clear()
        backward = parent.reverse()
        result.append((backward.reverse(), backward))
    return result


def suffix_count(a, b, c):
    lower = four_suffixes(b, c)
    total = 0
    for left, right in profiles(a):
        for order in ORDERS:
            f = insertion_sum(right, relabel((2, 0, *order)), lower)
            total += left.total() * sum(w * f(i, 0) for i, w in right.start)
            f.cache_clear()
    return total


def verified_small():
    for n in range(4, 10):
        graph = all_ends(5, n)
        depth, endpoints = search(5, n)
        assert 2 * depth + 1 == fs(5, n)
        assert {bytes(mu) for mu in endpoints} == graph.mids.keys()
        for mu, dest in graph.mids.items():
            assert graph.events(dest).words() == endpoints[tuple(mu)]
        assert sum(canonical(mu) for mu in graph.mids) * 6 == len(graph.mids)
    for n in range(10, 14):
        graph = all_ends(5, n)
        assert len(graph.mids) == 6 * len(list(splits(5, n)))
        for a, b, c in splits(5, n):
            small = all_ends(5, a)
            inner = inner_graph(b, c)
            count = sum(weave(small.events(i), *inner, True).count()
                        for mu, i in small.mids.items() if canonical(mu))
            assert count == graph.ways[graph.mids[midpoint((a, b, c))]]
            if n == 10:
                assert count == 45


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    classes = sorted(splits(5, 38), key=lambda s: (s[2], s[0]))
    assert suffix_count(20, 10, 4) == 1292163419161002960
    alternate = {parts: suffix_count(*parts) for parts in classes}
    profiles.cache_clear()
    verified_small()
    print("a b c halves_per_midpoint labeled_geodesics")
    totals = []
    for a, b, c in classes:
        inner = inner_graph(b, c)
        total = 0
        for parts in splits(5, a):
            small = fixed(parts)
            # Check that a full sweep over the smaller midpoint classes
            # recovers this particular intermediate half count.
            old = all_ends(5, parts[0])
            lower = inner_graph(*parts[1:])
            count = sum(weave(old.events(i), *lower, True).count()
                        for mu, i in old.mids.items() if canonical(mu))
            assert count == small.ways[-1]
            if a == 20:
                assert count == 2046330
            events = small.events(len(small.boards)-1)
            contribution = weave(events, *inner, True).count()
            assert contribution == raw_pairs(small, *inner)
            total += contribution
        assert total == alternate[a, b, c]
        totals.append(total)
        print(a, b, c, total, 6 * total**2, flush=True)
    assert len(totals) == 7 and fs(5, 38) == 447
    print("all halves", 6 * sum(totals))
    print("all geodesics", 6 * sum(x*x for x in totals))


if __name__ == "__main__":
    main()
