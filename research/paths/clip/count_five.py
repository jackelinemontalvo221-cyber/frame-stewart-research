"""Exact counts of labeled shortest transfers for five-peg Pascal breakpoints.

See counting.md for the recurrence. Python 3.10 or newer, no dependencies.
A half here excludes the single move of the largest disk. All graphs are
acyclic. Multiplicities and path counts are exact Python integers.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from functools import cache
from itertools import permutations
from math import comb, factorial, gcd
import sys


def size(p, level):
    return comb(level + p - 3, p - 2)


@cache
def length(p, level):
    if level == 1:
        return 0
    if p == 3:
        return 2**(level - 1) - 1
    return 2 * length(p, level - 1) + 1 + length(p - 1, level)


def relabel(names):
    """Map bit sets of pegs, with names[old] == new."""
    return [sum(1 << y for x, y in enumerate(names) if (1 << x) & mask)
            for mask in range(1 << len(names))]


def lift(state, names, p, shift=0):
    """Each component of a position is the set of disks on one peg."""
    result = [0] * p
    for x, y in enumerate(names):
        result[y] = state[x] << shift
    return tuple(result)


def place(state, peg, disks):
    return state[:peg] + (state[peg] | disks,) + state[peg+1:]


class HalfGraph:
    """Union of all shortest pre-pivot paths, all midpoint labels included."""

    def __init__(self, p, level):
        self.p = p
        self.layers = [[] for _ in range(length(p, level) + 1)]
        self.states = []
        self.indices = {}
        self.depth = []
        self.out, self.inc = [], []

    def vertex(self, depth, state):
        u = self.indices.get(state)
        if u is None:
            u = len(self.states)
            self.indices[state] = u
            self.depth.append(depth)
            self.layers[depth].append(u)
            self.states.append(state)
            self.out.append(set())
            self.inc.append(set())
        assert self.depth[u] == depth
        return u

    def edge(self, u, v, pair):
        assert self.depth[u] + 1 == self.depth[v]
        self.out[u].add((v, pair))
        self.inc[v].add((u, pair))

    def finish(self):
        self.indices.clear()
        self.out = list(map(tuple, self.out))
        self.inc = list(map(tuple, self.inc))
        weights = [0] * len(self.states)
        weights[0] = 1
        for layer in self.layers:
            for u in layer:
                for v, _ in self.out[u]:
                    weights[v] += weights[u]
        answers = [weights[i] for i in self.layers[-1]]
        assert len(set(answers)) == 1
        self.per_midpoint = answers[0]
        return self


def three(level):
    graph = HalfGraph(3, level)
    state = (2**(level-1)-1, 0, 0)
    u = graph.vertex(0, state)
    cycle = (3, 5, 6) if level % 2 else (5, 3, 6)
    for t in range(length(3, level)):
        pair = cycle[t % 3]
        i, j = (a for a in range(3) if pair & (1 << a))
        disks = state[i] | state[j]
        top = disks & -disks
        assert top
        state = tuple(part ^ top if a in (i, j) else part
                      for a, part in enumerate(state))
        v = graph.vertex(t + 1, state)
        graph.edge(u, v, pair)
        u = v
    return graph.finish()


def add_branch(graph, a, b, dest, level):
    """The upper group is transferred to dest. Old and new peg sets differ."""
    p = graph.p
    r = size(p, level-1)
    center = length(p, level-1)
    init = [0, dest] + [i for i in range(1, p) if i != dest]
    back = [dest, 0] + init[2:]
    rest = [i for i in range(p) if i != dest]
    first, old, new = map(relabel, (init, back, rest))
    high = ((1 << (size(p, level)-r))-1) << (r-1)
    prefix = [graph.vertex(a.depth[i], place(lift(z, init, p), 0, high))
              for i, z in enumerate(a.states)]
    for i, edges in enumerate(a.out):
        for v, pair in edges:
            graph.edge(prefix[i], prefix[v], first[pair])

    upper = [place(lift(z, back, p), dest, 1 << (r-1)) for z in a.states]
    lower = [lift(z, rest, p, r) for z in b.states]
    masks = [sum(1 << k for k, part in enumerate(z) if part) for z in upper]
    seen, todo = {}, deque()

    def pair(i, j):
        if (i, j) not in seen:
            state = tuple(x | y for x, y in zip(upper[i], lower[j]))
            step = 2 * center + 1 - a.depth[i] + b.depth[j]
            seen[i, j] = graph.vertex(step, state)
            todo.append((i, j))
        return seen[i, j]

    for i in a.layers[-1]:
        graph.edge(prefix[i], pair(i, 0), 1 | (1 << dest))
    while todo:
        i, j = todo.popleft()
        u = seen[i, j]
        for v, pin in a.inc[i]:
            graph.edge(u, pair(v, j), old[pin])
        for v, pin in b.out[j]:
            if not masks[i] & new[pin]:
                graph.edge(u, pair(i, v), new[pin])


@cache
def graph_for(p, level):
    if p == 3:
        return three(level)
    graph = HalfGraph(p, level)
    if level == 1:
        graph.vertex(0, (0,) * p)
    else:
        old = graph_for(p, level-1)
        new = graph_for(p-1, level)
        for dest in range(2, p):
            add_branch(graph, old, new, dest, level)
        assert len(graph.layers[-1]) == factorial(p-2)
    return graph.finish()


@cache
def four(level):
    """Four-peg graph with one prescribed midpoint, inside five pegs 0,1,3,4."""
    graph = graph_for(4, level)
    end = next(i for i in graph.layers[-1] if graph.states[i][2] & 1)
    reach, stack = {end}, [end]
    while stack:
        for u, _ in graph.inc[stack.pop()]:
            if u not in reach:
                reach.add(u)
                stack.append(u)
    rename = relabel((0, 1, 3, 4))
    edges = {u: tuple((v, rename[e]) for v, e in graph.out[u] if v in reach)
             for u in reach}
    occupied = {u: rename[sum(1 << k for k, s in enumerate(graph.states[u])
                               if s and k != 0)] for u in reach}
    ways = {}
    for layer in reversed(graph.layers):
        for x in layer:
            if x in reach:
                ways[x] = sum(ways[y] for y, _ in edges[x]) or 1
    assert ways[0] == graph.per_midpoint
    return edges, occupied, ways


def expand(transitions, table):
    """Linear combination of already constructed weighted suffixes."""
    result = Counter()
    for v, w in transitions:
        for i, c in table[v]:
            result[i] += w * c
    return result


class Profile:
    """Weighted DAG for the sequence of exposed occupied sets.

    State 0 represents the empty word. A nonzero state emits one peg set
    and then branches to smaller indices. A source vector is a tuple of
    (state, multiplicity) pairs. Silent symbols are erased algebraically.
    """

    def __init__(self):
        self.symbol = [0]
        self.edges = [()]
        self.index = {}
        self.start = ((0, 1),)

    def prepend(self, label, suffix):
        if not label:
            return tuple(suffix.items())
        scale = gcd(*suffix.values())
        arcs = tuple(sorted((u, w // scale) for u, w in suffix.items()))
        i = self.index.get((label, arcs))
        if i is None:
            i = len(self.symbol)
            self.index[label, arcs] = i
            self.symbol.append(label)
            self.edges.append(arcs)
        return ((i, scale),)

    def total(self):
        counts = [1]
        for arcs in self.edges[1:]:
            counts.append(sum(w * counts[i] for i, w in arcs))
        return sum(w * counts[i] for i, w in self.start)

    def reverse(self):
        rev = Profile()
        pending = [Counter() for _ in self.symbol]
        for i, w in self.start:
            pending[i][0] += w
        for i in range(len(self.symbol)-1, 0, -1):
            word = rev.prepend(self.symbol[i], pending[i])
            for j, w in self.edges[i]:
                for v, c in word:
                    pending[j][v] += c * w
        rev.start = tuple(pending[0].items())
        rev.index.clear()
        assert rev.total() == self.total()
        return rev

    def attach(self, prefix, rename, suffix):
        """Concatenate a relabeled prefix and a weighted suffix."""
        table = [suffix]
        for i in range(1, len(prefix.symbol)):
            tail = expand(prefix.edges[i], table)
            table.append(self.prepend(rename[prefix.symbol[i]], tail))
        return expand(prefix.start, table)


ORDERS = tuple(permutations((1, 3, 4)))


def weave(right, rename, graph, result):
    """Record the parent profile while inserting the four-peg moves."""
    edges, occupied, _ = graph

    @cache
    def visit(i, j):
        mask = rename[right.symbol[i]]
        emitted = (mask & ~1) | 4 | occupied[j]
        nxt = Counter()
        if i:
            for t, w in right.edges[i]:
                for v, c in visit(t, j):
                    nxt[v] += w * c
        elif not edges[j]:
            nxt[0] = 1
        for v, pair in edges[j]:
            if not pair & mask:
                for z, c in visit(i, v):
                    nxt[z] += c
        return result.prepend(emitted if emitted.bit_count() <= 2 else 0, nxt)

    out = Counter()
    for i, w in right.start:
        for v, c in visit(i, 0):
            out[v] += w * c
    visit.cache_clear()
    return tuple(out.items())


@cache
def profile(level):
    result = Profile()
    if level == 2:
        # Four disks. The first three moves go to pegs 2,3,4 in order.
        # Only the first two noninitial positions are exposed.
        result.start = result.prepend(4, dict(result.prepend(12, {0: 1})))
    else:
        right = profile(level-1).reverse()
        left = right.reverse()  # same series, often a smaller graph
        starts = Counter()
        for order in ORDERS:
            suffix = weave(right, relabel((2, 0, *order)), four(level), result)
            starts.update(result.attach(left, relabel((0, 2, *order)), suffix))
        result.start = tuple(starts.items())
    result.index.clear()
    return result


def insertion_sum(right, rename, graph):
    """Counts only, without producing any parent words."""
    edges, _, ways = graph

    @cache
    def solve(i, j):
        if i == 0:
            return ways[j]
        mask = rename[right.symbol[i]]
        return (sum(w * solve(t, j) for t, w in right.edges[i]) +
                sum(solve(i, v) for v, e in edges[j] if not e & mask))

    return solve


def next_count(level, right):
    total = 0
    for order in ORDERS:
        f = insertion_sum(right, relabel((2, 0, *order)), four(level))
        total += sum(w * f(i, 0) for i, w in right.start)
        f.cache_clear()
    return right.total() * total


def reachable(right, masks, edges):
    """Keep only reachable pairs of the older profile and the inner graph."""
    sets = [set() for _ in right.symbol]
    for i, _ in right.start:
        sets[i].add(0)
    for i in range(len(sets)-1, -1, -1):
        stack = list(sets[i])
        while stack:
            for j, e in edges[stack.pop()]:
                if not e & masks[i] and j not in sets[i]:
                    sets[i].add(j)
                    stack.append(j)
        for t, _ in right.edges[i]:
            sets[t].update(sets[i])
    return sets


def two_levels(level, right, previous):
    """Compute a two-level fold without expanding the intermediate series."""
    a_start = dict(right.start)
    a_in = [[] for _ in right.symbol]
    for i, links in enumerate(right.edges):
        for j, w in links:
            a_in[j].append((i, w))
    b_out, b_mask, _ = four(level-1)
    b_end, = [u for u, links in b_out.items() if not links]
    b_in = {u: [] for u in b_out}
    for u, links in b_out.items():
        for v, e in links:
            b_in[v].append((u, e))
    c_out, _, _ = four(level)

    def branch(inner, outer, masks, pairs):
        # The reverse of the intermediate half ends with its reversed prefix.
        head = relabel((0, 2, *inner))
        perm = relabel((2, 0, *outer))
        late = insertion_sum(right, [perm[v] for v in head], four(level))

        @cache
        def tail(k):
            return sum(w * late(i, k) for i, w in right.start)

        @cache
        def back(i, j, k):
            # Traverse the inner pair graph backwards, adding outer graph
            # moves in forward order. At the start of an inner path, pass
            # directly to the reversed prefix, with no extra insertion slot.
            value = a_start.get(i, 0) * tail(k) if j == 0 and i in a_start else 0
            for t, w in a_in[i]:
                if j in pairs[t]:
                    value += w * back(t, j, k)
            for v, e in b_in[j]:
                if not e & masks[i] and v in pairs[i]:
                    value += back(i, v, k)
            emitted = (masks[i] & ~1) | 4 | b_mask[j]
            if emitted.bit_count() <= 2:
                visible = perm[emitted]
                for v, e in c_out[k]:
                    if not e & visible:
                        value += back(i, j, v)
            return value

        value = back(0, b_end, 0)
        for f in (late, tail, back):
            f.cache_clear()
        return value

    total = 0
    for inner in ORDERS:
        rename = relabel((2, 0, *inner))
        masks = [rename[s] for s in right.symbol]
        pairs = reachable(right, masks, b_out)
        for outer in ORDERS:
            total += branch(inner, outer, masks, pairs)
    return previous * total


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=int, default=8, choices=range(2, 9))
    parser.add_argument("--check", action="store_true",
                        help="compare against concrete configurations and redundant recurrences")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    sys.setrecursionlimit(10000)
    print("N  half_length  halves_per_midpoint  labeled_geodesics  digits  mod_1000000007")
    counts = {}
    for l in range(2, args.level + 1):
        if l <= 6:
            counts[l] = profile(l).total()
        elif l == 7:
            counts[l] = next_count(l, profile(l-1).reverse())
        else:
            counts[l] = two_levels(l, profile(l-2).reverse(), counts[l-1])
        if args.check:
            if l <= 5:
                assert graph_for(5, l).per_midpoint == counts[l]
            if 3 <= l <= 6:
                assert next_count(l, profile(l-1).reverse()) == counts[l]
            if 4 <= l <= 7:
                assert two_levels(l, profile(l-2).reverse(), counts[l-1]) == counts[l]
        full = 6 * counts[l] ** 2
        print(size(5, l), length(5, l), counts[l], full, len(str(full)),
              full % 1_000_000_007, flush=True)


if __name__ == "__main__":
    main()
