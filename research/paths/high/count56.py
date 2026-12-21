"""All labeled five-peg midpoint counts for 10..56 disks, conditional on
the interval structure theorems. Python 3.10+, assertions enabled.
"""
from argparse import ArgumentParser
from collections import Counter
from heapq import heappop, heappush
from itertools import product
from pathlib import Path
import sys

from count38 import (ORDERS, Profile, emit, fixed, four_suffixes, fs, inner_graph,
                     profiles, raw_pairs, relabel, splits)

HERE = Path(__file__).resolve().parent
TOP = list(product(range(10, 16), (4, 5)))
MAPS = [relabel((2, 0, *order)) for order in ORDERS]


def united_four():
    """Union by real states, padding all unstarted disks onto peg 0."""
    arcs, depth, targets = {}, {b"": 0}, {}
    for b, c in TOP:
        boards, steps = inner_graph(b, c)
        states = [s.rstrip(b"\0") for s in boards]
        targets[b, c] = states[-1]
        for i, successors in enumerate(steps):
            edges = arcs.setdefault(states[i], {})
            for j in successors:
                (a, d), = [(a, d) for a, d in zip(boards[i], boards[j]) if a != d]
                assert depth.setdefault(states[j], depth[states[i]]+1) == depth[states[i]]+1
                edges[states[j]] = (1 << a) | (1 << d)
    labels = sorted(arcs, key=depth.get)
    index = {s: i for i, s in enumerate(labels)}
    graph = [[(index[t], e) for t, e in arcs[s].items()] for s in labels]
    goals = {k: index[v] for k, v in targets.items()}
    assert len(set(goals.values())) == len(TOP)
    direct = project(graph, goals, {0: 1})
    assert all(direct[key] == four_suffixes(*key)[2][0] for key in TOP)
    return graph, goals


def project(graph, goals, distribution):
    """Finish the four-peg path after the five-peg group is out of the way."""
    counts = [0] * len(graph)
    for k, v in distribution.items():
        counts[k] = v
    for i, row in enumerate(graph):
        for j, _ in row:
            counts[j] += counts[i]
    return {key: counts[v] for key, v in goals.items()}


def forward(series, rename, graph, initial):
    """Advance over the visible letters only. Do not finish the large disks."""
    pending = [{} for _ in series.symbol]
    for i, weight in series.start:
        pending[i] = {j: weight * v for j, v in initial.items()}
    for i in range(len(series.symbol)-1, 0, -1):
        active = pending[i]
        if not active:
            continue
        mask = rename[series.symbol[i]]
        queue = sorted(active)
        # At this letter allow any number of consecutive large moves
        # whose endpoints avoid the occupied set.
        while queue:
            j = heappop(queue)
            value = active[j]
            for v, e in graph[j]:
                if not e & mask:
                    if v not in active:
                        active[v] = value
                        heappush(queue, v)
                    else:
                        active[v] += value
        for k, weight in series.edges[i]:
            target = pending[k]
            for j, value in active.items():
                target[j] = target.get(j, 0) + weight * value
    return pending[0]


def extend(a, b, c, graph, goals):
    """One intermediate midpoint, with all twelve outer four-peg targets.

    Its reverse word is the reverse of the woven suffix followed by the
    reverse of the independent leading half. Keep the two factors separate.
    """
    lower = four_suffixes(b, c)
    count = 0
    paths = Counter()
    for left, right in profiles(a):
        for order in ORDERS:
            tail = Profile()
            tail.start = emit(right, relabel((2, 0, *order)), lower, tail)
            tail.index.clear()
            count += tail.total() * left.total()
            back = tail.reverse()
            head = relabel((0, 2, *order))
            for rename in MAPS:
                middle = forward(back, rename, graph, {0: 1})
                finish = forward(right, [rename[v] for v in head], graph, middle)
                paths.update(finish)
    return count, {k: count * v for k, v in project(graph, goals, paths).items()}


def table():
    graph, goals = united_four()
    answers = {}

    def record(parts, m):
        assert m > 0 and (parts not in answers or answers[parts] == m)
        answers[parts] = m

    outer = Counter()
    for a in range(10, 21):
        seeds = list(splits(5, a))
        assert len(seeds) == len(profiles(a))
        for parts, (left, right) in zip(seeds, profiles(a)):
            assert left.total() == right.total()
            record(parts, left.total())
        for b, c in product(range(6, 11), (3, 4)):
            count, more = extend(a, b, c, graph, goals)
            record((a, b, c), count)
            r = a + b + c + 1
            for (u, v), weight in more.items():
                outer[r, u, v] += weight
        print(f"completed a={a}", file=sys.stderr, flush=True)
    for parts, value in outer.items():
        record(parts, value)
    return answers


def verify(answers):
    assert len(answers) == 356
    assert set(answers) == {u for n in range(10, 57) for u in splits(5, n)}
    assert all(value > 0 for value in answers.values())
    pairs = 0
    for level, lo, hi in [(3, 10, 20), (4, 20, 35), (5, 35, 56)]:
        sums = Counter()
        for n in range(lo, hi+1):
            for a, b, c in splits(5, n):
                assert c in (level-1, level)
                m = answers[a, b, c]
                if c == level-1:
                    pairs += 1
                    assert answers[a, b, c+1] == m
                for j in range(3):
                    sums[j] += (-1)**(n-lo) * 6 * m**j
        assert not any(sums.values())
    assert pairs == 179
    old = (HERE.parent / "clip" / "counts.txt").read_text(encoding="utf8")
    for line in old.splitlines()[2:6]:
        n, _, half, total, *_ = map(int, line.split())
        parts, = splits(5, n)
        assert half == answers[parts] and total == 6 * half**2
    case = (HERE / "counts38.txt").read_text(encoding="utf8")
    for line in case.splitlines()[1:8]:
        a, b, c, m, total = map(int, line.split())
        assert answers[a, b, c] == m and total == 6 * m**2


def check_boards(answers):
    """Separate real-board evaluation through 35, with no five-peg word graph."""
    lower = {key: inner_graph(*key) for key in product(range(6, 11), (3, 4))}
    for a in range(10, 21):
        small = []
        for parts in splits(5, a):
            small.append(fixed(parts))
            assert small[-1].ways[-1] == answers[parts]
        for (b, c), graph in lower.items():
            assert sum(raw_pairs(s, *graph) for s in small) == answers[a, b, c]


def rows(answers):
    yield "N a b c halves_per_midpoint labeled_geodesics"
    for n in range(10, 57):
        for parts in sorted(splits(5, n), key=lambda x: (x[2], x[0])):
            m = answers[parts]
            yield " ".join(map(str, (n, *parts, m, 6*m*m)))
    yield "N length midpoints all_halves all_geodesics digits residue_mod_1000000007"
    for n in range(10, 57):
        values = [answers[parts] for parts in splits(5, n)]
        g = 6 * sum(m*m for m in values)
        yield " ".join(map(str, (n, fs(5, n), 6*len(values), 6*sum(values), g,
                                 len(str(g)), g % 1_000_000_007)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--read", action="store_true",
                        help="verify the saved table instead of computing it")
    parser.add_argument("--boards", action="store_true",
                        help="also check 10..35 by independent real-board evaluation")
    args = parser.parse_args()
    if args.read:
        saved = (HERE / "counts56.txt").read_text(encoding="utf8").splitlines()
        results = {}
        for line in saved[1:357]:
            n, a, b, c, m, g = map(int, line.split())
            assert n == a+b+c+1 and g == 6*m*m
            results[a, b, c] = m
    else:
        results = table()
    verify(results)
    if args.boards:
        check_boards(results)
    if args.read:
        assert list(rows(results)) == saved
        print("356 classes, 47 totals and 179 pairs OK")
        if args.boards:
            print("10..35 real-board check OK")
    else:
        print(*rows(results), sep="\n")
