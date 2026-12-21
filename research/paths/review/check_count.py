"""Independent checks of four.md and clip/counting.md. Python 3.10+.

Keep all peg names fixed. A half excludes the move of the largest disk.
The original four_count module is loaded only for final comparisons. The
five-peg check uses no code from count_five and compares with counts.txt.
"""
from collections import Counter, defaultdict
from functools import cache
from heapq import heappush, heappop
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def search(p, n):
    """Unquotiented BFS, then enumerate geodesics backwards to get words."""
    m = n - 1
    weights = [p ** i for i in range(m)]
    dist = bytearray([255]) * (p ** m)
    dist[0] = 0

    def pegs(u):
        return tuple((u // w) % p for w in weights)

    def neighbors(u):
        used = set()
        for w in weights:
            u, a = divmod(u, p)
            if a not in used:
                used.add(a)
                for b in range(p):
                    if b not in used:
                        yield (b - a) * w
                if len(used) == p:
                    return

    def back(u, tail):
        if not u:
            yield tail
            return
        occupied = set(pegs(u)) - {0}
        if len(occupied) <= p - 3:
            letter = next(iter(occupied)) if p == 4 else sum(1 << x for x in occupied)
            tail = (letter,) + tail
        for change in neighbors(u):
            v = u + change
            if dist[v] == dist[u] - 1:
                yield from back(v, tail)

    layer = [0]
    depth = 0
    while layer:
        mids = [u for u in layer if min(pegs(u), default=p) >= 2]
        if mids:
            return depth, {pegs(u): Counter(back(u, ())) for u in mids}
        depth += 1
        assert depth < 255
        nxt = []
        for u in layer:
            for change in neighbors(u):
                v = u + change
                if dist[v] == 255:
                    dist[v] = depth
                    nxt.append(v)
        layer = nxt
    raise AssertionError("unreachable target")


@cache
def fs(p, n):
    """Solve the defining recurrence by minimization, including ties."""
    if n < 2:
        return n
    if p == 3:
        return (1 << n) - 1
    return min(2 * fs(p, t) + fs(p - 1, n - t) for t in range(1, n))


ORDERS = tuple(permutations((1, 2, 3)))


def four_check():
    """Count individual subsequences by exact length before summing them."""
    small = {}
    for n in range(1, 11):
        depth, small[n] = search(4, n)
        assert 2 * depth + 1 == fs(4, n)

    for n, records in {
        2: {"D": "D"}, 3: {"CD": "C"},
        4: {"CCD": "B BC DC", "DCD": "B", "CDD": "C"},
        5: {"CCDD": "BC DC D", "CCCD": "B BC DC", "DCCD": "B", "CDCD": "D"},
    }.items():
        def names(s):
            return tuple("ABCD".index(x) for x in s)
        assert len(small[n]) == 2 * len(records)
        for mid, words in records.items():
            assert small[n][names(mid)] == Counter(map(names, words.split()))

    # Bound the runs by actually measuring the seeds and adding one per
    # recursive step. No infinite cycle is substituted for a finite word.
    splits = {n: [t for t in range(1, n) if 2 * fs(4, t) + fs(3, n-t) == fs(4, n)]
              for n in range(6, 121)}
    bound = {n: max(sum(a != b for a, b in zip((0,) + w, w))
                    for words in small[n].values() for w in words)
             for n in range(1, 6)}
    for n in splits:
        bound[n] = 1 + max(bound[t] for t in splits[n])
        assert all(bound[t] <= (1 << (n - 1 - t)) - 1 for t in splits[n])

    cap = max(bound.values())
    targets = {(): [()]}
    for a in (1, 2, 3):
        targets[a,] = [(a,)]
    for d in ORDERS:
        period = d * (cap // 3 + 1)
        targets[d] = [period[:j] for j in range(1, cap + 1)]
        for x in d[1:]:
            targets[(x,) + d] = [(x,) + w for w in targets[d]]
    assert len(targets) == 22
    patterns = set().union(*targets.values())

    def seed(words):
        result = Counter()
        for word, amount in words.items():
            for k in range(len(word)+1):
                for sub in combinations(word[::-1], k):
                    result[sub] += amount
        return result

    def rename(vec, order):
        return Counter({tuple(order[x] for x in word): value for word, value in vec.items()})

    def project(vec):
        return Counter({key: sum(vec[w] for w in terms) for key, terms in targets.items()})

    answers = {}
    for n in range(1, 121):
        if n <= 5:
            answers[n] = {mu: seed(words) for mu, words in small[n].items()}
        else:
            answers[n] = {}
            for t in splits[n]:
                k = n - 1 - t
                d = (2, 3, 1) if k % 2 else (3, 2, 1)
                limit = min((1 << k) - 1, bound[t])
                combined = Counter()
                for old in answers[t].values():
                    choices = old[()] + sum(old[w] for w in targets[d][:limit])
                    added = old[()] + old[1,] + sum(old[w] for w in targets[(1,) + d][:limit])
                    left = rename(old, (0, 2, 1, 3))
                    for word in patterns:
                        combined[word] += choices * left[word]
                        if word and word[0] == 2:
                            combined[word] += added * left[word[1:]]
                answers[n][(2,)*t + (3,)*k] = combined
                answers[n][(3,)*t + (2,)*k] = rename(combined, (0, 1, 3, 2))
        if n <= 10:
            assert set(small[n]) == set(answers[n])
            for mu, words in small[n].items():
                ref = seed(words)
                assert all(ref[w] == answers[n][mu][w] for w in patterns)

    # Compare only after the alternative recurrence has finished.
    sys.path.insert(0, str(ROOT))
    import four_count as orig
    for n, mids in answers.items():
        if n <= 10:
            assert orig.halves(n) == small[n]
        data = list(orig.compressed(n))
        for mu, vec in mids.items():
            projection = project(vec)
            if n <= 5:
                data.remove(projection)
            else:
                assert projection == data.pop(0), (n, mu)
        assert not data
    for n, h, g in [(6, 6, 18), (7, 76, 2468), (10, 66, 2178),
                    (11, 12236, 74056628), (12, 67722, 1617066802),
                    (13, 108362, 2937460402), (14, 62578, 1442154962),
                    (15, 9768, 47706912), (21, 287179200, 41235946456320000)]:
        vals = [v[()] for v in answers[n].values()]
        assert (sum(vals), sum(x*x for x in vals)) == (h, g)
    count = sum(vec[()] ** 2 for vec in answers[120].values())
    assert 10**9348 <= count < 10**9349 and count % 1_000_000_007 == 380_519_832
    print("four pegs, 1..120: 22 components OK, maximum run bound", cap, flush=True)


def three(n, a, b, c):
    """Full three-peg transfer. Each move names the disk and both pegs."""
    if n:
        yield from three(n - 1, a, c, b)
        yield n - 1, a, b
        yield from three(n - 1, c, b, a)


def four_graph(level):
    """Construct only the four-peg DAG ending at the required labeled midpoint.

    Boards are bytes, one peg per disk. The peg names are 0,1,3,4.
    No precomputed four-peg counts are used.
    """
    if level == 2:
        return [bytes(v) for v in [(0, 0), (3, 0), (3, 4)]], [[1], [2], []]
    old, edges = four_graph(level - 1)
    inc = [[] for _ in old]
    for u, successors in enumerate(edges):
        for v in successors:
            inc[v].append(u)
    # The large group has a single transfer on pegs 0,1,4.
    moves = list(three(level - 1, 0, 4, 1))
    lower = [bytes(level - 1)]
    for disk, x, y in moves:
        z = bytearray(lower[-1])
        assert z[disk] == x
        z[disk] = y
        lower.append(bytes(z))

    arcs = defaultdict(set)
    for x, y in [(1, 4), (4, 1)]:
        left = bytes.maketrans(bytes([0, 1, 3, 4]), bytes([0, 3, x, y]))
        right = bytes.maketrans(bytes([0, 1, 3, 4]), bytes([3, 0, x, y]))
        prefix = [s.translate(left) + bytes(level) for s in old]
        upper = [s.translate(right) + bytes([3]) for s in old]
        for u, successors in enumerate(edges):
            arcs[prefix[u]].update(prefix[v] for v in successors)
        arcs[prefix[-1]].add(upper[-1] + lower[0])
        frontier = {(len(old) - 1, 0)}
        while frontier:
            nxt = set()
            for i, j in frontier:
                s = upper[i] + lower[j]
                for k in inc[i]:
                    arcs[s].add(upper[k] + lower[j])
                    nxt.add((k, j))
                if j < len(moves) and all(a not in upper[i] for a in moves[j][1:]):
                    arcs[s].add(upper[i] + lower[j+1])
                    nxt.add((i, j+1))
            frontier = nxt
    # Reindex in breadth-first order and certify legality on every edge.
    boards = [bytes(comb(level + 1, 2) - 1)]
    ids = {boards[0]: 0}
    depths = [0]
    result = []
    for u, s in enumerate(boards):
        successors = []
        for t in sorted(arcs[s]):
            disk, = [i for i, (a, b) in enumerate(zip(s, t)) if a != b]
            assert s[disk] not in s[:disk] and t[disk] not in s[:disk]
            if t not in ids:
                ids[t] = len(boards)
                boards.append(t)
                depths.append(depths[u] + 1)
            assert depths[ids[t]] == depths[u] + 1
            successors.append(ids[t])
        result.append(successors)
    assert boards[-1] == bytes([3]) * comb(level, 2) + bytes([4]) * (level-1)
    assert 2 * depths[-1] + 1 == fs(4, comb(level + 1, 2))
    assert all(result[:-1]) and not result[-1]
    return boards, result


def insert(history, source, factor):
    for u, weight in source.items():
        history[u] = history.get(u, 0) + weight * factor


HIDDEN = 31  # Dummy join. It emits no letter and allows no insertion.


class Events:
    """Keep visible events, sparse silent joins and weighted incoming edges."""

    def __init__(self):
        self.nodes = [(0, ())]
        self.index = {}
        self.end = {}

    def event(self, label, incoming):
        key = label, tuple(sorted(incoming.items()))
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def count(self):
        ways = [1]
        for _, incoming in self.nodes[1:]:
            ways.append(sum(ways[i] * w for i, w in incoming))
        return sum(ways[i] * w for i, w in self.end.items())

    def words(self):
        def walk(i, tail):
            if i == 0:
                return Counter({tail: 1})
            x, incoming = self.nodes[i]
            result = Counter()
            for j, w in incoming:
                insert(result, walk(j, tail if x == HIDDEN else (x,) + tail), w)
            return result

        result = Counter()
        for i, w in self.end.items():
            insert(result, walk(i, ()), w)
        return result


def remap(mask, pegs):
    return sum(1 << pegs[x] for x in range(5) if mask >> x & 1)


def advance(prev, level, final):
    return weave(prev, *four_graph(level), final)


def weave(prev, boards, edges, final):
    """Propagate all histories forward. Emit no events at the final level."""
    masks = [sum(1 << k for k in set(z) if k) for z in boards]
    lower = []
    for s, successors in zip(boards, edges):
        row = []
        for v in successors:
            (a, b), = [(a, b) for a, b in zip(s, boards[v]) if a != b]
            row.append((v, (1 << a) | (1 << b)))
        lower.append(row)
    out = Events()
    for order in permutations((1, 3, 4)):
        if final:
            prefix = {0: prev.count()}
        else:
            copy = [0]
            for x, links in prev.nodes[1:]:
                incoming = {}
                for k, w in links:
                    incoming[copy[k]] = incoming.get(copy[k], 0) + w
                copy.append(out.event(remap(x, (0, 2, *order)), incoming))
            prefix = {}
            for k, w in prev.end.items():
                prefix[copy[k]] = prefix.get(copy[k], 0) + w
            # The small pivot separates the two halves. Neither side of
            # that move can be an insertion slot in any enclosing problem.
            prefix = {out.event(HIDDEN, prefix): 1}

        # Each entry holds a linear combination of last visible events.
        pending = [{} for _ in prev.nodes]
        for i, w in prev.end.items():
            insert(pending[i].setdefault(0, {}), prefix, w)
        for i in reversed(range(len(prev.nodes))):
            x, links = prev.nodes[i]
            occupied = remap(x, (2, 0, *order))
            states = pending[i]
            queue = sorted(states)
            while queue:
                j = heappop(queue)
                hist = states.pop(j)
                letter = (occupied | 4 | masks[j]) & ~1
                if not final and letter.bit_count() <= 2:
                    hist = {out.event(letter, hist): 1}
                elif not final and len(hist) > 6:
                    hist = {out.event(HIDDEN, hist): 1}
                if i == 0 and j == len(lower)-1:
                    insert(out.end, hist, 1)
                for k, w in links:
                    insert(pending[k].setdefault(j, {}), hist, w)
                for v, pair in lower[j]:
                    if not pair & occupied:
                        if v not in states:
                            states[v] = {}
                            heappush(queue, v)
                        insert(states[v], hist, 1)
    out.index.clear()
    return out


def five_check():
    rows = (ROOT / "clip" / "counts.txt").read_text(encoding="utf8").splitlines()[1:]
    assert len(rows) == 7
    series = Events()
    first = series.event(4, {0: 1})
    series.end = {series.event(12, {first: 1}): 1}
    for level, line in enumerate(rows, 2):
        n = comb(level + 2, 3)
        if level > 2:
            series = advance(series, level, level == 8)
        h = series.count()
        g = 6 * h * h
        row = [n, (fs(5, n) - 1)//2, h, g, len(str(g)), g % 1_000_000_007]
        assert row == list(map(int, line.split())), level
        if level <= 3:
            depth, mids = search(5, n)
            assert depth == row[1] and len(mids) == 6
            words = series.words()
            for a, b, c in permutations((2, 3, 4)):
                mu = (a,)*comb(level+1, 3) + (b,)*comb(level, 2) + (c,)*(level-1)
                expected = Counter({tuple(remap(x, (0, 1, a, b, c)) for x in w): cnt
                                    for w, cnt in words.items()})
                assert mids[mu] == expected
        print("five pegs", n, "all columns OK, stored events", len(series.nodes)-1,
              flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    four_check()
    five_check()
