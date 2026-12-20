"""Count all labeled four-peg corner geodesics via the midpoint theorem in four.md.

Only the five initial cases use the state graph. Optional --check uses a separate
whole-graph breadth-first search for small instances as a regression test.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import permutations
from math import isqrt, log10

A, B, C, D = range(4)
SWAP_AUX = (A, B, D, C)
LEFT = (A, C, B, D)   # A -> C
RIGHT = (C, A, B, D)  # C -> A, to be run backwards
OTHER = (B, C, D)
PATTERNS = tuple(permutations(OTHER))


def splits(n):
    """Values of t permitted by the theorem for n >= 6."""
    s = (isqrt(8*(n-1) + 1) - 1) // 2
    yield n-1-s
    if n < (s+1)*(s+2)//2:
        yield n-s


def neighbors(state):
    """Disk order in a position tuple is smallest to largest."""
    first = [len(state)] * 4
    for disk in reversed(range(len(state))):
        first[state[disk]] = disk
    for disk in first:
        for peg in range(4):
            if disk < first[peg]:
                yield state[:disk] + (peg,) + state[disk+1:]


def initial(n):
    """Enumerate the shortest evacuations for n <= 5, recording their words."""
    assert 1 <= n <= 5
    start = (A,) * (n-1)
    layer = {start: Counter({(): 1})}
    seen = set()
    while True:
        done = {v: ways for v, ways in layer.items() if A not in v and B not in v}
        if done:
            return done
        seen.update(layer)
        nxt = defaultdict(Counter)
        for state, words in layer.items():
            for v in neighbors(state):
                if v in seen:
                    continue
                active = set(v) - {A}
                extra = tuple(active) if len(active) == 1 else ()
                for w, count in words.items():
                    nxt[v][w + extra] += count
        layer = nxt


def rename(word, mapping):
    return tuple(mapping[x] for x in word)


@cache
def shuffles(word, k):
    """Count legal placements of the k large disks' moves by appended word length.

    'word' is the right half before relabeling and reversal. The all-C endpoint
    admits every remaining large move and is handled separately.
    """
    cycle = (B, D, A) if k % 2 else (D, B, A)
    limit = min(len(word), (1 << k) - 1)
    dp = Counter()
    passed = 0
    for peg in rename(reversed(word), RIGHT):
        updated = dp.copy()  # no insertion at this position
        if peg == cycle[0]:
            updated[1, passed] += 1
        for (j, extra), ways in dp.items():
            if j < limit and peg == cycle[j % 3]:
                updated[j+1, extra] += ways
        dp = updated
        passed += peg == A
    counts = Counter({passed + 1: 1})  # all insertions at the endpoint
    for (_, extra), ways in dp.items():
        counts[extra] += ways
    return counts


@cache
def halves(n):
    """Reference implementation enumerating words, only for --words."""
    if n <= 5:
        return initial(n)
    result = {}
    for t in splits(n):
        k = n-1-t
        total = Counter()
        for words in halves(t).values():  # two independent choices at one midpoint
            extra = Counter()
            for right, multiplicity in words.items():
                for length, ways in shuffles(right, k).items():
                    extra[length] += multiplicity * ways
            for left, multiplicity in words.items():
                prefix = rename(left, LEFT)
                for length, ways in extra.items():
                    total[prefix + (C,)*length] += multiplicity * ways
        mid = (C,)*t + (D,)*k
        result[mid] = total
        result[rename(mid, SWAP_AUX)] = Counter(
            {rename(w, SWAP_AUX): c for w, c in total.items()})
    return result


def attach(v, y, h, r):
    """Moment vector after adding a run of y to each forward word.

    Empty key = multiplicity, one letter = occurrences, three letters =
    cyclic prefix embeddings, four = those embeddings weighted by the
    number of copies of a specified letter before the first selection.
    The last two statistics read words backwards. h counts choices of
    run length including zero, r is their total length with multiplicity.
    """
    out = Counter({key: h * value for key, value in v.items()})
    out[y,] += r * v[()]
    for a, b, c in PATTERNS:
        if a == y:
            out[a, b, c] += r * (v[()] + v[b, c, a])
        else:
            out[y, a, b, c] += r * v[a, b, c]
    return out


def moments(words):
    total = Counter()
    for word, count in words.items():
        vec = Counter({(): count})
        for y in word:
            vec = attach(vec, y, 1, 1)
        total.update(vec)
    return total


def relabel(vec, mapping):
    return Counter({rename(key, mapping): value for key, value in vec.items()})


@cache
def compressed(n):
    """For n >= 6 at most four vectors, each using at most 22 integers."""
    if n <= 5:
        return tuple(moments(w) for w in initial(n).values())
    result = []
    for t in splits(n):
        k = n-1-t
        # (B,D,A) or (D,B,A), pulled back through RIGHT.
        pattern = (C, D, B) if k % 2 else (D, C, B)
        total = Counter()
        for v in compressed(t):
            h = v[()] + v[pattern]
            r = v[()] + v[B,] + v[(B,) + pattern]
            total.update(attach(relabel(v, LEFT), C, h, r))
        result.extend((total, relabel(total, SWAP_AUX)))
    return tuple(result)


def full_count(n):
    return sum(v[()] ** 2 for v in compressed(n))


def digits(n):
    """Exact decimal size without converting a large integer to a string."""
    d = int(log10(n)) + 1
    while n >= 10**d:
        d += 1
    while n < 10**(d-1):
        d -= 1
    return d


def full_bfs(n):
    """Independent check with no use of the midpoint or distance formulas."""
    source, goal = (A,)*n, (B,)*n
    dist = {source: 0}
    ways = Counter({source: 1})
    queue = deque([source])
    while queue:
        v = queue.popleft()
        if v == goal:
            return ways[v]
        for u in neighbors(v):
            if u not in dist:
                dist[u] = dist[v] + 1
                queue.append(u)
            if dist[u] == dist[v] + 1:
                ways[u] += ways[v]
    raise AssertionError("unreachable tower")


def orbit_bfs(n):
    """Separate evacuation BFS modulo the six permutations fixing the source.

    Encode a position in base four, with the smallest disk least significant.
    ways[i] counts paths to the ENTIRE orbit i, using the outgoing edges from
    any representative, including parallel edges in the quotient.
    """
    if not 3 <= n <= 14:
        raise ValueError("orbit BFS is provided for 3..14 disks")
    m = n - 1
    size = 4**m
    low = 4**((m+1)//2)
    perms = [(A,) + perm for perm in PATTERNS]
    tables = []
    for mapping in perms:
        table = [0]
        for code in range(1, low):
            table.append(4 * table[code//4] + mapping[code % 4])
        tables.append(table)
    orbit = array("I", [0]) * size
    orbit[0] = 1
    representatives = array("I", [0, 0])
    ways = [0, 1]
    mask = (size-1)//3
    left, right = 1, 2
    pairs = ((A, B), (A, C), (A, D), (B, C), (B, D), (C, D))
    while left < right:
        goals = {}
        for i in range(left, right):
            code = representatives[i]
            tops = []
            for peg in range(4):
                x = code ^ (peg * mask)
                positions = ~(x | (x >> 1)) & mask
                tops.append((positions & -positions) or size)
            if tops[A] == size and size in tops[1:]:
                # Split the orbit total equally among its distinct labelings.
                high, tail = divmod(code, low)
                images = {tab[high]*low + tab[tail] for tab in tables}
                assert ways[i] % len(images) == 0
                for dest in images:
                    mid = tuple((dest >> (2*j)) & 3 for j in range(m))
                    if B not in mid:
                        goals[mid] = ways[i] // len(images)
            if goals:
                continue
            for x, y in pairs:
                disk = min(tops[x], tops[y])
                if disk == size:
                    continue
                neighbor = code ^ ((x ^ y) * disk)
                j = orbit[neighbor]
                if j == 0:
                    j = len(ways)
                    high, tail = divmod(neighbor, low)
                    for tab in tables:
                        orbit[tab[high]*low + tab[tail]] = j
                    representatives.append(neighbor)
                    ways.append(0)
                if j >= right:
                    ways[j] += ways[i]
            ways[i] = 0
        if goals:
            return goals
        left, right = right, len(ways)
    raise AssertionError("unreachable midpoint")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=21)
    parser.add_argument("--check", type=int, default=0,
                        help="also run full BFS through this many disks (exponential)")
    parser.add_argument("--words", type=int, default=0,
                        help="check compressed recurrence against explicit words")
    parser.add_argument("--orbit", type=int, default=0, choices=range(15),
                        help="independent symmetry-reduced BFS, at most 14 disks")
    parser.add_argument("--last", action="store_true", help="print only the last row")
    parser.add_argument("--summary", action="store_true",
                        help="print size and residue for large counts")
    args = parser.parse_args()
    # https://oeis.org/A143807/internal, records n=1..11 accessed 2026-12-20.
    benchmark = [1, 2, 2, 22, 40, 18, 2468, 11698, 11426, 2178, 74056628]
    if args.summary:
        print("N  midpoints  decimal_digits  geodesics_mod_1000000007")
    else:
        print("N  midpoints  halves  geodesics")
    for n in range(1, args.limit+1):
        data = compressed(n)
        count = full_count(n)
        if n <= len(benchmark):
            assert count == benchmark[n-1], (n, count, benchmark[n-1])
        if n <= args.check:
            assert count == full_bfs(n), n
        if 3 <= n <= args.orbit:
            mids = orbit_bfs(n)
            assert mids == {key: vals.total() for key, vals in halves(n).items()}, n
            assert count == sum(m*m for m in mids.values()), n
        if n <= args.words:
            ref = tuple(moments(w) for w in halves(n).values())
            assert data == ref, n
        if not args.last or n == args.limit:
            if args.summary:
                print(n, len(data), digits(count), count % 1_000_000_007)
            else:
                print(n, len(data), sum(v[()] for v in data), count)
