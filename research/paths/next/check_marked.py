"""Independent checks of marked weights against physical board products.

Call check_marked(t, T) on the table T of a single level t in {4,5}.
The test enumerates every physical child/parent interleaving with optional
external edge marks. It does not use the profile encoding, the contracted
four-peg suffix languages, the packed counts, or the level update.
"""
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
while not (root / "research" / "paths" / "high" / "count38.py").is_file():
    if root == root.parent:
        raise RuntimeError("Cannot find the paths research root")
    root = root.parent
sys.path.insert(0, str(root / "research" / "paths" / "high"))
from count38 import fixed


def check_pair(t, table, a, b, c, v, keys, sample):
    """Test one pair of canonical splits on the full board graphs."""
    orders = list(permutations(range(4)))
    child = fixed((a, b, c))
    parent = fixed((v, t-1))
    edges = []
    for j, row in enumerate(parent.edges):
        rec = []
        for k in row:
            (s, d), = [(x, y) for x, y in zip(parent.boards[j], parent.boards[k]) if x != y]
            rec.append((k, (1 << s) | (1 << d)))
        edges.append(rec)
    upper = [sum(1 << x for x in set(s)) for s in parent.boards]
    tests = 0
    for code in keys:
        names = orders[code]
        assert names[0] == 0
        # The long last group is represented by its short mate with
        # the target and last auxiliary peg interchanged.
        if c == t-2:
            r = code
        else:
            assert c == t-1
            r = orders.index((names[3], names[1], names[2], names[0]))
        occupancy = [sum(1 << names[x-1] for x in set(s) if x) for s in child.boards]

        @cache
        def physical(i, j, word):
            if i == 0 and not edges[j] and not word:
                return 1
            # Either graph may advance. An external edge must miss both
            # occupied sets and consume exactly one mark.
            count = sum(physical(k, j, word) for k in child.inc[i])
            count += sum(physical(i, k, word) for k, e in edges[j] if not occupancy[i] & e)
            if word and not ((occupancy[i] | upper[j]) & word[0]):
                count += physical(i, j, word[1:])
            return count

        row = table[a, b, r]
        words = sorted(row, key=lambda w: (len(w), w))
        assert words and words[0] == b""
        if sample is not None:
            words = words[:sample-1] + [words[-1]]
        for w in words:
            expected = row[w][v - t*(t-1)//2]
            actual = physical(len(occupancy)-1, 0, w[::-1])
            assert expected == actual, (t, a, b, c, v, code, w, expected, actual)
            tests += 1
        physical.cache_clear()
    return tests


def check_marked(t, table):
    """Return the number of entries independently checked at level t."""
    if t == 4:
        a, b, v = 4, 3, 6
        sample = (6, 5, 2, 8)
    elif t == 5:
        a, b, v = 10, 6, 10
        sample = (10, 6, 3, 11)
    else:
        raise ValueError("This board-product check covers levels four and five.")
    total = sum(check_pair(t, table, a, b, c, v, range(6), None) for c in (t-2, t-1))
    total += check_pair(t, table, *sample, (2, 4), 4)
    return total
