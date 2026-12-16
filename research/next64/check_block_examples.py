"""Replay short four-peg examples and print actual greedy block lengths."""
from check_high_examples import A, B, Y, Z, PEGS, check, three, four

CASES = [
    (2, 17, 444, (6,5,5)),
    (4, 18, 402, (6,6,(3,3,3))),
    (6, 21, 248, (6,(5,4,4),(5,4,4))),
    (8, 22, 230, (6,(5,5,5),(5,5,(3,2,2)))),
    (10,23, 196, (6,(6,5,5),(4,(4,3,3),(4,3,3)))),
    (12,24, 170, (6,(6,6,(3,3,3)),(5,(4,3,3),(4,3,3)))),
    (14,24, 112, (6,(5,(4,3,3),(4,3,3)),(5,(4,3,3),(4,3,3)))),
    (16,25, 106, (6,(5,(4,4,4),(4,4,4)),(5,(4,4,4),(4,4,(2,2,2))))),
]

def expand(tree, n, cut):
    if isinstance(tree, int):
        assert tree == n
        cut.setdefault(n, []).append(n)
        return
    v, left, right = tree
    cut.setdefault(n, []).append(v)
    expand(left, n - v, cut)
    expand(right, n - v, cut)


def widths(r, cut):
    prefix = four(r - 6, A, Y, cut)
    seen = set()
    lengths = []
    start = 0
    for i, (a, b, _) in enumerate(prefix):
        seen.update((a, b))
        if seen == PEGS:
            lengths.append(i - start)
            seen = {a, b}
            start = i
    lengths.extend([len(prefix) - start, len(three(6, A, Z, B, r - 6))])
    return lengths


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for b, r, delta, tree in CASES:
        cut = {}
        expand(tree, r - 6, cut)
        data = check(r, {n: iter(values) for n, values in cut.items()})
        sizes = widths(r, {n: iter(values) for n, values in cut.items()})
        assert len(sizes) == b + 2 and sum(sizes) == data[1]
        assert data[0] == b and data[2] == delta
        print(r, data, sizes)
