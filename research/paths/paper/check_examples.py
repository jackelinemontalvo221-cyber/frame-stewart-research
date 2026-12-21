"""Check the examples in shortest-paths-zh.tex (Python 3.10+, standard library).

For four pegs, replay the actual moves and compare lengths with an exhaustive
graph search and with the Frame--Stewart recurrence. For five pegs, enumerate
the integer solutions of the midpoint theorem, independently checking each
group cost against the recurrence. No five-peg state graph is searched.
"""

from collections import deque
from functools import cache
from itertools import permutations, product
from math import comb

PEGS = "STAB"
Move = tuple[int, str, str]  # one-based disk, source, target


def check(condition: bool, detail: object) -> None:
    if not condition:
        raise AssertionError(detail)


@cache
def fs(p: int, n: int) -> int:
    if p == 3:
        return 2**n - 1
    if n == 0:
        return 0
    return min(2 * fs(p, k) + fs(p - 1, n - k) for k in range(n))


def graph_distance(n: int) -> int:
    """Four labeled pegs. State characters list pegs from smallest disk up."""
    start, goal = "S" * n, "T" * n
    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        state, distance = queue.popleft()
        if state == goal:
            return distance
        # Each peg's first occurrence is its top disk. n denotes an empty peg.
        tops = {peg: state.index(peg) if peg in state else n for peg in PEGS}
        for x in tops.values():
            for target, y in tops.items():
                if x < y:
                    child = state[:x] + target + state[x + 1:]
                    if child not in seen:
                        seen.add(child)
                        queue.append((child, distance + 1))
    raise AssertionError("unreachable target")


def tower(first: int, size: int, src: str, dst: str, spare: str) -> list[Move]:
    """Park the smaller disks separately, move the bottom, then restack."""
    check(1 <= size <= len(spare) + 1, (first, size, spare))
    park = [(first + i, src, spare[i]) for i in range(size - 1)]
    return park + [(first + size - 1, src, dst)] + [
        (d, temp, dst) for d, _, temp in reversed(park)
    ]


def example(a: int, r: int, m: int) -> list[Move]:
    check(r + m == a - 1, (a, r, m))
    left = tower(1, r, "S", "B", "TA")
    left += tower(r + 1, m, "S", "T", "A")
    left.append((a, "S", "A"))
    left += tower(r + 1, m, "T", "A", "S")
    left += [(a + 1, "S", "T"), (1, "B", "T")]
    left += tower(2, r - 1, "B", "A", "S")
    left += [(a + 2, "S", "B"), (1, "T", "A"), (a + 1, "T", "B")]
    swap = dict(zip(PEGS, "TSAB"))
    right = [(d, swap[dst], swap[src]) for d, src, dst in reversed(left)]
    return left + [(a + 3, "S", "T")] + right


def check_delay(a: int, r: int, m: int) -> None:
    n = a + 3
    moves = example(a, r, m)
    distance = graph_distance(n)
    check(len(moves) == distance == fs(4, n), (n, len(moves), distance))
    pivot = (distance + 1) // 2
    state = ["S"] * n
    first = {}
    for step, (d, src, dst) in enumerate(moves, 1):
        detail = (n, step, d, src, dst, "".join(state))
        check(1 <= d <= n and state[d - 1] == src, detail)
        check(src != dst and dst in PEGS, detail)
        check(all(x not in (src, dst) for x in state[:d - 1]), detail)
        first.setdefault(d, step)
        if d == a + 2 and step == first[d]:
            check(state[0] == "T" and state[1:a] == ["A"] * (a - 1), detail)
        if d == n or step == pivot:
            check(d == n and step == pivot, detail)
            check("".join(state) == "A" * a + "BBS", detail)
        state[d - 1] = dst
    check(state == ["T"] * n, (n, state))
    late = first[a + 2]
    check(first[a] < late < late + 1 < pivot, (n, first))
    check(moves[late] == (1, "T", "A"), (n, late))
    left = moves[:pivot - 1]
    check(sum(d <= a for d, _, _ in left) == 4 * a - 7 == fs(4, a), n)
    check(sum(d > a for d, _, _ in left) == 3 == fs(3, 2), n)
    print(f"4 pegs, N={n}: replay = BFS = FS = {distance}, "
          f"H3 at step {late}, disk 1 settles at {late + 1}")


def check_midpoints() -> None:
    # Level seven. For j = 5, 4, 3 the admissible sizes are s_j(6)..s_j(7).
    pegs = (5, 4, 3)
    ranges = [range(comb(j + 3, j - 2), comb(j + 4, j - 2) + 1) for j in pegs]
    counts = {}
    for n in range(84, 121):
        lengths = {u for u in product(*ranges) if sum(u) == n - 1}
        # Enumerate every nonnegative triple independently of the size bounds.
        tight = {
            (a, b, n - 1 - a - b)
            for a in range(n) for b in range(n - a)
            if 2 * (fs(5, a) + fs(4, b) + fs(3, n - 1 - a - b)) + 1 == fs(5, n)
        }
        check(lengths == tight, (n, lengths ^ tight))
        boards = {x * a + y * b + z * c + "S"
                  for a, b, c in lengths for x, y, z in permutations("ABC")}
        counts[n] = len(boards)
        check(counts[n] == 6 * len(lengths), n)
        if n == 98:
            expected = {(97 - b - c, b, c) for b in range(21, 29) for c in (6, 7)}
            check(lengths == expected and counts[n] == 96 and fs(5, n) == 4607, n)
        if n == 120:
            check(lengths == {(84, 28, 7)} and counts[n] == 6 and fs(5, n) == 7423, n)
        if n in (98, 120):
            print(f"5 pegs, N={n}: FS = {fs(5, n)}, "
                  f"{len(lengths)} size triples, {counts[n]} labeled midpoints")
    peak = max(counts.values())
    interval = [n for n, count in counts.items() if count == peak]
    check(peak == 96 and interval == list(range(92, 113)), counts)
    print(f"5 pegs, N=84..120: maximum {peak} exactly at {interval[0]}..{interval[-1]}")


if __name__ == "__main__":
    for params in ((4, 2, 1), (5, 3, 1), (6, 3, 2)):
        check_delay(*params)
    check_midpoints()
