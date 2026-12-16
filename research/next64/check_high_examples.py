"""逐步核验 high-obstruction.md 的所有取等路径。"""
from collections import Counter

A, B, Y, Z = range(4)
PEGS = {A, B, Y, Z}
SPLITS = {20: 6, 14: 5, 5: 3, 4: 4, 2: 2, 21: 6, 15: 5, 10: 4, 6: 3, 1: 1}


def three(n, a, b, c, offset):
    if n == 0:
        return []
    return (three(n - 1, a, c, b, offset)
            + [(a, b, n + offset)]
            + three(n - 1, c, b, a, offset))


def four(n, a, b, cut):
    if n == 0:
        return []
    v = next(cut[n]) if n in cut else SPLITS[n]
    c = min(PEGS - {a, b})
    d, = PEGS - {a, b, c}
    return (four(n - v, a, c, cut)
            + three(v, a, b, d, n - v)
            + four(n - v, c, b, cut))


def check(r, cut):
    k = r - 6
    moves = four(k, A, Y, cut) + three(6, A, Z, B, k)
    assert all(next(it, None) is None for it in cut.values())
    pos = [None] + [A] * r
    for a, b, j in moves:
        assert {a, b} <= PEGS and a != b and pos[j] == a
        assert not {a, b}.intersection(pos[1:j])
        pos[j] = b
    assert pos[1:] == [Y] * k + [Z] * 6
    count = Counter(j for a, b, j in moves)
    assert count[r] == 1 and max(count.values()) <= 63
    assert all({a, b} != {c, d} for (a, b, _), (c, d, _) in zip(moves, moves[1:]))
    assert moves[-1][0] in (A, B) and moves[-1][1] == Z
    last = [max(i for i, (a, b, _) in enumerate(moves) if peg in (a, b))
            for peg in (Y, Z)]
    assert last == [len(moves) - 64, len(moves) - 1]
    seen = set()
    covers = 0
    for a, b, _ in moves[:min(last) + 1]:
        seen.update([a, b])
        if seen == PEGS:
            seen = {a, b}
            covers += 1
    length = len(moves)
    return covers, length, length - 64 * r + 1344, max(count.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for t in range(4):
        data = check(26, {9: iter([5] * t + [4] * (4 - t))})
        b = 30 - 4 * t
        assert data == (b, 352 + 20 * t, 182 - 5 * b, 32 + 8 * t)
        print(26, t, data)
    for t in range(16):
        data = check(27, {3: iter([3] * t + [2] * (16 - t))})
        b = 62 - 2 * t
        assert data == (b, 384 + 2 * t, 62 - b, 32 + 2 * t)
        print(27, t, data)
