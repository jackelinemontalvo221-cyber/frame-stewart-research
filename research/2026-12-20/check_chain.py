"""Finite cross-check for the interval argument in chain.md.

No Lean code or precomputed certificate is read.  Enumerate move words on three
pegs directly from labeled boards and compute the best possible Limit values.
The chain theorem for unrestricted parameters needs the mathematical proof.
"""

from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Use Python without -O.")

# Each move letter is a two-bit mask. A word is an ordered tuple of letters.
PEGS = (1, 2, 4)
ALL = sum(PEGS)
PAIRS = (3, 5, 6)
LENGTH = 5


def words(maximum):
    for length in range(maximum + 1):
        yield from product(PAIRS, repeat=length)


def real_paths(maximum):
    """For each exact word record the most disks in any essential path."""
    best = {(): 0}

    def search(board, untouched, word):
        if not untouched:
            best[word] = max(len(board), best.get(word, 0))
        if len(word) == maximum:
            return
        remaining = maximum - len(word) - 1
        exposed = ALL
        # A disk may move exactly when both endpoints lack smaller disks.
        for i, source in enumerate(board):
            if source & exposed:
                exposed ^= source
                rest = untouched & ~(1 << i)
                if rest.bit_count() <= remaining:
                    for target in PEGS:
                        if target & exposed:
                            after = board[:i] + (target,) + board[i + 1:]
                            search(after, rest, word + (source | target,))
                if exposed.bit_count() < 2:
                    break

    for disks in range(1, maximum + 1):
        for initial in product(PEGS, repeat=disks):
            search(initial, (1 << disks) - 1, ())
    return best


@cache
def cap(t, s):
    if not t or not s:
        return 0
    return cap(t, s - 1) + 2 * cap(t - 1, s) + s - 1


@cache
def used(word):
    union = 0
    for letter in word:
        union |= letter
    return union


def project(word, start):
    """Follow one disk. For letters of size two the walk is forced."""
    peg, kept = start, []
    for pair in word:
        if pair & peg:
            peg = pair ^ peg
        else:
            kept.append(pair)
    return peg, tuple(kept)


def check(t, real):
    weight = 2**t

    def link(s):
        return cap(t + 1, s.bit_count())

    def low(s):
        return cap(t, s.bit_count())

    def price(s, budget):
        return link(s) - 2 * low(s) + budget

    @cache
    def subsequences(word):
        if not word:
            return 0
        exact = weight * real.get(word, 0) - len(word)
        return max(exact, max(subsequences(word[:i] + word[i + 1:]) for i in range(len(word))))

    @cache
    def limit(d, word):
        # On at most two pegs an initial block can move only one disk.
        # Keep just its last move, with the actual board before it as start.
        assert d.bit_count() <= 2
        if d.bit_count() == 2:
            return subsequences((d,) + word)
        return subsequences(word)

    @cache
    def data(s, left, right, word):
        assert used(word) & ~s == 0
        assert left != s and right != s and (left | right) & ~s == 0
        n = len(word)
        prefixes = [word[:i] for i in range(n + 1)]
        suffixes = [word[i:] for i in range(n + 1)]
        a = [limit(left, w) for w in prefixes]
        b = [limit(right, w[::-1]) for w in suffixes]
        assert low(left) <= min(a) <= max(a) <= low(s)
        assert low(right) <= min(b) <= max(b) <= low(s)
        pin_l = [s & ~(left | used(w)) for w in prefixes]
        pin_r = [s & ~(right | used(w)) for w in suffixes]
        gaps = [a[i] + b[i] - 1 for i in range(n + 1)]
        moves = [a[i + 1] + b[i] for i in range(n)]
        # Minimize the largest required budget over every permissible window.
        budget = min(max(gaps[i:j + 1] + moves[i:j])
                     for i in range(n + 1) if pin_l[i]
                     for j in range(i, n + 1) if pin_r[j])
        if s.bit_count() == 1:
            budget = max(0, budget)
        options = [(i, x, y, a[i], b[i]) for i in range(n + 1)
                   for x in PEGS if x & pin_l[i]
                   for y in PEGS if y & pin_r[i] and y != x]
        return budget, options

    def half(s, outer, inner, word, bound, on_left):
        # Changes to the enclosing chain's rank and cost.
        if s == outer:
            assert bound >= low(s)
            return 0, 0
        l, r = (outer, inner) if on_left else (inner, outer)
        budget = bound + low(s)
        assert data(s, l, r, word)[0] <= budget
        return 3**s.bit_count(), price(s, budget) - link(outer)

    bags = divisions = absorbed = active = idle = 0
    for word in words(LENGTH):
        for s in range(1, ALL + 1):
            if used(word) & ~s:
                continue
            proper = [x for x in range(s) if x & ~s == 0]
            for l, r in product(proper, repeat=2):
                bags += 1
                budget, options = data(s, l, r, word)
                if not word:
                    assert price(s, budget) >= max(link(l), link(r))
                divisible = False
                for i, x, y, a, b in options:
                    # For this division check the least budget that admits it.
                    at = max(budget, a + b - 1)
                    divisible |= (at == budget)
                    e, f = s ^ x, s ^ y
                    middle = e & f
                    n1, c1 = half(e, l, middle, word[:i], a, True)
                    n2, c2 = half(f, r, middle, word[i:], b, False)
                    assert n1 + n2 < 3**s.bit_count()
                    assert c1 + c2 - link(middle) <= price(s, at) - link(l) - link(r)
                    divisions += 1
                    absorbed += (not n1) + (not n2)
                if divisible:
                    continue
                # Test the least budget, hence every budget below divisibility.
                for x in PEGS:
                    y, kept = project(word, x)
                    moved = len(word) > len(kept)
                    p = weight if l & x else 0
                    q = weight if r & y else 0
                    if moved:
                        active += 1
                        g, h = weight - p, weight - q
                    else:
                        idle += 1
                        g, h = max(q - p, 0), max(p - q, 0)
                    after = budget + len(word) - len(kept) - g - h
                    assert data(s, l, r, kept)[0] <= after
                    paid = price(s, budget) - price(s, after) + len(word) - len(kept)
                    assert paid >= abs(p - q)
                    assert not moved or paid >= 2 * weight - p - q

    # Check the shared-port inequalities even for unattained combinations.
    def due(p, q, moved):
        return 2 * weight - p - q if moved else abs(p - q)

    for p, q, r in product((0, weight), repeat=3):
        for a, b in product((False, True), repeat=2):
            assert due(p, q, a) + due(q, r, b) >= due(p, r, a or b)
    print(t, bags, divisions, absorbed, active, idle)
    data.cache_clear()
    limit.cache_clear()
    subsequences.cache_clear()


def main():
    best = real_paths(LENGTH + 1)
    print("pair words:", sum(1 for _ in words(LENGTH)))
    print("essential words including optional prefix and empty word:", len(best))
    print("t bags divisions absorbed_halves active idle")
    for t in range(5):
        check(t, best)


if __name__ == "__main__":
    main()
