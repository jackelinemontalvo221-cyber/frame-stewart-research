"""Independent finite check of the cut rule in window.md (Python 3.10+).

No upstream Lean code or precomputed numerical tables are imported.  A word
is a tuple of peg masks.  Positions of letters are numbered from one, and a
gap i follows the first i letters.  The checks raise on every failed test.
"""
from functools import cache, lru_cache
from itertools import product

N = 4                         # maximum length of a request word
PEGS = (1, 2, 4)              # bit labels for three pegs
S = sum(PEGS)
PAIRS = (3, 5, 6)
WEIGHTS = (1, 2, 4, 8)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def paths():
    """Return each exact pair word (up to N+2 moves) and all active sizes."""
    table = {}

    # For a chosen pair there is only one possible mover: the smallest disk
    # on either of its pegs.  Its target is the other peg of this pair.
    def extend(board, missing, word):
        if missing == 0:
            table.setdefault(word, set()).add(len(board))
        if len(word) == N + 2 or missing.bit_count() > N + 2 - len(word):
            return
        for pair in PAIRS:
            for i, peg in enumerate(board):
                if peg & pair:
                    updated = board[:i] + (peg ^ pair,) + board[i + 1:]
                    extend(updated, missing & ~(1 << i), word + (pair,))
                    break

    # A proper boundary D contains at most two pegs.  The prefix on D
    # moves at most one distinct disk.  There are at most N more moves.
    for n in range(N + 2):
        for initial in product(PEGS, repeat=n):
            extend(initial, (1 << n) - 1, ())
    return table


@cache
def subsequences(w):
    """Only two-element masks can occur in a move-only subword."""
    if not w:
        return frozenset([()])
    first, tail = w[0], subsequences(w[1:])
    if first not in PAIRS:
        return tail
    return tail | frozenset((first,) + z for z in tail)


def make_limit_table(by_word):
    @cache
    def limit(d, w):
        # Since the initial board is free, each board and each all-active
        # size is considered for the whole path, not separately per piece.
        # For |D|=2, replace any nonempty prefix by one move (odd length)
        # or two (even).  This preserves the board and disk visits.
        prefixes = [()] if d not in PAIRS else [(), (d,), (d, d)]
        candidates = [(n, len(word))
                      for u in subsequences(w) for pre in prefixes
                      for word in (pre + u,) for n in by_word.get(word, ())]
        return tuple(max(v * n - length for n, length in candidates)
                     for v in WEIGHTS)
    return limit


def check():
    by_word = paths()
    limit = make_limit_table(by_word)

    @lru_cache(maxsize=32768)
    def fee(l, r, w, a, b):
        # In each tuple the left piece ends at gap i and the right piece
        # starts at gap j.  i=j+1 means the pieces share a letter.
        cuts = [(i, i, 1) for i in range(a, b + 1)]
        cuts += [(i, i - 1, 0) for i in range(a + 1, b + 1)]
        bills = [(limit(l, w[:i]), limit(r, w[j:][::-1]), slack)
                 for i, j, slack in cuts]
        return tuple(max(x[k] + y[k] - slack for x, y, slack in bills)
                     for k in range(len(WEIGHTS)))

    def walk(w, x):
        z, deleted, kept = x, [], []
        for i, letter in enumerate(w, 1):
            if not letter & z:
                kept.append(letter)
            elif letter in PAIRS:
                z ^= letter
                deleted.append(i)
            else:
                return None
        return z, deleted, tuple(kept)

    @cache
    def free(w):
        result = S
        for letter in w:
            result &= ~letter
        return result

    words = walks = raised = cases = shared = 0
    for n in range(N + 1):
        for w in product(range(S + 1), repeat=n):
            words += 1
            for x in PEGS:
                out = walk(w, x)
                if out is None:
                    continue
                walks += 1
                y, deleted, u = out
                size = len(deleted)
                if size:
                    for l in range(S):
                        if not (x & l):
                            old, new = limit(l, w), limit(l, u)
                            require(all(j <= i - v + size for i, j, v in
                                        zip(old, new, WEIGHTS)), (l, x, w, u))
                            raised += 1
                # Flags g,h are expressed in units of v. Without a deletion
                # they must vanish and the original window itself works.
                for a in range(n + 1):
                    for b in range(a, n + 1):
                        for g, h in product((0, 1), repeat=2):
                            if g and (not size or deleted[0] > b):
                                continue
                            if h and (not size or deleted[-1] <= a):
                                continue
                            alpha = max(a, deleted[0]) if g else a
                            beta = min(b, deleted[-1] - 1) if h else b
                            # Counts of surviving letters in original prefixes.
                            ia = alpha - sum(j <= alpha for j in deleted)
                            ib = beta - sum(j <= beta for j in deleted)
                            collision = alpha > beta
                            if collision:
                                require(g and h and size == 1 and
                                        alpha == beta + 1 and ia == ib,
                                        (w, a, b, alpha, beta))
                            require(0 <= ia <= ib <= len(u), (w, u, ia, ib))
                            for l in range(S):
                                if (g and l & x) or not (free(w[:a]) & ~l):
                                    continue
                                require(free(u[:ia]) & ~l, (w, a, l, u, ia))
                                for r in range(S):
                                    if (h and r & y) or not (free(w[b:]) & ~r):
                                        continue
                                    require(free(u[ib:]) & ~r, (w, b, r, u, ib))
                                    old = fee(l, r, w, a, b)
                                    new = fee(l, r, u, ia, ib)
                                    require(all(j <= i - (g + h) * v + size
                                                for i, j, v in zip(old, new, WEIGHTS)),
                                            (w, u, x, y, l, r, a, b, g, h, old, new))
                                    cases += 1
                                    shared += collision
    counts = words, walks, raised, cases, shared
    require(counts == (4681, 4665, 14568, 2592273, 139872), counts)
    print("request words", words, "walks", walks)
    print("one-sided projections", raised, "windows", cases, "shared deletion", shared)
    print("Each test used weights", WEIGHTS)


if __name__ == "__main__":
    check()
