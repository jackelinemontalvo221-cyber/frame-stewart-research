"""Independent finite checks for the column-pair order and deficit estimates.

Run with Python 3.10+ and no extra packages. The numerical checks neither
import the Lean proof nor use a table of distances obtained from it.
"""

from collections import deque
from functools import cache
from itertools import combinations, product
from math import comb


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


@cache
def cap(t, p):
    return sum((1 << a) * comb(p + a, a + 2) for a in range(t))


def pairs(p):
    return tuple((1 << a) | (1 << b) for a, b in combinations(range(p), 2))


def next_moves(p, board):
    """Legal moves on an actual board, disk zero smallest. Pegs are one-hot."""
    free = (1 << p) - 1
    for disk, x in enumerate(board):
        if x & free:
            free ^= x
            choices = free
            while choices:
                y = choices & -choices
                choices ^= y
                yield disk, x | y, board[:disk] + (y,) + board[disk + 1:]
            if not free:
                break


def boards(p, length):
    """Exhaustive check of all disk identities and start boards through length."""
    arbitrary, tower = {(): 0}, {(): 0}

    def visit(board, source, inactive, word):
        if not inactive:
            arbitrary[word] = max(arbitrary.get(word, 0), len(board))
            if source:
                check(tower.setdefault(word, len(board)) == len(board), board, word)
        if len(word) == length:
            return
        for disk, letter, after in next_moves(p, board):
            waiting = inactive & ~(1 << disk)
            if waiting.bit_count() + len(word) + 1 <= length:
                visit(after, source, waiting, word + (letter,))

    for n in range(1, length + 1):
        for board in product(tuple(1 << x for x in range(p)), repeat=n):
            visit(board, all(x == 1 for x in board), (1 << n) - 1, ())
    return arbitrary, tower


def project(x, word):
    """Remove the deterministic trajectory of a smallest disk starting at x."""
    result = []
    for letter in word:
        if x & letter:
            x ^= letter
        else:
            result.append(letter)
    return tuple(result)


def direct_deletions(word):
    for i in range(len(word)):
        yield word[:i] + word[i + 1:]


@cache
def once(word):
    """Judge a sequence with one distinct moving disk per letter."""
    aggregate = 0
    for i, letter in enumerate(word):
        right = 0
        for later in word[i + 1:]:
            right |= later
        x = letter & -letter
        y = x ^ letter
        if ((not x & aggregate and not y & right)
                or (not y & aggregate and not x & right)):
            return once(word[:i] + word[i + 1:])
        aggregate |= letter
    return not word


@cache
def longest_once(word):
    if once(word):
        return len(word)
    return max(map(longest_once, direct_deletions(word)))


def stars(word):
    """Count distinct edges at peg 1, which is our tower source."""
    return len({e for e in word if e & 1})


def exhaustive(p, length, board_bound, depth):
    real, towers = boards(p, board_bound)
    alphabet = pairs(p)
    c = len(alphabet)
    levels = range(1, depth + 1)
    checked = tower_count = 0

    @cache
    def ranks(word):
        if not word:
            return 0, 0
        best = tower = -1
        for i in range(p):
            child = project(1 << i, word)
            if len(child) == len(word):
                continue
            arbitrary, exact = ranks(child)
            best = max(best, 1 + arbitrary)
            if not i and exact >= 0:
                tower = 1 + exact
        return best, tower

    @cache
    def limits(word):
        rank = ranks(word)[0]
        current = tuple((rank << t) - len(word) for t in levels)
        for child in direct_deletions(word):
            current = tuple(map(max, current, limits(child)))
        return current

    @cache
    def cost(word, count):
        if count == 1 or not word:
            return c * count - longest_once(word)
        return min(c - longest_once(word[:i + 1]) + cost(word[i:], count - 1)
                   for i in range(len(word)))

    def tower_cost(word, r):
        if not word:
            return r * (p - 1)
        best = r * (p - 1) - stars(word)
        for q in range(r - 1):
            for i in range(len(word)):
                best = min(best, (q + 1) * (p - 1) - stars(word[:i + 1])
                           + cost(word[i:], r - q - 1))
        return best

    for m in range(length + 1):
        for word in product(alphabet, repeat=m):
            checked += 1
            a, b = ranks(word)
            if m <= board_bound:
                check(a == real.get(word, -1), "board", word, a)
                check(b == towers.get(word, -1), "tower board", word, b)
            tower_count += int(b >= 0)
            exact = limits(word)
            check(exact[0] == longest_once(word), "base", word)
            check(once(word) == (m == a), "peeling", word)
            for t in levels:
                r = 1 << (t - 1)
                d = cap(t, p) - exact[t - 1]
                if t > 1 and word:
                    best = max(limits(word[:i + 1])[t - 2] + limits(word[i:])[t - 2]
                               for i in range(m))
                    check(d >= 2 * cap(t - 1, p) - best, "cut", word, t)
                check(cost(word, r) <= d, "partial orders", word, t, d)
                check(r * (c - len(set(word))) <= d, "unused", word, t)
                if b >= 0:
                    eta = m + cap(t, p) - cap(t, p - 1) - (b << t)
                    check(tower_cost(word, r) <= eta, "tower order", word, t, b, eta)
                    loss = p - 1 - stars(word) + (r - 1) * min(c - len(set(word)), p - 1)
                    check(loss <= eta, "unused on tower", word, t, b, eta)
    print(f"p={p} through length {length}, weights 2..{1 << depth}: "
          f"{checked} words, {tower_count} from tower; board check through {board_bound}.")
    for func in (ranks, limits, cost, once, longest_once):
        func.cache_clear()


def evacuations(p, n, extra):
    """All evacuations for a specified source, destination, and excess bound.

    Work on n-1 disks and append the largest step. Construct exact remaining
    distances by multisource BFS, then enumerate all walks within budget.
    """
    start = (1,) * (n - 1)
    final = product(tuple(1 << i for i in range(2, p)), repeat=n - 1)
    remaining = {v: 0 for v in final}
    queue = deque(remaining)
    while queue:
        board = queue.popleft()
        for _, _, nxt in next_moves(p, board):
            if nxt not in remaining:
                remaining[nxt] = remaining[board] + 1
                queue.append(nxt)
    opt = remaining[start]

    def visit(board, path):
        if remaining[board] == 0:
            yield len(path) - opt, path + ((n - 1, 3),)
        for d, letter, nxt in next_moves(p, board):
            if len(path) + 1 + remaining[nxt] <= opt + extra:
                yield from visit(nxt, path + ((d, letter),))

    yield from visit(start, ())


def near_optima(p, n, t, extra):
    """Check actual moves and every disk deletion on four-peg first halves."""
    counts = [0] * (extra + 1)
    lam = 1 << t
    r = lam // 2
    c = comb(p, 2)
    check(t == 2 and extra < p - 1, "only the no-hidden-block case here")
    masks = tuple(mask for mask in range(1 << n))
    for excess, path in evacuations(p, n, extra):
        counts[excess] += 1
        check(len(path) + cap(t, p) - cap(t, p - 1) - lam * n == excess, n, path)
        used = [set() for _ in range(n)]
        moves = [0] * n
        for d, letter in path:
            used[d].add(letter)
            moves[d] += 1
        check(all(moves), n, path)
        for mask in masks:
            cost = excess
            edges = set()
            for disk in range(n):
                if mask >> disk & 1:
                    cost += lam - moves[disk]
                else:
                    edges.update(used[disk])
            missing = p - 1 - stars(edges) + (r - 1) * min(c - len(edges), p - 1)
            check(cost >= missing, "projection", path, mask, cost, missing)
        # Delete every disk with at least lam moves. Look explicitly for the
        # star followed by a realizable sequence, even when one move is shared.
        residual = tuple(e for disk, e in path if moves[disk] < lam)
        budget = excess - sum(max(0, x - lam) for x in moves)
        found = False
        for i in range(len(residual)):
            need = p - 1 - stars(residual[:i + 1])
            if need <= budget:
                size = c + need - budget
                if any(once(seq) for seq in combinations(residual[i:], size)):
                    found = True
                    break
        check(found, "low count order", n, path, residual)
    print(f"p={p}, n={n}: first-half path counts by excess 0..{extra} = {counts}, "
          f"all {len(masks)} projections per path.")


if __name__ == "__main__":
    exhaustive(3, 8, 5, 4)
    exhaustive(4, 6, 4, 3)
    near_optima(4, 6, 2, 2)
    near_optima(4, 7, 2, 2)
