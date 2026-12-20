"""Finite graph and two-ended checks. Run with Python 3.10+ and no packages."""

from functools import cache
from itertools import product
from math import comb
from random import Random

from check_order import cap, check, next_moves, pairs


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def board_search(p, length):
    """Actual boards, including all-nonempty moves and arbitrary directions."""
    results = {(): {(0, 0): 0}}

    def visit(initial, board, inactive, word):
        if not inactive:
            key = initial, sum(set(board))
            table = results.setdefault(word, {})
            table[key] = max(table.get(key, 0), len(board))
        if len(word) == length:
            return
        for d, letter, nxt in next_moves(p, board):
            wait = inactive & ~(1 << d)
            if len(word) + 1 + wait.bit_count() <= length:
                visit(initial, nxt, wait, word + (letter,))

    for n in range(1, length + 1):
        for board in product(tuple(1 << i for i in range(p)), repeat=n):
            visit(sum(set(board)), board, (1 << n) - 1, ())
    return results


def word_test(p, length, board_bound, depth):
    """All realizable start/end occupied sets on all words through length.

    The graph of used letters is the strongest graph bound at fixed endpoints.
    Every missing edge contributes either 0 or 2**t-1 to the deficit test.
    """
    full = (1 << p) - 1
    letters = pairs(p)
    inside = tuple(sum(1 << i for i, e in enumerate(letters) if e & x == e)
                   for x in range(1 << p))
    code = {e: 1 << i for i, e in enumerate(letters)}
    real = board_search(p, board_bound)
    index = range(1, depth + 1)

    @cache
    def states(word):
        if not word:
            return {(0, 0): 0}
        out = {}
        for i in range(p):
            start = current = 1 << i
            rest = []
            for e in word:
                if current & e:
                    current ^= e
                else:
                    rest.append(e)
            if len(rest) == len(word):
                continue
            for (x, y), n in states(tuple(rest)).items():
                key = x | start, y | current
                out[key] = max(out.get(key, 0), n + 1)
        return out

    @cache
    def subtracted(used, init, final):
        """Return the best right-side constants over all endpoint subsets."""
        absent = inside[full] ^ used
        best = [cap(t, p) for t in index]
        for a in subsets(full ^ init):
            for b in subsets(full ^ final):
                missing = (absent & ~(inside[a] | inside[b])).bit_count()
                for j, t in enumerate(index):
                    base = (cap(t, p) - cap(t, a.bit_count()) - cap(t, b.bit_count())
                            + cap(t, (a & b).bit_count()))
                    best[j] = min(best[j], base - ((1 << t) - 1) * missing)
        return best

    counts = cases = 0
    for size in range(length + 1):
        for word in product(letters, repeat=size):
            computed = states(word)
            if size <= board_bound:
                check(computed == real[word], "board", p, word, computed, real[word])
            counts += 1
            used = sum(code[e] for e in set(word))
            for (init, final), n in computed.items():
                cases += 1
                rhs = subtracted(used, init, final)
                check(all((n << t) <= size + rhs[j] for j, t in enumerate(index)),
                      "two-ended", p, word, init, final, n, rhs)
    print(f"p={p} through length {length}, t=1..{depth}: {counts} words, "
          f"{cases} endpoint pairs, direct boards through {board_bound}.")
    states.cache_clear()
    subtracted.cache_clear()


def split_law(p, depth):
    """Check the exact cost of every splitting pair on each labeled graph.

    Smaller induced sets occur as separate runs with smaller p.
    """
    letters = pairs(p)
    full = (1 << p) - 1
    inside = tuple(sum(1 << i for i, e in enumerate(letters) if e & x == e)
                   for x in range(1 << p))
    count = 0
    for forbidden in range(1 << len(letters)):
        f = [(forbidden & edges).bit_count() for edges in inside]
        old = [0] * (1 << p)
        for step in range(1, depth + 1):
            v = 1 << (step - 1)
            new = [cap(step, s.bit_count()) - (2 * v - 1) * f[s]
                   for s in range(1 << p)]
            for j in range(p):
                part = full ^ (1 << j)
                check(new[full] >= new[part], "monotone", p, step, forbidden)
                base = p - 1 - f[full] + f[part] + 2 * (v - 1) * f[part]
                check(new[full] - 2 * old[full] - new[part] == base >= 0,
                      "empty", p, step, forbidden)
            for i, letter in enumerate(letters):
                x = letter & -letter
                y = letter ^ x
                e, g, h = full ^ x, full ^ y, full ^ letter
                margin = (new[full] - 2 * old[full] - new[e] + old[e]
                          - new[g] + old[g] + new[h])
                allowed = 1 - ((forbidden >> i) & 1)
                check(margin == allowed + (v - 1) * (f[e] + f[g] - 2 * f[h]),
                      "split", p, step, forbidden, letter)
                count += 1
            old = new
    print(f"p={p} all graphs, t=1..{depth}: {count} split checks.")


def random_paths(trials, depth):
    """Test fixed-seed walks with larger boards and genuine graph restrictions."""
    rng = Random(20261220)
    count = 0
    for _ in range(trials):
        p = rng.randint(3, 9)
        n = rng.randint(1, 18)
        graph = {e for e in pairs(p) if rng.randrange(3)}
        init = pos = tuple(1 << rng.randrange(p) for _ in range(n))
        steps = 0
        moved = set()
        used = set()
        for _ in range(rng.randint(1, 65)):
            legal = [x for x in next_moves(p, pos) if x[1] in graph]
            if not legal:
                break
            disk, e, pos = rng.choice(legal)
            steps += 1
            used.add(e)
            moved.add(disk)
        # Delete all stationary disks. The path then has exactly len(moved) disks.
        x = sum({init[d] for d in moved})
        y = sum({pos[d] for d in moved})
        missing = sum(e not in used and bool(e & x) and bool(e & y) for e in pairs(p))
        for t in range(1, depth + 1):
            base = (cap(t, p) - cap(t, p - x.bit_count()) - cap(t, p - y.bit_count())
                    + cap(t, p - (x | y).bit_count()))
            check((len(moved) << t) + ((1 << t) - 1) * missing <= steps + base,
                  "random", p, t, init, pos, steps)
        count += 1
    print(f"p=3..9, t=1..{depth}: {count} fixed-seed projected walks.")


def tower_constants():
    for p in range(3, 15):
        for t in range(1, 15):
            delta = cap(t, p) - 2 * cap(t, p - 1) + cap(t, p - 2)
            start = comb(t + p - 3, p - 2)
            opt = sum((1 << j) * comb(j + p - 3, p - 3) for j in range(t))
            check(delta == (start << t) - opt, "tower", p, t, delta)
    print("Tower support constants for p=3..14 and t=1..14 passed.")


if __name__ == "__main__":
    tower_constants()
    for pegs in range(2, 6):
        split_law(pegs, 7)
    word_test(3, 8, 5, 6)
    word_test(4, 6, 4, 6)
    word_test(5, 4, 3, 6)
    random_paths(3000, 8)
