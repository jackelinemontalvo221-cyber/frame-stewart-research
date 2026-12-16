"""Independent checks for the path bounds in new.md. Run with python -B.

All imports from next32 are in the comparison functions. No weight rows are
evaluated here. Integer peg encodings have the smallest disk at the low end.
"""
from collections import Counter, deque
from functools import cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import sys

INF = 10**6
PEGS = range(4)
PAIRS = tuple(combinations(PEGS, 2))


def transfer(n):
    return (1 << n) - 1


def launch(n):
    return 1 << (n-1) if n else 0


def phi(n):
    return sum(1 << ((isqrt(8*i+1)-1)//2) for i in range(n))


def vac4(n):
    return phi(n+1)//2


def edges(n, state, rods=4):
    # Each unordered pair gives one legal edge unless both pegs are empty.
    tops = [n]*rods
    for d in range(n-1, -1, -1):
        pos = (state >> (d*2)) & 3
        tops[pos] = d
    for a, b in combinations(range(rods), 2):
        d = min(tops[a], tops[b])
        if d != n:
            yield d, state ^ ((a ^ b) << (2*d))


def tower(n, peg):
    return peg*((4**n-1)//3)


def small_completion():
    # Reverse from the target peg 0. Frozen disks finish at peg 3 in reverse.
    # Compute the minimum number of moves of disk 0 on the three allowed pegs.
    dist = {0: 0}
    todo = deque([0])
    while todo:
        s = todo.popleft()
        for d, z in edges(6, s, 3):
            cost = dist[s] + (d == 0)
            if cost < dist.get(z, INF):
                dist[z] = cost
                (todo.append if d == 0 else todo.appendleft)(z)
    assert len(dist) == 3**6
    count = 0
    for g in range(3):
        keep = (g, 3, 4, 5, 6, 7)
        costs = {0: 0}
        for _ in range(8):
            after = costs.copy()
            for s, c in costs.items():
                for d, z in edges(8, s):
                    after[z] = min(after.get(z, INF), c+(d == g))
            costs = after
        for s, cost in costs.items():
            if all(((s >> (2*d)) & 3 == 3) == (d not in keep) for d in range(8)):
                z = sum(((s >> (2*d)) & 3) << (2*i) for i, d in enumerate(keep))
                assert dist[z] <= cost
                count += 1
    print("Eight-disk reverse completions:", count)


def virtual(d, patterns):
    # Enumerate words with pair 01 first by independent choices among five
    # possible next pairs. Group after construction, without pattern pruning.
    size = 4**d
    adjacency = [tuple(z for _, z in edges(d, s)) for s in range(size)]
    legal = {}
    for i, pair in enumerate(PAIRS):
        a, b = sorted(set(PEGS)-set(pair))
        legal[i] = [sum(peg << (2*j) for j, peg in enumerate(pos))
                    for pos in product((a, b), repeat=d)]
    roots = [tower(d, i) for i in PEGS]

    @cache
    def row(x):
        a = [INF]*size
        a[x] = 0
        q = deque([x])
        while q:
            u = q.popleft()
            for v in adjacency[u]:
                if a[v] == INF:
                    a[v] = a[u]+1
                    q.append(v)
        return a

    for x, y in combinations(roots, 2):
        assert row(x)[y] == phi(d)

    @cache
    def prices(word):
        if not word:
            return ((0, 0),)
        prev = prices(word[:-1])
        return tuple((s, min(row(s)[z]+cost for z, cost in prev)) for s in legal[word[-1]])

    counts = Counter()
    savings = {}
    for length in sorted(set(map(sum, patterns))):
        for offsets in product(range(1, 6), repeat=length-1):
            word = [0]
            groups = [1]
            used = set(PAIRS[0])
            for h in offsets:
                i = (word[-1]+h) % 6
                word.append(i)
                used.update(PAIRS[i])
                if len(used) == 4:
                    used = set(PAIRS[i])
                    groups.append(0)
                groups[-1] += 1
            group = tuple(groups)
            if group not in patterns:
                continue
            final = prices(tuple(word))
            largest = max(min(row(t)[x]+c for x, c in final) for t in roots)
            saved = phi(d)*(len(groups)+1)-largest
            savings[group] = min(savings.get(group, INF), saved)
            counts[group] += 1
    assert set(savings) == patterns
    print(f"Virtual disks {d}: {len(patterns)} patterns, {sum(counts.values())} words")
    return savings


def saving_tables():
    three = virtual(3, {(1,), (2,)})
    assert three[(1,)] >= 2 and three[(2,)] >= 1
    patterns = {(i,) for i in range(1, 7)}
    patterns.update(product(range(1, 5), repeat=2))
    patterns.update(product((1, 2), repeat=3))
    patterns.update(((2, 2, 3), (3, 2, 2)))
    six = virtual(6, patterns)
    assert [six[(i,)] for i in range(1, 7)] == [10, 7, 4, 3, 2, 1]
    assert six[2, 2] >= 12
    assert min(six[i] for i in product(range(1, 5), repeat=2)) >= 5
    assert min(six[i] for i in ((2, 2, 3), (3, 2, 2))) >= 17
    return three, six


def vac5(n):
    return max(n, 2*n-3, 4*n-21, 8*n-97, 16*n-369)


V = [vac5(i) for i in range(61)]
E = [0] + [v+1 for v in V]
W = [vac4(i) if i <= 27 else 32*i-480 for i in range(61)]
D = [0] + [2*V[i]+1 for i in range(20)]
F = [min(max(V[i], (2*V[j-1]+1 if j else 0)+V[i-j])+i-j for j in range(i+1))
     for i in range(61)]
C = [[min(F[i]+E[t]+t, V[i]+i+max(E[t], 2*t-2)) for t in range(61)]
     for i in range(61)]


def tau(i, j):
    return max(V[i], V[j], i+j-1)


def rows(n, budget):
    # Each row has two stationary heights, the moving counts at X, W,
    # and an interval of prefix costs. Keep every allowable orientation.
    for a in range(1, n+1):
        for b in range(n-a+1):
            i = n-a-b
            if V[a]+V[b]+2*F[i] > budget:
                continue
            for p, q in product(range(a), range(b+1)):
                if V[a]+V[b]+C[i][p]+C[i][q] > budget:
                    continue
                left = V[a]+C[i][q]
                feasible = []
                for y in range(q+1):
                    if p+y < len(D):
                        left = max(left, V[a+y]-D[p+y]+C[i][q-y])
                    right = max(V[b], W[b-y]+V[y])+C[i][p]
                    if left + right <= budget:
                        feasible.append((left, right))
                if feasible:
                    x, w = map(min, zip(*feasible))
                    yield i, a-p, b-q, p, q, x, budget-w
                    yield i, b-q, a-p, q, p, w, budget-x


def first_empty(n, budget, limit):
    # Relaxed transition. For a height change, independently minimize
    # the cost for vacating F and the cost for changing X or W.
    states = list(rows(n, budget))
    values = [x[-2] for x in states]
    for index in range(1, limit+1):
        if min(values, default=INF) == INF:
            return index
        fixed = {}
        free = {}
        rise = fall = INF
        for (i, x, w, p, q, _, _), val in zip(states, values):
            if val < INF:
                data = fixed.setdefault((x, w), {})
                data[i] = min(data.get(i, INF), val)
                free[i] = min(free.get(i, INF), val)
                rise = min(rise, val+E[p])
                fall = min(fall, val+E[q+1])

        @cache
        def carry(x, w, j):
            data = free if x is None else fixed.get((x, w), {})
            return min((v+tau(i, j) for i, v in data.items()), default=INF)

        values = []
        for j, x, w, p, q, lower, upper in states:
            c = max(lower, carry(None, None, j),
                    min(carry(x, w, j), rise+E[p+1], fall+E[q]))
            values.append(c if c <= upper else INF)
    raise ValueError(("height", n, budget, limit))


def target(k, r):
    return 16*k - 369 + 32*r - 480


def zero():
    # Includes n <= 62. Capping k at 55 only lowers available costs.
    for k in range(48, 56):
        for r in range(7):
            goal = target(k, r)
            if r == 0:
                assert 8*k-305 >= goal
                continue
            if r <= 5:
                bonus = (0, 0, 0, 7, 11, 15)[r]
                assert 8*k-284+transfer(r)+bonus >= goal
            for s in range(r+1):
                e = r-s
                if max(s, e) > 5:
                    continue
                cost = transfer(s)+transfer(e)
                assert 8*k-222+cost >= goal
                if s <= 1:
                    assert 8*k-277+(0, 0, 0, 20, 28, 32)[e]+cost >= goal
        assert 8*k-222+min(32+16, 34+15) >= target(k, 7)
        for s in (3, 4, 5):
            cap = target(k, 7)-transfer(s)-transfer(7-s)-1
            assert cap < 8*k-132
            assert first_empty(k, cap, 1) == 1
    sums = {}
    for s, e in product(range(3, 6), repeat=2):
        if s+e < 8:
            continue
        for k in range(55-s-e, 56):
            for d, extra in ((min(e-1, 3), 0), (e-2, 0), (1, launch(e-1))):
                rem = transfer(s)+transfer(e)-transfer(d)+extra
                key = (s, k+d)
                sums[key] = max(sums.get(key, 0), target(k, s+e)-1-rem)
    ends = [first_empty(n, cap, transfer(s)-4) for (s, n), cap in sums.items()]
    print("Zero covers, budgets and latest empty layer:", len(sums), max(ends))


def one():
    # A single observation i admits all splits of k-i between x and p.
    # Include each split separately and propagate its cost interval.
    for r, cost, least in ((8, 23, 23), (9, 39, 11), (10, 60, 18)):
        worst = 0
        for k in range(55-r, 56):
            cap = target(k, r)-cost-1
            if cap < 8*k-181:
                continue
            assert cap < 8*k-132
            data = [(i, V[i]+V[w], cap-V[k-w-i]-V[i]-V[w])
                    for i in range(k+1) for w in range(k+1-i)
                    if V[k-w-i]+2*(V[i]+V[w]) <= cap]
            prev = [(i, low) for i, low, _ in data]
            d = 0
            while prev:
                d += 1
                assert d+4 < least
                first = first_empty(k, cap-min(v for _, v in prev), least-d-4)
                worst = max(worst, first+3+d)
                step = {j: min(v+tau(i, j) for i, v in prev) for j, _, _ in data}
                prev = [(j, max(lo, step[j])) for j, lo, hi in data if step[j] <= hi]
        assert worst < least
        print("One cover, r and combined upper length:", r, worst)


def cap(factor):
    # Before the first segment, the minimum disk of an active group
    # of size at least two has made at least two moves.
    return max(i for i in range(1, 7) if min(i, 2)+factor*launch(i) <= 31) \
        if factor <= 30 else 0


def check_tail():
    costs = [transfer(i) for i in range(21)]
    for _ in (4, 5):
        nxt = [0]
        for m in range(1, 21):
            nxt.append(min(2*nxt[z]+costs[m-z] for z in range(m)))
        costs = nxt
    assert D == costs
    assert W == [max(i, 2*i-2, 4*i-12, 8*i-48, 16*i-160, 32*i-480)
                 for i in range(len(W))]
    assert [cap(transfer(i)) for i in range(1, 6)] == [5, 4, 3, 1, 0]
    assert [cap(launch(i)-1) for i in range(2, 7)] == [5, 4, 3, 1, 0]
    for r in (8, 9, 10):
        starts = {8: 23, 9: 11, 10: 18}[r]
        price = {8: 23, 9: 39, 10: 60}[r]
        assert min(transfer(t)+launch(r-t) for t in range(r-6, 6)) >= starts
        for h in range(1, 6):
            for j in range(cap(transfer(h))+1):
                s = r-h-j
                if not 0 <= s <= 5:
                    continue
                before = transfer(s)+j
                total = transfer(s)+phi(j)+transfer(h)*2**j
                if (s, h, j) == (5, 1, 4):
                    total = 31+13+16
                if 8*55-181+total < target(55, r):
                    assert total >= price and before >= starts


def two_cases(six):
    yield 9, (1, 1, 1, 1), 220
    for lower in product((1, 3, 5, 7), repeat=3):
        u, v, w = (a+1 if a < 7 else INF for a in lower)
        # Enumerate numbers launched in the three blocks, then compute
        # the allowed totals. Do not use the original Boolean helper.
        a, b, c = (sum(launch(d) <= limit for d in range(1, 7))
                   for limit in (u, v, w))
        allowed = set()
        for i, j, d in product(range(a+1), range(b+1), range(c+1)):
            m = i+j
            if m > 6:
                choices = [transfer(t)+launch(m-t) for t in range(6)
                           if m-t <= 6 and transfer(t) <= u]
                if not choices or min(choices) > u+v:
                    continue
            if d >= 2:
                active = max(0, m-5) if m > a else 0
                segments = launch(d)
                if active > cap(segments-1) or segments+(segments-1)*transfer(active) > w:
                    continue
            allowed.add(m+d)
        save = max(six.get((u,), 0)+six.get((w,), 0), six.get((v,), 0),
                   12 if min(u+v, v+w) <= 4 else 0)
        for r in range(10, 14):
            base = 348-16*r+save
            if r in allowed and r <= 12 and u+v+w >= vac4(r-1)+1:
                if r < 12 or v > 4:
                    yield r, lower+(7 if r == 12 and w <= 4 else 1,), base
            for e, h in product(range(1, 7), range(1, 6)):
                j = e-h
                s = r-e
                if r-h not in allowed or not 0 <= j <= cap(transfer(h)):
                    continue
                if h == 1 and (r == 13 or (r == 12 and u+v <= 8)):
                    continue
                if s <= 6:
                    cost = phi(s)
                else:
                    # Enumerate the number frozen on the middle block.
                    feasible = [transfer(s-t)+2*transfer(t) for t in range(5)
                                if t <= min(a, c) and s-t <= 5
                                and transfer(t) <= min(u, w)
                                and transfer(s-t) <= v+transfer(a-t)+transfer(c-t)]
                    if not feasible:
                        continue
                    cost = min(feasible)
                if u+v+w < cost+j:
                    continue
                tail = transfer(h)*2**j
                pat = lower+(max(a for a in (1, 4, 7) if a <= tail),)
                if r == 13:
                    if s == 7:
                        if min(u, v, w) <= 4:
                            cost = max(cost, 37)
                        if v <= 4:
                            pat = (15, lower[1], 15, 48)
                    else:
                        pat = {8: (7, 9, 7, 24), 9: (15, 25, 15, 8)}[s]
                yield r, pat, max(base, cost+phi(j)+tail+480-32*r)


def group13():
    for k in range(1, 4):
        for a, b in ((1, 7), (5, 5)):
            p = [a, 1, 1, 1, 7]
            p[k] = b
            yield tuple(p), 135
    for slots in combinations(range(4), 3):
        yield tuple(5 if i in slots else 1 for i in range(5)), 135
    for i, j in product(range(1, 4), range(4)):
        if i != j:
            p = [1]*5
            p[i], p[j] = 7, 5
            if p == [5, 7, 1, 1, 1]:
                yield tuple(p), 136
                p[2:4] = [3, 3]
            yield tuple(p), 135


def compare_large(six):
    import check_two_all
    import check_three13
    import check_three_86
    import check_three_many
    import check_three_still

    cases = Counter(two_cases(six))
    assert cases == Counter(check_two_all.cases())
    assert Counter(group13()) == Counter(check_three13.cases())
    print("Two covers (r <= 13), cases with repetitions:", cases.total())
    # Larger totals for two covers. Check the quoted minimal lengths.
    for s, t in ((8, 3), (8, 4), (9, 4)):
        mid = transfer(s-t)-2*transfer(6-t)
        assert mid == {(8, 3): 17, (8, 4): 9, (9, 4): 25}[s, t]
        for r in range(14, s+7):
            e = r-s
            for h in range(r-12, 6):
                j = e-h
                if 0 <= j <= cap(transfer(h)):
                    tail = transfer(h)*2**j
                    assert tail >= 16
                    s_cost = transfer(s-t)+2*transfer(t)
                    if s == 8:
                        assert s_cost+phi(j)+tail+480-32*r >= 134
                    assert vac4(r+6)-68+480-32*r >= 124
    for l in range(2, 7):
        for g in range(cap(launch(l)-1)+1):
            last = 1+(transfer(l)-1)*2**g
            if g and (transfer(l)-1)*launch(g) > 31:
                continue
            assert l+g <= 6
            for t in (8, 9):
                r = l+g+t
                if r < 14:
                    continue
                assert r in (14, 15) and last >= (17 if r == 14 else 33)
                pat, _, price = check_three_still.CASES["A" if r == 14 else "B"]
                for f in range(t-5, 5):
                    mid = transfer(t-f)-2*transfer(6-f)
                    actual = (transfer(f), mid, transfer(f), last, 1)
                    assert all(u >= v for u, v in zip(actual, pat))
                    assert price <= max(119+16*(14-r), 107)
    for s in (8, 9, 10):
        lengths = []
        for u in range(s-6, 5):
            for m in range(7-u):
                d = s-u-m
                left = transfer(u)
                mid = launch(d)+(launch(d)-1)*transfer(m)
                lengths.append((left, mid, left+launch(s-u)))
        assert tuple(map(min, zip(*lengths))) == {
            8: (3, 5, 23), 9: (7, 13, 31), 10: (15, 29, 47)}[s]
    for h in range(1, 4):
        suffix = transfer(h)*2**(6-h)
        assert suffix >= 32
        for saved in range(0, 11):
            cost = max(vac4(14-h), vac4(20-h)-85+saved)+suffix
            assert cost+32 >= 123+min(5, saved)
    g86, many = [], []
    for low in product((1, 3, 5, 7, 9), repeat=4):
        high = tuple(i+1 if i < 9 else INF for i in low)
        sides = [high, high[::-1]]
        halves = min(x[0]+x[1] for x in sides)
        if halves >= 11 and any(x[0] >= 7 and x[1] >= 9 for x in sides):
            many += [(low+(8,), 119), (low+(16,), 107+six.get((min(high),), 0))]
        if halves < 5 or min(sum(x[:3]) for x in sides) < 17 or sorted(high)[2] < 5:
            continue
        if any(x[0] >= 3 and x[1] >= 5 and sum(x[:2]) >= 23 for x in sides):
            g86.append((low+(32,), 128 if min(high) <= 2 or sorted(high)[1] <= 4 else 123))
    assert Counter(g86) == Counter(check_three_86.cases())
    assert Counter(many) == Counter(check_three_many.cases())
    print("Three covers, r = 13 and two tail grids:", len(list(group13())), len(g86), len(many))


def pack(lengths, table):
    # Select any family of disjoint groups of transfer indices.
    if not lengths:
        return 0
    optimum = pack(lengths[1:], table)
    for k in range(1, min(3, len(lengths))+1):
        group = lengths[:k]
        if group in table:
            optimum = max(optimum, table[group]+pack(lengths[k+1:], table))
    return optimum


def compare_short(three, six):
    import check_four_all
    import check_short_62

    counts = Counter()
    for x, y, z, w in product((1, 3, 5), *(range(1, 5),)*3):
        caps = (x+1 if x < 5 else INF,)+tuple(i if i < 4 else INF for i in (y, z, w))
        r = 10 if sum(caps) <= 12 else 11 if sum(caps[1:]) <= 6 else 12
        counts[r] += 1
        value = check_short_62.savings([min(v, 5) for v in caps], 3)
        for first in ((x, x+1) if x < 5 else (INF,)):
            assert value <= pack((first,)+caps[1:], three)
    assert counts == {10: 53, 11: 17, 12: 122}
    print("Three covers, small bins:", sum(counts.values()))
    total = 0
    for limit in (4, 6):
        for pat in product((1, 3, 5), *(range(1, limit+1),)*4):
            upper = (pat[0]+1 if pat[0] < 5 else INF,)
            upper += tuple(v if v < limit else INF for v in pat[1:])
            bound = INF
            for r in range(12, 16):
                if sum(upper) < min(phi(r-6), vac4(r-1)+1):
                    bound = min(bound, r-1)
            for i in range(5):
                a, c = sorted((sum(upper[:i]), sum(upper[i+1:])))
                for m, n, r in ((2, 16, 13), (4, 8, 13), (4, 16, 14)):
                    if a <= m and c <= n:
                        bound = min(r, bound)
            if sum(upper[2:]) <= 6:
                bound = min(bound, 14)
            # The first interval may cover two different finite lengths.
            for first in ((pat[0], pat[0]+1) if pat[0] < 5 else (INF,)):
                lengths = (first,)+upper[1:]
                safe = max(90+pack(lengths, six), 98+16*(15-bound)+pack(lengths, three))
                assert check_four_all.budget(pat, limit) <= safe
            total += 1
    print("Four covers, all coarse and fine budgets:", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"next32"))
    check_tail()
    zero()
    one()
    small_completion()
    three, six = saving_tables()
    compare_large(six)
    compare_short(three, six)
