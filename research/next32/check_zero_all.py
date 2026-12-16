"""Integer verification for zero-all.md, slope 32, b=0.
Run with python -B research/next32/check_zero_all.py. No external packages.
"""

from itertools import product


def v5(t):
    return max(t, 2*t-3, 4*t-21, 8*t-97, 16*t-369)


def v4(t):
    return max(t, 2*t-2, 4*t-12, 8*t-48, 16*t-160, 32*t-480)


def split_cost():
    costs = [2**t - 1 for t in range(21)]
    for _ in (4, 5):
        a = [0]
        for t in range(1, 21):
            a.append(min(2*a[j] + costs[t-j] for j in range(t)))
        costs = a
    return costs


def two_direction_cost(i):
    # The term for a complete tower transfer is used only as a lower bound.
    def full(t):
        return 0 if t == 0 else 2*v5(t-1)+1

    return min(max(v5(i), full(i-b) + v5(b)) + b for b in range(i+1))


TOP = 60  # N <= 58. One extra index for the change of a stationary height.
V = [v5(t) for t in range(TOP+1)]
W = [v4(t) for t in range(TOP+1)]
D = split_cost()
E = [0] + [v5(t-1)+1 for t in range(1, TOP+1)]
K = [max(t, 2*t-2, E[t]) for t in range(TOP+1)]
T = [two_direction_cost(t) for t in range(TOP+1)]
C = [[min(T[i] + E[p] + p, V[i] + i + K[p])
      for p in range(TOP+1)] for i in range(TOP+1)]
TAU = [[max(i+j-1, V[i], V[j]) for j in range(TOP+1)] for i in range(TOP+1)]
INF = 10**9


def candidates(n, budget):
    """Yield (i, p_x, p_w, (a_x, a_w), prefix lower, prefix upper).
    Both orientations of the smallest stationary disk are included.
    """
    for i in range(n+1):
        for a in range(1, n-i+1):
            b = n-i-a
            if V[a] + V[b] + 2*T[i] > budget:
                continue
            for p in range(a):
                for q in range(b+1):
                    left = V[a] + C[i][q]
                    if left + V[b] + C[i][p] > budget:
                        continue
                    lo = rev_lo = INF
                    for y in range(q+1):
                        if p+y <= 20:
                            left = max(left, V[a+y]-D[p+y]+C[i][q-y])
                        right = max(V[b], W[b-y]+V[y]) + C[i][p]
                        if left + right <= budget:
                            lo = min(lo, left)
                            rev_lo = min(rev_lo, right)
                    if lo != INF:
                        yield i, p, q, (a-p, b-q), lo, budget-rev_lo
                        yield i, q, p, (b-q, a-p), rev_lo, budget-lo


def insert(table, key, value):
    if value < table.get(key, INF):
        table[key] = value


def update(rows, values, budget):
    # Three relaxations of a transition: fixed heights, X increasing,
    # W decreasing. For each key only the lowest prefix is necessary.
    fixed, up, down = {}, {}, {}
    for (i, p, q, heights, lo, hi), cost in zip(rows, values):
        if cost > budget:
            continue
        insert(fixed.setdefault(heights, {}), i, cost)
        insert(up, (i, p), cost)
        insert(down, (i, q), cost)

    best_fixed, best_up, best_down = {}, {}, {}
    next_values = []
    for j, p2, q2, heights, lo, hi in rows:
        if (heights, j) not in best_fixed:
            best_fixed[heights, j] = min(
                (cost+TAU[i][j] for i, cost in fixed.get(heights, {}).items()),
                default=INF)
        if (j, p2) not in best_up:
            best_up[j, p2] = min(
                cost+max(TAU[i][j], E[p]+E[p2+1]) for (i, p), cost in up.items())
        if (j, q2) not in best_down:
            best_down[j, q2] = min(
                cost+max(TAU[i][j], E[q+1]+E[q2]) for (i, q), cost in down.items())
        lower = max(lo, min(best_fixed[heights, j], best_up[j, p2], best_down[j, q2]))
        next_values.append(lower if lower <= hi else INF)
    return next_values


def first_empty(n, budget, count):
    rows = list(candidates(n, budget))
    values = [row[-2] for row in rows]
    for index in range(1, count+1):
        if min(values, default=INF) > budget:
            return len(rows), index
        if index < count:
            values = update(rows, values, budget)
    raise ValueError(("unresolved budget", n, budget, count))


def cases():
    bounds = {}
    for s, e in product(range(3, 6), repeat=2):
        if s+e < 8:
            continue
        for k in range(62-s-e, 56):
            goal = 31+32*(s+e)-16*(55-k)
            for d, xi in ((min(3, e-1), 0), (e-2, 0), (1, 2**(e-2))):
                budget = goal-(2**s+2**e-2)+(2**d-1)-xi-1
                key = s, k+d
                bounds[key] = max(bounds.get(key, 0), budget)
    return bounds


def check():
    for (s, n), budget in sorted(cases().items()):
        count = 2**s-5
        size, empty = first_empty(n, budget, count)
        print(f"s={s}, N={n}, cap={budget}, rows={size:5d}, "
              f"empty={empty:2d} <= {count}")


if __name__ == "__main__":
    check()
