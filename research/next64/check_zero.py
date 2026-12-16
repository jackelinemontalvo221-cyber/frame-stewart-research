"""Integer verification for zero.md, slope 64, b=0.
Run with python -B research/next64/check_zero.py. No external packages.
"""

from itertools import product
from functools import lru_cache


def v5(t):
    return max(t, 2*t-3, 4*t-21, 8*t-97, 16*t-369, 32*t-1249)


def v4(t):
    return max(t, 2*t-2, 4*t-12, 8*t-48, 16*t-160, 32*t-480, 64*t-1344)


def split_cost():
    costs = [2**t - 1 for t in range(93)]
    for _ in (4, 5):
        a = [0]
        for t in range(1, 93):
            a.append(min(2*a[j] + costs[t-j] for j in range(t)))
        costs = a
    return costs


def two_direction_cost(i):
    # The term for a complete tower transfer is used only as a lower bound.
    def full(t):
        return 0 if t == 0 else 2*v5(t-1)+1

    return min(max(v5(i), full(i-b) + v5(b)) + b for b in range(i+1))


TOP = 92  # N <= 91. One extra index for the change of a stationary height.
V = [v5(t) for t in range(TOP+1)]
W = [v4(t) for t in range(TOP+1)]
D = split_cost()
E = [0] + [v5(t-1)+1 for t in range(1, TOP+1)]
K = [max(t, 2*t-2, E[t]) for t in range(TOP+1)]
T = [two_direction_cost(t) for t in range(TOP+1)]
C = [[min(T[i] + E[p] + p, V[i] + i + K[p])
      for p in range(TOP+1)] for i in range(TOP+1)]


def gap(i, j):
    return max(i+j-1, min(max((2*V[h-1]+1 if h else 0)+V[i-h]+V[j-h],
                              V[i]+V[j-h], V[j]+V[i-h]) for h in range(min(i,j)+1)))


TAU = [[gap(i,j) for j in range(TOP+1)] for i in range(TOP+1)]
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
                        break
                    lo = rev_lo = INF
                    for y in range(q+1):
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
    size = len(rows)
    for index in range(1, count+1):
        if min(values, default=INF) > budget:
            return size, index
        if index < count:
            values = update(rows, values, budget)
            # A row ruled out for j observations is also impossible for j+1:
            # delete the earliest observation and retain all prefix charges.
            rows = [row for row, v in zip(rows, values) if v <= budget]
            values = [v for v in values if v <= budget]
    raise ValueError(("unresolved budget", n, budget, count))


@lru_cache(None)
def pair(a,b):
    """One X tower and one W tower. At least one may be stationary."""
    out = V[a]+V[b]+K[a]+K[b]
    for u,v in ((a,b),(b,a)):
        for p in range(u):
            if V[u]+V[v]+K[p] >= out:
                break
            left = V[u]
            for y in range(v+1):
                left = max(left,V[u+y]-D[p+y])
                right = max(V[v],W[v-y]+V[y])+K[p]
                out = min(out, max(left,V[u]+K[y])+right)
    return out


def triples(n):
    for i in range(n+1):
        for x in range(n-i+1):
            yield x, n-i-x, i


@lru_cache(None)
def low(n,kind):
    if kind == 'no-new':
        return min(V[x]+E[w]+E[i] for x,w,i in triples(n))
    if kind == 'no-y':
        return min(pair(x,w)+E[i] for x,w,i in triples(n))
    if kind == 'two-pegs':
        return min(max(pair(x,w)+V[i],pair(x,i)+V[w]) for x,w,i in triples(n))
    if kind == 'basic':
        return min(pair(x,w)+2*V[i] for x,w,i in triples(n))
    raise ValueError(kind)


@lru_cache(None)
def checkpoint(n,both):
    # No tower heights are tracked here. Replace q by y <= q.
    # For the merge term only the choice l=y is needed.
    best = INF
    for i in range(n+1):
        weak = [V[i]+t for t in K]
        for left,right in ([(C[i],C[i])] if both else [(weak,C[i]),(C[i],weak)]):
            for a in range(n+1-i):
                b = n-i-a
                if V[a]+V[b]+left[0]+right[0] >= best:
                    continue
                # Omitting all stationary disks is never necessary if W has
                # an extra disk, but this relaxation also handles d=0.
                best = min(best,V[a]+V[b]+left[b]+right[a])
                for p in range(a):
                    if V[a]+V[b]+left[0]+right[p] >= best:
                        break
                    for y in range(b+1):
                        l = max(V[a]+left[y],V[a+y]-D[p+y]+left[0])
                        r = max(V[b],W[b-y]+V[y])+right[p]
                        best = min(best,l+r)
    return best


def extras(e):
    """Copy d disks. The uncharged E moves pay 2^e-2^d+xi."""
    return sorted({(min(4,e-1),0)} | {
        (d,2**(e-1)-2**(d+1)) for d in range(1,e-1)})


def goal(k,r):
    return 63+64*r-32*(83-k)


def test_small():
    # All comparisons are integer lower bounds on Q+a+L.
    slack = {}
    def record(name, x):
        if x < 0:
            raise ValueError((name,k,r,x))
        slack[name] = min(x,slack.get(name,INF))
    for r in range(9):
        for k in range(83-r,84):
            g = goal(k,r)
            if r == 0:
                record("r=0",low(k,'no-new')-g)
                continue
            if r <= 6:
                record("no-y",low(k,'no-y')+2**r-1-g)
                record("three, r<=6",low(k,'basic')-g)
            if r <= 7:
                val = low(k,'two-pegs')+2**(r-1)
                if r <= 5:
                    record("only A,y",val-g)
                elif r == 6:
                    record("only A,y and r=6",low(k+4,'two-pegs')+32-15-g)
                else:
                    for d,xi in ((4,0),(1,16)):
                        # Four on B together with d on z.
                        val = low(k+4+d,'two-pegs')+64-15-(2**d-1)+xi
                        record("only A,y and r=7", val-g)
            if r == 7:
                record("three, s=1",low(k,'basic')+64-g)
                record("three, r=7",checkpoint(k,False)+22-g)
            if r == 8:
                record("seven started",checkpoint(k,True)+64+2-g)
                record("s=6,e=2",checkpoint(k,True)+66-g)
                for d,xi in ((4,0),(1,16)):
                    val = checkpoint(k+d,False)+66-(2**d-1)+xi
                    record("s=2,e=6",val-g)
    print("Minimum slacks",slack, flush=True)


def cases():
    caps = {}
    for s,e in product(range(3,7),repeat=2):
        if s+e < 8:
            continue
        for k in range(83-s-e,84):
            for d,xi in extras(e):
                budget = goal(k,s+e)-(2**s+2**e-2)+(2**d-1)-xi-1
                key = s,k+d
                caps[key] = max(caps.get(key,-INF),budget)
    return caps


def test_layers():
    caps = cases()
    print(len(caps),"height tests",flush=True)
    for (s,n),budget in sorted(caps.items()):
        count = 2**s-4
        size,depth = first_empty(n,budget,count)
        print(s,n,budget,size,depth,count,flush=True)


if __name__ == "__main__":
    test_small()
    test_layers()
