"""Integer inequalities for one.md, slope 64 and one complete cover.

Run with python -B research/next64/check_one.py. Only the standard library
is needed. All old-disk states are indexed by one integer.
"""

from functools import lru_cache


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def tower(t):
    return 2**t-1


def activation(t):
    return 0 if t == 0 else 2**(t-1)


def split(prev):
    row = [0]
    for n in range(1, len(prev)):
        row.append(min(2*row[t]+prev[n-t] for t in range(n)))
    return row


SIZE = range(84)
PHI4 = split([tower(t) for t in SIZE])
D = split(PHI4)
V = [max(t, 2*t-3, 4*t-21, 8*t-97, 16*t-369, 32*t-1249) for t in SIZE]
W = [(x-1)//2 for x in split([tower(t) for t in range(85)])[1:]]
E = [0]+[x+1 for x in V[:-1]]
FULL = [0]+[2*x+1 for x in V[:-1]]
T = [min(max(V[i], FULL[i-b]+V[b])+b for b in range(i+1)) for i in SIZE]
TAU = [[max(i+j-1,V[i],V[j]) for j in SIZE] for i in SIZE]
BINS = (10,14,26,31,40,60)
INF = 10**9


def new_disks(r):
    """Yield m, j, t, lower bound on the first two lengths, and total."""
    for s in range(7):
        e = r-s
        for h in range(7):
            j = e-h
            if j<0 or (h>0 and j>(0,6,5,4,3,1,0)[h]):
                continue
            m = r-h
            tail = tower(h)*2**j
            for t in range(max(0,m-7), min(j,6)+1):
                first = max(tower(s)+j, tower(t)+activation(m-t))
                total = max(first+tail, tower(s)+PHI4[j]+tail)
                yield m,j,t,first,total


@lru_cache(None)
def middle(k, cap):
    """For each possible middle length, a lower bound on cost after C."""
    choices = {}
    for i in range(k+1):
        for w in range(k-i+1):
            lo = V[i]+V[w]
            hi = cap-V[k-i-w]-lo
            if lo<=hi:
                choices.setdefault(i,[]).append((lo,hi))
    costs = {i:min(a for a,_ in pairs) for i,pairs in choices.items()}
    result = []
    while costs:
        result.append(min(costs.values()))
        nxt = {}
        for i,pairs in choices.items():
            need = min(v+TAU[i][j] for j,v in costs.items())
            feasible = [max(lo,need) for lo,hi in pairs if need<=hi]
            if feasible:
                nxt[i] = min(feasible)
        require(nxt!=costs, "middle recurrence stalled", k, cap)
        costs = nxt
    return result


def prefix_budgets():
    bounds = {}
    for r in range(9,13):
        for m,j,t,first,total in new_disks(r):
            for k in range(83-r,84):
                cap = 62+64*r-32*(83-k)-total
                if cap<16*k-757:
                    continue
                for d,cost in enumerate(middle(k,cap),1):
                    if (d==1 and j==0) or d<activation(max(m-7,0)):
                        continue
                    lower = max(first-d, tower(t), activation(max(0,m-d.bit_length())))
                    require(lower>=BINS[0], "uncovered first length", k,r,d,lower)
                    index = max(z for z in BINS if z<=lower)
                    key = k,index
                    bounds[key] = max(bounds.get(key,-INF),cap-cost)
    return bounds


def endpoints(k, cap):
    """Best lower bound in either direction at a first-block interior cut."""
    require(cap<16*k-596, "no stationary disk", k,cap)
    lower = {}
    for i in range(k):
        best = INF
        for a in range(1,k-i+1):
            b = k-i-a
            slack = cap-V[a]-V[b]-2*T[i]
            if slack<0:
                continue
            for p in range(a):
                if E[p]>slack:
                    break
                for y in range(b+1):
                    if E[p]+E[y]>slack:
                        break
                    left = max(V[a]+E[y], V[a+y]-D[p+y])+T[i]
                    right = max(V[b], W[b-y]+V[y])+E[p]+T[i]
                    if left+right<=cap:
                        best = min(best,left,right)
        if best<INF:
            lower[i] = best
    return lower


def first_empty(k, cap, length):
    lower = endpoints(k,cap)
    costs = lower.copy()
    for level in range(1,length-3):
        if not costs:
            return level
        nxt = {}
        for i,lo in lower.items():
            value = max(lo,min(c+TAU[i][j] for j,c in costs.items()))
            if value+lo<=cap:
                nxt[i] = value
        costs = nxt
    raise ValueError(("unresolved first block",k,cap,length))


def check():
    for r in range(9):
        require(16*83-757+r>=63+64*r, "small r", r)
    bounds = prefix_budgets()
    require(bounds, "empty grid")
    for (k,u), cap in sorted(bounds.items()):
        empty = first_empty(k,cap,u)
        print(f"k={k} u>={u} cap={cap} empty={empty} <= {u-4}")
    print(f"One cover: {len(bounds)} prefix bounds verified.")


if __name__=="__main__":
    check()
