"""Extra old-disk sizes for height-long.md. Run check_height.py first."""
from check_height import Costs


def saved(costs, n):
    # Uniform lower bound on savings for a block of length at most two.
    phi = costs.phi4
    return max(2*(phi[n]-phi[n-j])-3*(2**j-1) for j in range(n+1))


def splice(costs, b, d, short):
    J, phi = costs.J, costs.phi4
    B = 64*d-(b+2)*phi[d]
    bonus = [saved(costs, n) if short else 0 for n in range(d+1)]
    return [max([J[t]+bonus[d]] +
                [J[t-e]+64*e-(b+1)*phi[e]-B+bonus[e]
                 for e in range(1,min(d,t)+1)])
            for t in range(costs.limit+1)], bonus[d]


def step(costs, m, Fm, S, shifted=False, last=None):
    """Return the lower bound at t_{j+1} for a selected set of size m."""
    V, X, Y, R = costs.V, costs.X, costs.Y, costs.R
    H, J = costs.H, costs.J
    bonus = 0
    if last is not None:
        if shifted:
            raise ValueError("the last interval uses the original cut")
        J, bonus = last
    best = float("inf")
    for g in range(m+1):
        h = m-g
        for a in range(g+1):
            p = max(Fm, V[g]+S[h])
            for i in range(h+1):
                t = h-i
                p = max(p, V[g+i]+S[t]-H[a+i])
                c = max(X[h]+bonus, J[t]+Y[i])
                if p+R[a]+c >= best:
                    continue
                if not shifted:
                    best = p+R[a]+c
                    continue
                for f in range(h+1):
                    pp = max(p, Fm+V[f], V[g]+V[f])
                    cc = max(c, V[f]+V[h-f])
                    best = min(best, pp+R[a]+cc)
    return best


def main():
    costs = Costs(70)
    S = F = [0]*71
    prefixes = []
    for b in range(9):
        prefixes.append((F,S))
        if b < 8:
            F, S, _ = costs.advance(F, S, costs.J)
    # Coverage, virtual count, shifted blocks, first size not in height.md, last size.
    targets = [(3,10,2,70,70), (4,10,2,69,70), (5,10,4,69,70)]
    targets += [(b,6,2,65,65) for b in range(6,9)]
    for b,d,count,lo,hi in targets:
        if count > b-1:
            raise ValueError("overlap with the splice")
        B = 64*d-(b+2)*costs.phi4[d]
        gaps = []
        for m in range(lo,hi+1):
            Fm = 0
            for j in range(b):
                Fm = step(costs, m, Fm, prefixes[j][1], j<count)
            F, S = prefixes[b]
            pair = []
            for short in (True, False):
                q = step(costs, m, F[m] if short else Fm, S,
                         last=splice(costs, b, d, short))
                gap = 32*m-1249-q
                if gap > B:
                    raise ValueError((b,d,m,short,gap,B))
                pair.append(gap)
            gaps.append(pair)
        print(f"b={b}, d={d}, K={hi}, gaps={gaps}, B={B}, k+r<={hi+27-d}")


if __name__ == "__main__":
    main()
