"""Integer verification of height.md. Run check_height_split.py separately."""
from check_height_split import split_costs


def v5(n):
    return max(n, 2*n-3, 4*n-21, 8*n-97, 16*n-369, 32*n-1249)


class Costs:
    def __init__(self, limit):
        self.limit = limit
        self.phi4, _, _, _, self.H = split_costs(limit+2)
        indices = range(limit+1)
        self.V = [v5(n) for n in indices]
        self.J = [0] + [(self.phi4[n+2]+2)//4 for n in range(1, limit+1)]
        self.X = [min(v5(i)+v5(n-i) for i in range(n+1)) for n in indices]
        E = [0] + [v5(n-1)+1 for n in range(1, limit+1)]
        D = self.D = [max(E[n], v5(n+2)-3) for n in indices]
        self.Y = [max(self.X[n], min(D[i]+2*(n-i) for i in range(n+1)))
                  for n in indices]
        self.R = [max(E[n], min(D[i]+2*E[n-i] for i in range(n+1)))
                  for n in indices]

    def last(self, b, d):
        B = 64*d-(b+2)*self.phi4[d]
        return [max([self.J[t]] +
                    [self.J[t-j] + 64*j - (b+1)*self.phi4[j] - B
                     for j in range(1, min(d,t)+1)])
                for t in range(self.limit+1)]

    def advance(self, F, S, last):
        """One full interval. last replaces J only in the terminal estimate."""
        V, H, X, Y = self.V, self.H, self.X, self.Y
        J, R, D = self.J, self.R, self.D
        next_F, next_S, terminal = [], [], []
        for k in range(self.limit+1):
            f = s = u = float("inf")
            for g in range(k+1):
                m = k-g
                base = max(F[k], V[g]+S[m])
                for a in range(g+1):
                    p = base
                    for i in range(m+1):
                        t = m-i
                        p = max(p, V[g+i]+S[t]-H[a+i])
                        c = max(X[m], J[t]+Y[i])
                        f = min(f, p+R[a]+c)
                        u = min(u, p+R[a]+max(X[m], last[t]+Y[i]))
                        if a == g:
                            s = min(s, p+max(X[k], D[g]+c, D[g]+J[t]+2*i))
            next_F.append(f)
            next_S.append(s)
            terminal.append(u)
        return next_F, next_S, terminal


def main():
    # b: (virtual count, selected old disks, worst deficit).
    targets = {
        3: (10, 69, 394), 4: (10, 68, 335), 5: (10, 68, 296),
        6: (6, 64, 235), 7: (6, 64, 219), 8: (6, 64, 204),
    }
    limit = max(k for d,k,gap in targets.values())
    costs = Costs(limit)
    F = S = [0]*(limit+1)
    for b in range(max(targets)+1):
        J = costs.last(b, targets[b][0]) if b in targets else costs.J
        F, S, T = costs.advance(F, S, J)
        if b in targets:
            d, K, expected = targets[b]
            B = 64*d-(b+2)*costs.phi4[d]
            gap = max(32*k-1249-T[k] for k in range(K+1))
            if gap != expected or gap > B:
                raise ValueError((b, d, K, gap, expected, B))
            print(f"b={b}, d={d}, K={K}, gap={gap}, B={B}, k+r<={K+27-d}")


if __name__ == "__main__":
    main()
