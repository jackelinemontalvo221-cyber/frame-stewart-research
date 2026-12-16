"""Suffix calculation for height-tail.md. All costs are integers."""
from functools import lru_cache
from check_height import Costs
from check_height_long import saved, step


class Profile:
    def __init__(self, limit, last):
        c = self.costs = Costs(limit)
        self.savings = [saved(c,e) for e in range(11)]
        self.prefix = []
        F = S = [0]*(limit+1)
        for j in range(last+1):
            self.prefix.append((F,S))
            if j < last:
                F,S,_ = c.advance(F,S,c.J)

    @lru_cache(None)
    def prior(self, m, j, count):
        if not count or not j:
            return self.prefix[j][0][m]
        v = self.prior(m, j-1, count)
        return step(self.costs,m,v,self.prefix[j-1][1],j<=count)

    def rows(self,m,j,count,limit):
        """(prefix+cost, g, h, t, cost, fees) in one interval."""
        c = self.costs
        X,Y,J,R,V,H = c.X,c.Y,c.J,c.R,c.V,c.H
        F = self.prior(m,j,count)
        S = self.prefix[j][1]
        for g in range(m+1):
            n = m-g
            base = max(F,V[g]+S[n])
            for a in range(g+1):
                p = base
                if p+R[a]+X[n] > limit:
                    continue
                for i in range(n+1):
                    t = n-i
                    p = max(p,V[g+i]+S[t]-H[a+i])
                    if p+R[a]+X[n] > limit:
                        break
                    cost = R[a]+max(X[n],J[t]+Y[i])
                    if p+cost <= limit:
                        fees = [R[a]+max(X[n-e],J[t-e]+Y[i])
                                for e in range(min(10,t)+1)]
                        yield p+cost,g,g-a,t,cost,fees

    def check(self,b,m,rho,shift,first):
        c = self.costs
        cap = 32*m-1250
        before = [64*e+32*max(0,27-e-rho)+(0 if shift else self.savings[e])
                  for e in range(11)]
        def allowance(j):
            return [v-j*c.phi4[e] for e,v in enumerate(before)]
        B = max(allowance(b+2))
        if self.prefix[b][0][m]+B > cap:
            return 0
        # State key (g, minimum h). Values: tail bound, largest t,
        # minimum costs after dropping each feasible number of disks.
        states = {(m,m): [B,m,[0]*11]}
        largest = 0
        for j in range(b,first-1,-1):
            lower = min(v[0] for v in states.values())
            rows = sorted(self.rows(m,j,shift,cap-lower))
            pay = allowance(j+1)
            S = self.prefix[j][1]
            groups = {}
            V,H = c.V,c.H
            for (g2,h2),(tail,t2,f2) in states.items():
                room = cap-tail
                for total,g,h,t,cost,fees in rows:
                    if total > room:
                        break
                    if j<b and not h<=g2<=m-t:
                        continue
                    u = min(h,h2)
                    v = min(t,t2)
                    end = cost+tail
                    # l=m-g-z in the prefix inequality, l=1,...,m-g.
                    top = cap-end
                    need = 0
                    for z in range(m-g-1,-1,-1):
                        if V[m-z]+S[z]-H[m-u-z] > top:
                            need = z+1
                            break
                    if need > v:
                        continue
                    if j == b:
                        # The exact number outside the whole last interval is t.
                        need = t
                    for e in range(1,min(need,10)+1):
                        end = max(end,fees[e]+f2[e]+pay[e])
                    if total-cost+end > cap:
                        continue
                    key = g,u
                    if key not in groups:
                        groups[key] = [end,v,[fees[e]+f2[e]
                                               for e in range(min(v,10)+1)]]
                    else:
                        row = groups[key]
                        row[0] = min(row[0],end)
                        row[1] = max(row[1],v)
                        prior = row[2]
                        for e in range(1,min(v,10)+1):
                            val = fees[e]+f2[e]
                            if e >= len(prior):
                                prior.append(val)
                            elif val < prior[e]:
                                prior[e] = val
            if not groups:
                return largest
            largest = max(largest,len(groups))
            states = groups
        raise ValueError((b,m,rho,shift,first,len(states)))


def main():
    # (b, cap on k+r, number of blocks used for the short/long split).
    targets = [(5,90,3),(6,90,4),(7,91,4),(8,91,4)]
    targets.extend((b,92,4) for b in range(9,15))
    profile = Profile(75,14)
    for b,cap,count in targets:
        maxima = []
        for shift in (0,count):
            maxima.append(max(profile.check(b,m,cap-m,shift,count+1)
                              for m in range(cap-17+1)))
        print(f"b={b}, k+r<={cap}, count={count}, largest tables={maxima}")


if __name__ == "__main__":
    main()
