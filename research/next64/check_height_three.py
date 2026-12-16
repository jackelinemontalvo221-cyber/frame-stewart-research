"""Checks for height-three.md. Integer arithmetic, no external modules."""
from functools import lru_cache
from check_height import Costs
from check_height_long import step


class Interior:
    def __init__(self, limit):
        c = self.c = Costs(limit)
        V = c.V
        E = [0]+[V[n-1]+1 for n in range(1,limit+1)]
        c.R = [min(max(c.D[j]+2*E[n-j],E[n]+n-j) for j in range(n+1))
               for n in range(limit+1)]
        self.S = []
        F = S = [0]*(limit+1)
        for j in range(5):
            self.S.append(S)
            if j < 4:
                F,S,_ = c.advance(F,S,c.J)

        def tau(i,k):
            return max(i+k-1,min(max((2*V[h-1]+1 if h else 0)+V[i-h]+V[k-h],
                                      V[i]+V[k-h],V[k]+V[i-h])
                                 for h in range(min(i,k)+1)))
        self.gap = [[tau(i,k) for k in range(limit+1)] for i in range(limit+1)]

    @lru_cache(None)
    def advance(self,m,j,F,length):
        c = self.c
        S,V = self.S[j],c.V
        if length < 3:
            return step(c,m,F,S)
        q = [F]*(m+1)
        for l in range(1,length-1):
            nxt = [float("inf")]*(m+1)
            for f in range(m+1):
                prior = min(max(q[f],V[g]+S[m-g],
                                V[g]+(V[f]+V[m-g-f] if j else (V[f] if l>=2 else 0)))
                            for g in range(m-f+1))
                for k in range(m+1):
                    nxt[k] = min(nxt[k], prior+self.gap[f][k])
            q = nxt
        best = float("inf")
        for g in range(m+1):
            n = m-g
            base = max(F,V[g]+S[n])
            for a in range(g+1):
                p = base
                for i in range(n+1):
                    t = n-i
                    p = max(p,V[g+i]+S[t]-c.H[a+i])
                    if p+c.R[a]+c.X[n] >= best:
                        break
                    v = c.J[t]+c.Y[i]
                    if p+c.R[a]+v >= best:
                        continue
                    for f in range(n+1):
                        pp = max(p,q[f],V[g]+V[f])
                        best = min(best,pp+c.R[a]+max(V[f]+V[n-f],v))
        return best

    def gap_at(self,m,rho,b,lengths,save,splice):
        # save, splice: upper limits on the lengths of the chosen short blocks.
        c = self.c
        def saving(e,length):
            return max(2*(c.phi4[e]-c.phi4[e-j])-(length+1)*(2**j-1)
                       for j in range(e+1))
        def pay(e,turns,limits):
            return (64*e-turns*c.phi4[e]+32*max(0,27-e-rho)
                    +sum(saving(e,d) for d in limits))
        B = max(pay(e,b+2,save) for e in range(11))
        J = [max([c.J[t]+B]+[c.J[t-e]+pay(e,b+1,splice)
                              for e in range(1,min(t,10)+1)])
             for t in range(m+1)]
        F = 0
        for j in range(b):
            F = self.advance(m,j,F,lengths[j] if j < len(lengths) else 0)
        value = step(c,m,F,self.S[b],last=(J,B))
        return 32*m-1249-value


def three(r):
    if r <= 15:
        yield (),(),()
        return
    for u in (0,3):
        for v in (0,3):
            for w in (0,3):
                if not (u or v or w):
                    continue
                if r>=17 and (not (u or v) or not (v or w)):
                    continue
                if r>=17 and not (u or w):
                    yield (0,4,0),(2,),(2,)
                elif u and v and w:
                    for l in range(3,16):
                        bounds = (l,) if l<15 else ()
                        yield (l,l,3),bounds,bounds
                else:
                    yield (u,v,w),(2,),(() if u and v else (2,))


def four():
    yield (), (2,2), (2,2)
    for j in range(3):
        yield tuple(3 if k==j else 0 for k in range(3)),(2,),(2,)
    yield (3,3,3),(),()


def main():
    table = Interior(75)
    for b in (3,4):
        rho0 = 15 if b==3 else 17
        for rho in range(rho0,20):
            n = 0
            worst = -float("inf")
            for m in range(71,90-rho+1):
                if b==4 and m!=90-rho:
                    continue
                for L,s,e in (three(rho) if b==3 else four()):
                    d = table.gap_at(m,rho,b,L,s,e)
                    if d>0:
                        raise ValueError((b,rho,m,L,s,e,d))
                    n += 1
                    worst = max(worst,d)
            print(f"b={b}, rho={rho}, cases={n}, maximum={worst}")


if __name__ == "__main__":
    main()
