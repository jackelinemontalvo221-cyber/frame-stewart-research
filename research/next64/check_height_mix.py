"""Extra old-disk sizes for height-mix.md. Run check_height.py first."""
from check_height import Costs


from check_height_long import saved, step


def splice(costs, b, rho, short):
    J, phi = costs.J, costs.phi4
    def allowance(d, turns):
        bonus = saved(costs,d) if short else 0
        return 64*d-turns*phi[d]+32*max(0,27-d-rho)+bonus
    B = max(allowance(d,b+2) for d in range(11))
    return [max([J[t]+B] +
                [J[t-e]+allowance(e,b+1) for e in range(1,min(10,t)+1)])
            for t in range(costs.limit+1)], B


def main():
    costs = Costs(72)
    S = F = [0]*(costs.limit+1)
    prefixes = []
    for b in range(9):
        prefixes.append((F,S))
        if b < 8:
            F, S, _ = costs.advance(F, S, costs.J)
    # Coverage, shifted blocks, first size not in height.md, bound on k+r.
    targets = [(3,2,70,88), (4,2,69,89), (5,4,69,89),
               (6,4,65,88), (7,4,65,87), (8,4,65,87)]
    cache = {}
    for b,count,lo,cap in targets:
        if count > b-1:
            raise ValueError("overlap with the splice")
        gaps = []
        for m in range(lo,cap-17+1):
            key = (count, m)
            row = cache.setdefault(key, [0])
            while len(row) <= b:
                j = len(row)-1
                row.append(step(costs, m, row[j], prefixes[j][1], j<count))
            F, S = prefixes[b]
            pair = []
            for short in (True, False):
                q = step(costs, m, F[m] if short else row[b], S,
                         last=splice(costs, b, cap-m, short))
                gap = 32*m-1249-q
                if gap > 0:
                    raise ValueError((b,m,short,gap))
                pair.append(gap)
            gaps.append(pair)
        print(f"b={b}, m={lo}..{cap-17}, gaps={gaps}, k+r<={cap}")


if __name__ == "__main__":
    main()
