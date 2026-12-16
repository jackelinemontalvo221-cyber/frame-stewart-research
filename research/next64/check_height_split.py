"""Three target pegs, arbitrary prescribed assignment. See height-split.md."""
from collections import deque


def four_radius(n):
    # Each pair of bits encodes a peg, with the smallest disk first.
    distance = bytearray([255]) * (4**n)
    distance[0] = 0
    queue = deque([0])
    while queue:
        pos = queue.popleft()
        targets = {0,1,2,3}
        for shift in range(0,2*n,2):
            source = (pos >> shift) & 3
            if source in targets:
                targets.remove(source)
                for dest in targets:
                    nxt = pos+((dest-source) << shift)
                    if distance[nxt]==255:
                        distance[nxt] = distance[pos]+1
                        queue.append(nxt)
                if not targets:
                    break
    return max(distance)


def split_costs(limit):
    phi3 = [2**i-1 for i in range(limit+1)]
    phi4, phi5 = [0],[0]
    special4, any5, special5 = [0],[0],[0]
    for n in range(1,limit+1):
        phi4.append(min(2*phi4[j]+phi3[n-j] for j in range(n)))
        phi5.append(min(2*phi5[j]+phi4[n-j] for j in range(n)))
        special4.append(min(2*phi4[j]+phi3[n-j] for j in range(min(11,n))))
        any5.append(min(phi5[j]+phi4[n-j]+any5[j] for j in range(max(0,n-10),n)))
        special5.append(min(phi5[j]+special4[n-j]+any5[j] for j in range(n)))
    return phi4,phi5,special4,any5,special5


def check():
    phi4,phi5,special4,any5,special5 = split_costs(83)
    for n in range(1,11):
        radius = four_radius(n)
        if radius!=phi4[n]:
            raise ValueError((n,radius,phi4[n]))
        print(f"Four pegs: {n} disks, radius {radius}.")
    for name,cost,phi in (("special4",special4,phi4), ("any5",any5,phi5),
                          ("special5",special5,phi5)):
        first = next(n for n in range(84) if cost[n]!=phi[n])
        print(f"{name}: equality through {first-1}, n={first}: {cost[first]} vs {phi[first]}.")
    if special5[:47]!=phi5[:47]:
        raise ValueError("three-peg assignment bound")


if __name__=="__main__":
    check()
