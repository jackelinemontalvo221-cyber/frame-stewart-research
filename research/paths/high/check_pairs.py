"""Independent finite relaxation for pairs.md and an audit of disk61.md.

Run with Python 3.10+ without dependencies. No import from the earlier checks.
"""
from math import comb


def costs(p, maximum):
    """Half-tower and all-moving costs via sums of the dyadic increments."""
    tower = [0]
    layer = 0
    while len(tower) <= maximum:
        if len(tower)-1 == comb(layer+p-2, p-2):
            layer += 1
        tower.append(tower[-1]+(1 << layer))
    half = [0]+[(v+1)//2 for v in tower[1:]]
    gamma = [i if i < p-1 else (v+2*p-1)//4 for i,v in enumerate(tower)]
    return half, gamma


def departure_cost(count, direct):
    return count + max(0, count-direct)


def add(table, key, bound, floor):
    if bound >= floor and bound > table.get(key, -1):
        table[key] = bound


def iterate(u, pivot, audit=False):
    half, gamma = costs(5, u+3)
    ceiling = max(half[n]+3-gamma[n+3] for n in range(35,u+1))
    # Compute the maximum across admissible reduced sizes directly.
    budget = [max(half[n]-half[n-h]-h for n in range(max(35,h+1),u+1))
              for h in range(u)]
    floor = [pivot+2*(15-i) for i in range(16)]
    table = {}
    for h in range(1,u):
        key = tuple(1 if i<5 else 2 for i in range(h))
        for pending in ((False,) if audit else (False,True)):
            add(table, (key,pending), min(ceiling-h, budget[h]-sum(key)), floor[1])
    sizes = [len(table)]
    # Index transitions by the old and new population sizes and their overlap.
    choices = [[] for _ in range(u)]
    for old in range(1,u):
        for new in range(1,u):
            for shared in range(min(old,new)+1):
                born, left = new-shared, old-shared
                loss = (departure_cost(shared,4)+departure_cost(born,2)
                        +departure_cost(left,2)+new-old)
                slow = (4,)*born
                quick = tuple(2 if i<2 else 3 for i in range(born))
                choices[old].append((loss, shared, new, slow, quick))
        choices[old].sort()

    for i in range(2,16):
        output = {}
        for (key,pending), bound in table.items():
            old = len(key)
            incremented = tuple(n+1 for n in key)
            corrected = bound
            if i >= 4:
                corrected = min(bound, budget[old]-sum(key)-max(i-1-key[-1],0))
            for loss, shared, new, slow, quick in choices[old]:
                if loss > bound-floor[i]:
                    break
                carry = incremented[:shared]
                # Pending means that a fast entrant can still occur.  Allow
                # switching it off even when no fast entrant occurs now.
                modes = [(slow, bound)]
                if quick and (audit or pending):
                    modes.append((quick,corrected))
                for added, previous in modes:
                    for later in ((False,True) if pending else (False,)):
                        if later and i >= 3:
                            if shared == 0:
                                continue
                            fresh = carry[:-1] + (max(carry[-1],i),)
                        else:
                            fresh = carry
                        actual = tuple(sorted(fresh+added))
                        total = sum(actual)
                        if not audit:
                            total = max(total,sum(carry)+sum(added)+max(shared-4,0))
                        upper = min(previous-loss, budget[new]-total)
                        if audit and i == 15 and upper < min(23,26-new):
                            continue
                        add(output, (actual,later), upper, floor[i])
        table = output
        sizes.append(len(table))
        if not table:
            break
    print(f"u={u}, r15>={pivot}, B1<={ceiling}: {sizes}")
    return sizes


def check_arithmetic():
    half, _ = costs(5,56)
    for s in range(46):
        A = half[s+1]-1
        if s <= 3:
            assert 14+15-2*A+s >= 26
        else:
            assert 16+A+s+(s==4) >= 26
    for c in range(1,26):
        assert max(14+c,46-3*c) >= 22
    print("One and two tracked disks: arithmetic passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check_arithmetic()
    assert iterate(42,19,True) == [38,458,1585,3577,6167,7928,8046,6646,
                                  5309,3821,2000,1007,543,244,0]
    assert iterate(46,26)[-1] == 0
