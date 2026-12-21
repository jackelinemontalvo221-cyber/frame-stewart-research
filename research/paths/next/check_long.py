"""Cross-check the level 6 and 7 four-peg suffix tables against direct board DAGs.

Optional long verification requiring more memory than the production tables.
Run this file standalone so the enlarged count38.all_ends cache is temporary.
"""
from collections import defaultdict
from functools import cache
from inner4 import all_ends, splits, four_targets, insertion_tables, triangle_words
import count38 as old
from itertools import permutations
@cache
def extended(p,n):
    if n<=15:return all_ends(p,n)
    assert p==4 and n<=28
    arcs=defaultdict(set)
    for parts in splits(4,n):
        g=old.fixed(parts)
        for order in permutations((2,3)):
            ss=g.renumber((0,1,*order))
            for u,row in enumerate(g.edges):
                if row:arcs[ss[u]].update(ss[v] for v in row)
    return old.Graph(4,n,arcs)


def check_insertion(t):
    """Independent mask DP on the untrimmed four-peg boards."""
    from count38 import fixed
    assert t == 6
    # Include repeated pairs as a separate check of multiple insertions
    # at a single occupied site, even though the application is cyclic.
    ws = sorted(set(triangle_words(17)) | {bytes([6,6]),bytes([6,6,6]),
        bytes([10,6,6]),bytes([12,12]),bytes([6,12,12])},key=lambda x:(len(x),x))
    g = four_targets(t)
    B = insertion_tables(t,ws)
    for k,(b,y) in enumerate(g.targets[::2]):
        assert y == 2
        real = fixed((b,t-1))
        ids = {s.rstrip(b"\0"): i for i,s in enumerate(real.boards)}
        keep = [ids.get(s) for s in g.boards]
        occupied = [sum(1<<p for p in set(s)) for s in real.boards]
        table = {}
        for w in ws:
            row = [0]*len(real.edges)
            for i in reversed(range(len(row))):
                row[i] = sum(row[j] for j in real.edges[i])
                if w and not occupied[i] & w[0]:
                    row[i] += table[w[1:]][i]
                if not real.edges[i] and not w:
                    row[i] += 1
            table[w] = row
            assert all((row[ii] if ii is not None else 0) == B[j][w][k]
                       for j,ii in enumerate(keep))

if __name__=="__main__":
    old.all_ends=extended
    check_insertion(6)
    print("checked B 6",flush=True)
    g=four_targets(7)
    for ix,(b,y) in enumerate(g.targets[::2]):
        assert y==2
        q=old.fixed((b,6))
        ids={s.rstrip(b"\0"):i for i,s in enumerate(q.boards)}
        counts=[0]*len(q.edges)
        for i in reversed(range(len(q.edges))):
            counts[i]=sum(counts[j] for j in q.edges[i]) if q.edges[i] else 1
        assert all((counts[ids[s]] if s in ids else 0)==g.ways[j][2*ix] for j,s in enumerate(g.boards))
        print("checked ways 7",b,len(q.edges),flush=True)
        del q,ids,counts
        extended.cache_clear()
