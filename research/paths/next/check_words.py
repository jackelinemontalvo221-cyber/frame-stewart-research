"""Find a superset of all triangular query words required for level 7."""
from inner4 import four_targets, triangle_words
from itertools import permutations
from functools import cache


@cache
def canon(s):
    # Three peg edge alphabet: normalize by first appearance. Any permutation
    # of the three edges is induced by a permutation of the three vertices.
    d = {}
    return bytes(d.setdefault(e,len(d)) for e in s)

def suffix(s,e):
    taken = e
    k = len(s)
    while k and (taken | s[k-1]) != 15:
        k -= 1
        taken |= s[k]
    return s[k:]+bytes([e])

def permutations_words(prev):
    return {bytes(keys[a] for a in w) for keys in permutations((6,10,12))
            for row in prev for w in [row,row[::-1]]}

def advance(prev,t):
    g = four_targets(t)
    words = sorted(permutations_words(prev),key=len)
    ids={s:i for i,s in enumerate(words)}
    nexts=[[(ids[s+bytes([e])],e) for e in (6,10,12)
            if s+bytes([e]) in ids] for s in words]
    states=[{} for _ in g.edges]
    states[0][0]={(b"",0):0}
    ans={b""}
    seen,sz=0,0
    def grow(row,index,x,e):
        for (w,m),b in x.items():
            h=m|e
            nb=b+int(not m or h==15)
            if nb>t-1:
                continue
            m2=e if h==15 else h
            w2=suffix(w,e)
            assert len(w2)<2 or w2[-1]!=w2[-2]
            u=row.setdefault(index,{})
            k=(w2,m2)
            if nb<u.get(k,1000):
                u[k]=nb
                for i in range(len(w2)):
                    ans.add(canon(w2[i:]))
    for j,row in g.edges.items():
        for l in range(len(words)):
            cur=states[j].get(l)
            if not cur:
                continue
            seen+=1;sz+=len(cur)
            for k,e in row:
                grow(states[k],l,cur,e)
            for m,e in nexts[l]:
                if not e & g.occupied[j]:
                    grow(states[j],m,cur,e)
        states[j].clear()
    print("t",t,"labelled",len(words),"reached",seen,"states",sz,flush=True)
    return ans


if __name__=="__main__":
    a={b""}
    for t in (7,6,5,4):
        a=advance(a,t)
        exact=triangle_words(16 if t==7 else 17)
        assert permutations_words(a)==set(exact)
        print("output",len(a),"total",len(exact),"max",max(map(len,a)),flush=True)
