"""Marked block recursion for exact five-peg path counts."""
from collections import defaultdict,Counter
from itertools import permutations
from math import comb
from pathlib import Path
import time,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'high'))
import count38 as old
from inner4 import four_targets, insertion_tables
start=time.perf_counter()
def log(*a):print(round(time.perf_counter()-start,2),*a,flush=True,file=sys.stderr)
def level(p,t):return comb(t+p-3,p-2)
def groups(p,t):return range(level(p,t-1),level(p,t)+1)
orders=list(permutations(range(4))) # old labels 1,2,3,4 on four available pegs
trans=[bytes(old.relabel(o)) + bytes(240) for o in orders]
inv=[orders.index(tuple(o.index(i) for i in range(4))) for o in orders]
prod=[[orders.index(tuple(o[i] for i in f)) for f in orders] for o in orders]
# weight table T_t[child canonical pair (a,b), absolute orientation c, upper size v, extra letters].
# orientation for child in the right part has target 0 as old starting peg or third if swapped.
def childs(t):
    h=defaultdict(list)
    for a in groups(5,t-1):
        for b in groups(4,t-1):
            for order in permutations((1,2,3)):
                for longer in range(2):
                    o=(0,*order)
                    if longer:o=(o[3],o[1],o[2],o[0])
                    h[a+b+t-1+longer].append((a,b,orders.index(o)))
    return h

def context(t):
    g=four_targets(t,silent=True)
    if t==7:
        B=[{b'':row[::2]} for row in g.ways]
        words=[b'']
    else:
        B=insertion_tables(t)
        words=list(B[0])
    words=sorted(map(bytes,words),key=lambda w:(len(w),w))
    # j,w in graph iff one can insert w starting at j respecting occupancy
    good=[]
    for j in range(len(B)):
        good.append({w for w,v in B[j].items() if any(v)})
    for j in reversed(range(len(B))):
        for u,e in g.edges[j]:
            good[j].update(good[u])
        for w in words:
            if w and not (w[0]&g.occupied[j]) and w[1:] in good[j]:good[j].add(w)
    log(t,'pairs',sum(map(len,good)),Counter(map(len,good)))
    states=[(j,w) for j in reversed(range(len(g.edges))) for w in words if w in good[j]]
    ids={p:i for i,p in enumerate(states)}
    arcs=[]
    for i,(j,w) in enumerate(states):
        row=[(ids[k,w],e) for k,e in g.edges[j] if (k,w) in ids]
        if w and w[0]&g.occupied[j]==0 and (j,w[1:]) in ids:row.append((ids[j,w[1:]],w[0]))
        assert all(k<i for k,e in row)
        arcs.append(row)
    vis=[set(ids[0,w] for w in words)]
    block={}
    for depth in range(1,t-3):
        nexts=set()
        for i in vis[-1]:
            for y in range(4):
                if (i,y) not in block:
                    row=[]
                    def extend(k,w):
                        row.append((k,w))
                        for l,e in arcs[k]:
                            if not ((1<<y)&e):extend(l,w+bytes([e]))
                    extend(i,b'')
                    block[i,y]=row
                nexts.update(k for k,w in block[i,y])
        log('depth',depth,len(nexts),sum(len(block[i,y]) for y in range(4) for i in vis[-1]))
        vis.append(nexts)
    log('lengths',Counter(len(w) for row in block.values() for k,w in row))
    return g,B,words,states,ids,arcs,vis,block

def base3():
    # Aggregate reverse slot lists with a separate output for each oriented center.
    index={}
    nodes=[(0,())]
    end={}
    for a in groups(5,3):
        for b in groups(4,3):
            n=a+b+3
            pos=list(old.splits(5,n)).index((a,b,2))
            dag=old.profiles(n)[pos][1]
            for code,order in enumerate(orders):
                mapping=trans[code]
                ids=[0]
                for i,x in enumerate(dag.symbol[1:],1):
                    links=tuple(sorted((ids[k],w) for k,w in dag.edges[i]))
                    key=mapping[x>>1],links
                    if key not in index:
                        index[key]=len(nodes)
                        nodes.append(key)
                    ids.append(index[key])
                end[a,b,code]=[(ids[k],z) for k,z in dag.start]
    return nodes,end

class Pack:
    """The additional top field is the exact sum of all vector components.
    All evaluations use nonnegative additions and scalar multiplications.
    If the top field fits one slot, no output field could have carried.
    """
    def __init__(self,t):
        self.width={4:160,5:256,6:352,7:880}[t]
        self.n=t+1
        self.top=self.width*self.n
        self.mask=(1<<self.width)-1
    def pack(self,row):
        assert len(row)==self.n
        return (sum(row)<<self.top)+sum(x<<(i*self.width) for i,x in enumerate(row))
    def unpack(self,value):
        assert value>>self.top <= self.mask,('overflow',self.width,(value>>self.top).bit_length())
        row=tuple((value>>(i*self.width))&self.mask for i in range(self.n))
        assert sum(row)==value>>self.top
        return row

def base_eval(t,pack,states,arcs,B,want):
    """Contract the first three levels with every requested marked suffix."""
    nodes,end=base3()
    log('base',len(nodes),sum(len(es) for x,es in nodes),len(want))
    required=set(want)
    for i in reversed(range(len(arcs))):
        if i in required:required.update(v for v,_ in arcs[i])
    refs=Counter(v for k in required for v,e in arcs[k])
    hit={}
    result={}
    endkeys=list(end)
    endlinks=list(end.values())
    peak=0
    for j,(k,w) in enumerate(states):
        if j not in required:continue
        acc=[pack.pack(B[k][w])]
        moving=[(hit[v],e) for v,e in arcs[j]]
        for a,(mask,links) in enumerate(nodes):
            if a:
                s=sum(acc[i]*m for i,m in links)
                for dest,e in moving:
                    if not (mask&e):
                        s+=dest[a]
                acc.append(s)
        if j in want:
            result[j]=[sum(acc[i]*m for i,m in links) for links in endlinks]
        if refs[j]:hit[j]=acc
        for v,e in arcs[j]:
            refs[v]-=1
            if not refs[v]:del hit[v]
        peak=max(peak,len(hit))
        if j and j%1000==0:log('base',j,'peak',peak)
    log('peak',peak)
    return {key:i for i,key in enumerate(endkeys)},result

def stage(t,weights):
    g,B,words,states,ids,arcs,vis,block=context(t)
    pack=Pack(t)
    # Stop at the first three-peg-exposure base for the small towers.
    src,values=base_eval(t,pack,states,arcs,B,vis[t-4])
    for s in range(4,t):
        src,values=raise_level(s,t,weights[s],src,values,vis[t-s-1],block)
    result={}
    for key,id in src.items():
        a,b,order=key
        if orders[order].index(0) not in (0,3):continue
        result[key]={}
        for w in words:
            v=values[ids[0,w]][id]
            result[key][w[::-1]]=pack.unpack(v)
    log('stage',t,len(result))
    return result

def totals(t,T,oldtot):
    out={}
    for u,triples in childs(t).items():
        sums=[0]*(t+1)
        for a,b,code in triples:
            k=oldtot[a,b]
            for v,n in enumerate(T[a,b,code][b'']):
                sums[v]+=k*n
        for b,n in zip(groups(4,t),sums,strict=True):
            out[u,b]=n
    return out

def references():
    lines=(HERE.parent/'high'/'counts56.txt').read_text().splitlines()
    return {tuple(map(int,z.split()[1:4])):int(z.split()[4]) for z in lines[1:357]}

def test(t,actual):
    ref=references()
    assert len(actual)==len(groups(4,t))*len(groups(5,t))
    for (u,b),n in actual.items():
        assert n>0
        key=(u,b,t-1)
        if key in ref:assert n==ref[key],(key,n,ref[key])
    log(t,'verified',len(actual),'digits',len(str(max(actual.values()))))

def raise_level(s,t,weights,src,values,want,block):
    # Macro block of the reverse of a level-s five-peg half.  It
    # ends just after the pivot of the small group, in reverse order.
    d=childs(s)
    dest={}
    for o in range(24):
        for a in sorted(d):
            for b in groups(4,s):
                dest[a,b,o]=len(dest)
    total=len(dest)
    result={i:[0]*total for i in want}
    for code,(Z,Y,B,C) in enumerate(orders):
        lift=orders.index((Y,Z,B,C))
        # The higher queries never use the source; locally, Y is also excluded.
        local=trans[inv[lift]]
        # The two sides of the first group have the same internal midpoint.
        terms={}
        for w in next(iter(weights.values())):
            plan=[]
            for a,children in d.items():
                rows=[[] for _ in groups(4,s)]
                for u,v,r in children:
                    i=src[u,v,prod[lift][r]]
                    for h,k in enumerate(weights[u,v,r][w]):
                        if k:rows[h].append((i,k))
                for b,row in zip(groups(4,s),rows,strict=True):
                    if row:plan.append((dest[a,b,code],row))
            terms[w]=plan
        for j,output in result.items():
            for k,w in block[j,Y]:
                text=w.translate(local)
                # All retained paths have at most t-1 blocks. Any block
                # occurring here is checked directly even when some
                # prefix has zero contribution.
                assert text in terms, (s,t,text)
                vec=values[k]
                for z,row in terms[text]:
                    output[z]+=sum(vec[l]*m for l,m in row)
        if code%6==5:log('up',t,s,code+1,len(want))
    return dest,result

def compute():
    # Seed counts come from the small word graphs, independently of saved tables.
    nodes,ends=base3()
    values=[1]
    for _,links in nodes[1:]:
        values.append(sum(values[j]*k for j,k in links))
    M={3:{(a,b):sum(values[j]*k for j,k in row)
          for (a,b,code),row in ends.items() if code==0}}
    test(3,M[3])
    T={}
    for t in range(4,8):
        T[t]=stage(t,T)
        M[t]=totals(t,T[t],M[t-1])
        test(t,M[t])
        if t<=5:
            from check_marked import check_marked
            assert check_marked(t,T[t])==1208
    return expand(M)


def expand(M):
    table={}
    for t,entries in M.items():
        for (a,b),half in entries.items():
            for c in (t-1,t):
                assert table.setdefault((a,b,c),half)==half
    return table


def rows(table):
    assert len(table)==1126
    for parts,half in references().items():
        assert table[parts]==half
    known={}
    for line in (HERE.parent/'clip'/'counts.txt').read_text().splitlines()[1:]:
        n,_,half,total,*_=map(int,line.split())
        known[n]=half,total
    yield 'N a b c halves_per_midpoint labeled_geodesics'
    summaries=[]
    for n in range(10,121):
        classes=sorted(old.splits(5,n),key=lambda x:(x[2],x[0]))
        assert set(classes)=={k for k in table if sum(k)+1==n}
        vals=[]
        for key in classes:
            h=table[key]
            assert h>0
            vals.append(h)
            yield ' '.join(map(str,(n,*key,h,6*h*h)))
        total=6*sum(h*h for h in vals)
        if n in known: assert len(vals)==1 and (vals[0],total)==known[n]
        if n>=98: assert 6*len(vals)==(96 if n<=112 else 6*(241-2*n))
        summaries.append((n,old.fs(5,n),6*len(vals),6*sum(vals),total,
                          len(str(total)),total%1000000007))
    yield 'N length midpoints all_halves all_geodesics digits residue_mod_1000000007'
    for row in summaries:
        yield ' '.join(map(str,row))
    for t in range(3,8):
        lo,hi=level(5,t),level(5,t+1)
        for j in (2,3,4):
            assert not sum((-1)**(r[0]-lo)*r[j] for r in summaries if lo<=r[0]<=hi)


def check():
    saved=(HERE/'counts120.txt').read_text(encoding='ascii').splitlines()
    table={}
    for line in saved[1:1127]:
        n,a,b,c,h,total=map(int,line.split())
        assert n==1+a+b+c and total==6*h*h
        table[a,b,c]=h
    assert list(rows(table))==saved
    print('1126 classes, 111 totals, 356 older entries and breakpoints through 120 OK')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    if '--read' in sys.argv:
        check()
    else:
        print(*rows(compute()),sep='\n')
