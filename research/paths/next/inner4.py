"""Four-peg DAG for early moves, with exact weighted continuation languages.

Run at the project root with assertions enabled. The production API is
four_targets(t), 4<=t<=7. At levels 4..6 suffixes are weighted languages;
at level 7 only the continuation counts are needed and are much cheaper.
"""
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd
from pathlib import Path
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "research" / "paths" / "high"))
from count38 import all_ends, splits, fs
import four_count as fc


def rename(board, names):
    return bytes(names[i] for i in board)


def middle(b, c, y, z):
    return bytes([y])*b + bytes([z])*c


@cache
def bridge(b, c):
    """For each canonical internal b-disk midpoint, count the reverse half
    and the valid three-peg insertions by the number of appended Y letters.
    """
    rows = {}
    for mu, words in fc.halves(b).items():
        counts = Counter()
        for w, n in words.items():
            for duration, k in fc.shuffles(w, c).items():
                counts[duration] += n*k
        rows[bytes(mu)] = tuple(sorted(counts.items()))
    return rows


class Languages:
    """Acyclic weighted NFA. A node accepts its vector of final weights and
    has possibly several successors of the same label. Nodes are interned
    modulo a common multiplicative factor before being exposed as roots.
    """
    def __init__(self, count, silent=False):
        self.silent = silent
        self.zero = (0,)*count
        self.index = {}
        self.next = []
        self.finals = []
        self._ways = []
        self.node(self.zero, ())

    def node(self, finals, edges):
        key = finals, edges
        if key not in self.index:
            i = len(self.next)
            self.index[key] = i
            self.next.append(edges)
            self.finals.append(finals)
            w = list(finals)
            for _, child, m in edges:
                assert child < i and m > 0
                for k, v in enumerate(self._ways[child]):
                    if v:
                        w[k] += m*v
            self._ways.append(tuple(w))
        return self.index[key]

    def unit(self, slot):
        f = list(self.zero)
        f[slot] = 1
        return self.node(tuple(f), ()), 1

    def prepend(self, obj, mask):
        i, m = obj
        if not mask or not i:
            return obj
        return self.node(self.zero, ((mask,i,1),)), m

    def combine(self, terms):
        """terms consists of normalized (node, multiplier) pairs."""
        if len(terms) == 1:
            return terms[0]
        if self.silent:
            counts = defaultdict(int)
            for i,m in terms:
                if i and m:
                    counts[i] += m
            if not counts:
                return 0,0
            if len(counts) == 1:
                return next(iter(counts.items()))
            g = gcd(*counts.values())
            return self.node(self.zero, tuple((0,i,m//g) for i,m in sorted(counts.items()))),g
        edges = defaultdict(int)
        final = list(self.zero)
        for i, m in terms:
            if not i:
                continue
            for k, w in enumerate(self.finals[i]):
                if w:
                    final[k] += w*m
            for mask, child, w in self.next[i]:
                edges[mask,child] += w*m
        g = gcd(*final, *edges.values())
        if not g:
            return 0, 0
        f = tuple(v//g for v in final)
        e = tuple((a,b,w//g) for (a,b),w in sorted(edges.items()))
        return self.node(f,e), g

    def append_run(self, obj, mask, values, counts_only):
        if counts_only:
            return obj[0], obj[1]*sum(n for _,n in values)
        terms = []
        j = 0
        for length, amount in values:
            while j < length:
                obj = self.prepend(obj, mask)
                j += 1
            terms.append((obj[0], obj[1]*amount))
        return self.combine(terms)

    def expose(self, obj):
        i, m = obj
        if m == 1:
            return i
        return self.node(tuple(w*m for w in self.finals[i]),
                         tuple((a,b,w*m) for a,b,w in self.next[i]))


def contracted_roots(t, targets, graph, counts_only):
    """Strip outer transfers until only 6..15 disk activation DAGs remain.
    For each (n,target,midpoint) produce the language after this prefix.
    The child's pivot is silent: its internal middle has two occupied
    auxiliary pegs and the pivot lands on a third non-source peg.
    """
    low = defaultdict(lambda: defaultdict(list))
    def add(b, c, target, y, z, obj):
        # Parent activation: 0->target, canonical split (b on y, c on z).
        # The child is 0->y. Its standard auxiliary pegs are target and z.
        names = (0,y,target,z)
        assert sorted(names) == list(range(4)) and b >= 6
        for board, multiplicities in bridge(b,c).items():
            mu = rename(board,names)
            child = graph.append_run(obj, 1<<y, multiplicities, counts_only)
            if b <= 15:
                low[b,y][mu].append(child)
            else:
                # Internal midpoint uses both auxiliary pegs, in the
                # order determined by the actual disk ranks.
                w = mu[-1]
                d = mu.index(w)
                v = mu[0]
                assert mu == middle(d,b-1-d,v,w)
                assert (d,b-1-d) in splits(4,b)
                add(d,b-1-d,y,v,w,child)
    for slot, (b,y) in enumerate(targets):
        add(b,t-1,1,y,5-y,graph.unit(slot))
    return low


def low_dag(roots, graph):
    source = b""
    depths = {source: 0}
    arcs = defaultdict(dict)
    terminal = defaultdict(list)
    for (n, target), endings in roots.items():
        raw = all_ends(4,n)
        order = [0,1,2,3]
        order[1],order[target] = order[target],order[1]
        states = [s.rstrip(b"\0") for s in raw.renumber(order)]
        assert set(endings) == {states[i] for i in raw.mids.values()}
        for s, terms in endings.items():
            terminal[s].extend(terms)
        for i, row in enumerate(raw.edges):
            a = states[i]
            links = arcs[a]
            for j in row:
                b = states[j]
                assert depths.setdefault(b, depths[a]+1) == depths[a]+1
                if b not in links:
                    (edge,) = [(1<<order[x]) | (1<<order[y])
                               for x,y in zip(raw.boards[i],raw.boards[j]) if x != y]
                    links[b] = edge
    labels = sorted(arcs, key=depths.get)
    assert labels[0] == b""
    ids = {s:i for i,s in enumerate(labels)}
    edges = [[(ids[b],mask) for b,mask in arcs[a].items()] for a in labels]
    depth = [depths[s] for s in labels]
    occupied = [sum(1<<x for x in set(s) if x) for s in labels]
    stops = {ids[s]: graph.combine(terms) for s,terms in terminal.items()}
    return labels, edges, depth, occupied, stops


def trim_prefix(edges, budget):
    # A state is retained if some path into it fits the given block budget.
    costs = [{} for _ in edges]
    costs[0][0] = 0
    for j,row in enumerate(edges):
        for k, mask in costs[j].items():
            for v, e in row:
                m = k | e
                new = mask + int(not k or m == 15)
                if new <= budget:
                    if m == 15:
                        m = e
                    costs[v][m] = min(new, costs[v].get(m,budget+1))
    return [i for i,c in enumerate(costs) if c]


def downsize(language, roots):
    """Discard temporary nodes not reachable from the public suffixes."""
    live = {0, *roots}
    for i in reversed(range(len(language.next))):
        if i in live:
            live.update(c for _,c,_ in language.next[i])
    ordered = sorted(live)
    ids = {i:k for k,i in enumerate(ordered)}
    arcs = [[(a,ids[b],w) for a,b,w in language.next[i]] for i in ordered]
    finals = [language.finals[i] for i in ordered]
    return [ids[x] for x in roots], arcs, finals


@cache
def four_targets(t, *, counts_only=None, silent=False):
    """Return a trimmed forward DAG and weighted suffix languages.

    .targets is a tuple of (b,Y) labels in the order used by .ways and
    .finals. The last group size is t-1. Physical pegs are 0,1,2,3.
    .edges[j] contains (v,bitmask) with j<v, shared across targets.
    .occupied[j] is the nonzero peg mask of the padded board .boards[j].
    .depth[j] gives its depth in the forward DAG, root 0.
    .ways[j][k] counts *all* completions from j into target k.
    .tail[j] is the suffix automaton node excluding j's own record.
    .finals[u][k] counts ways to stop here at target k; each transition
    (mask,child,weight) in .next[u] has child<u and emits mask.
    With silent=True edges labeled 0 carry no letter; a smaller branching
    factor is obtained by keeping weighted sums as intermediate nodes.
    At t=7 the default counts_only=True omits all suffix letters.
    """
    assert 4 <= t <= 7
    if counts_only is None:
        counts_only = t == 7
    targets = tuple((b,y) for b in range(comb(t,2),comb(t+1,2)+1) for y in (2,3))
    language = Languages(len(targets),silent=silent and not counts_only)
    low = contracted_roots(t,targets,language,counts_only)
    boards, arcs, depth, occ, stops = low_dag(low,language)
    retained = trim_prefix(arcs,t-1)
    assert not set(stops).intersection(retained)
    translate = {i:j for j,i in enumerate(retained)}
    edges = {j:[(translate[k],e) for k,e in arcs[i] if k in translate]
             for i,j in translate.items()}
    after = [None]*len(arcs)
    through = [None]*len(arcs)
    for i in reversed(range(len(arcs))):
        terms = [through[k] for k,_ in arcs[i]]
        if i in stops:
            terms.append(stops[i])
        assert terms
        a = after[i] = language.combine(terms)
        through[i] = (language.prepend(a,occ[i])
                      if not counts_only and occ[i].bit_count()==1 else a)
    raw_roots = [language.expose(after[i]) for i in retained]
    ways = [language._ways[k] for k in raw_roots]
    tail, nxt, finals = downsize(language,raw_roots)
    for k,(b,y) in enumerate(targets):
        n = b+t
        pos = 2*list(fc.splits(n)).index(b)+(y-2)
        assert ways[0][k] == fc.compressed(n)[pos][()]
    return SimpleNamespace(edges=edges, occupied=[occ[i] for i in retained],
        boards=[boards[i] for i in retained], depth=[depth[i] for i in retained],
        targets=targets, ways=ways, tail=tail, next=nxt, finals=finals)





def triangle_words(max_length):
    """All cyclic contiguous factors on the three nonzero pegs."""
    from itertools import permutations
    alphabet = (6,10,12)
    ans = {b""}
    for order in permutations(alphabet):
        w = bytes(order)*(max_length//3+1)
        ans.update(w[:k] for k in range(1,max_length+1))
    return tuple(sorted(ans,key=lambda w:(len(w),w)))


def insertion_tables(t, words=None):
    """Return B[j][D] for t=4..6.

    D is any tuple or bytes of edge masks on pegs 1,2,3. The answer is
    a tuple over b increasing (peg Y=2, c=t-1). All of D must be inserted
    in order. Site j is included, and j uses the indices of four_targets.
    With no words supplied, take the cyclic factors up to length 16 (t=6)
    or 17 (t=4,5). No periodicity is assumed for explicit input.
    """
    assert 4 <= t <= 6
    if words is None:
        words = triangle_words(16 if t==6 else 17)
    requested = tuple(words)
    unique = {bytes(w) for w in requested}
    assert all(e in (6,10,12) for w in unique for e in w)
    suffixes = {b""}
    for w in unique:
        suffixes.update(w[i:] for i in range(len(w)))
    ds = sorted(suffixes,key=lambda w:(len(w),w))
    ids = {w:i for i,w in enumerate(ds)}
    # For each D and occupancy, possible unconsumed suffixes after the site.
    g = four_targets(t,silent=True)
    width = len(g.targets)//2
    assert all(y==2 for _,y in g.targets[::2])
    skip = {}
    for mask in {0,2,4,8}:
        rows = []
        for w in ds:
            terms = []
            for i,e in enumerate(w):
                if mask & e:
                    break
                terms.append(ids[w[i+1:]])
            rows.append(terms)
        skip[mask] = rows
    zero = (0,)*width
    def extend(values,mask):
        if mask.bit_count() >= 2:
            return values
        out = []
        for x,extra in zip(values,skip[mask]):
            if not extra:
                out.append(x)
            else:
                acc = list(x)
                for j in extra:
                    for k,v in enumerate(values[j]):
                        if v:
                            acc[k] += v
                out.append(tuple(acc))
        return out
    table = []
    expanded = {}
    for u,edges in enumerate(g.next):
        out = [list(g.finals[u][::2])] + [[0]*width for _ in ds[1:]]
        for x,v,w in edges:
            key = v,x
            if key not in expanded:
                expanded[key] = extend(table[v],x) if x else table[v]
            for dst,src in zip(out,expanded[key]):
                for k,n in enumerate(src):
                    if n:
                        dst[k] += w*n
        table.append([tuple(a) if any(a) else zero for a in out])
    answer = []
    for j,u in enumerate(g.tail):
        mask = g.occupied[j]
        vals = extend(table[u],mask)
        assert vals[0] == g.ways[j][::2]
        answer.append({w:vals[ids[bytes(w)]] for w in requested})
    return answer


def check_words(t):
    """Compare both encodings, the known words, and real-board DAGs."""
    from count38 import fixed
    a = four_targets(t)
    bgraph = four_targets(t,silent=True)
    assert a.targets == bgraph.targets and a.edges == bgraph.edges
    assert a.ways == bgraph.ways and a.occupied == bgraph.occupied
    def parser(g, k):
        @cache
        def words(i):
            data = {}
            if g.finals[i][k]:
                data[()] = g.finals[i][k]
            for mask,c,w in g.next[i]:
                for rest,n in words(c).items():
                    key = (mask.bit_length()-1,) + rest if mask else rest
                    data[key] = data.get(key,0)+w*n
            return data
        return words
    for k,(b,y) in enumerate(a.targets):
        z = 5-y
        # The extra disk interchanges target and the other auxiliary.
        assert all(bridge(b,t-1)[mu] == bridge(b,t)[rename(mu,(0,1,3,2))]
                   for mu in bridge(b,t-1))
        if t == 7:
            continue
        pa,pb = parser(a,k),parser(bgraph,k)
        actual = pa(a.tail[0])
        expected = fc.halves(b+t)[tuple(middle(b,t-1,y,z))]
        assert actual == expected, (b,y,t)
        swap = (0,z,2 if y==2 else 1,1 if y==2 else 3)
        longer = fc.halves(b+t+1)[tuple(middle(b,t,y,z))]
        assert len(actual) == len(longer)
        assert all(longer[tuple(swap[x] for x in w)] == n for w,n in actual.items())
        if t <= 5:
            real = fixed((b,t-1))
            labels = real.renumber((0,1,y,z))
            ids = {s.rstrip(b"\0"): i for i,s in enumerate(labels)}
            @cache
            def direct(i):
                if not real.edges[i]:
                    return {():1}
                counts = defaultdict(int)
                for v in real.edges[i]:
                    occ = set(labels[v])-{0}
                    token = tuple(occ) if len(occ)==1 else ()
                    for word, n in direct(v).items():
                        counts[token+word] += n
                return counts
        for i,s in enumerate(a.boards):
            x,ywords = pa(a.tail[i]),pb(bgraph.tail[i])
            assert x == ywords and sum(x.values()) == a.ways[i][k]
            if t <= 5:
                assert x == (direct(ids[s]) if s in ids else {}), (b,k,i,s)
        if t <= 5:
            direct.cache_clear()
        pa.cache_clear()
        pb.cache_clear()


def check_insertion(t):
    """Independent mask DP on the untrimmed four-peg boards."""
    from count38 import fixed
    assert 4 <= t <= 5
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


if __name__ == "__main__":
    import time
    for t in range(4,8):
        start = time.perf_counter()
        obj = four_targets(t,silent=True)
        print(t,len(obj.edges),max(obj.depth),len(obj.next),sum(map(len,obj.next)),
              f"{time.perf_counter()-start:.2f}s",flush=True)
        if "--check" in sys.argv:
            check_words(t)
            if t <= 5:
                check_insertion(t)
            print("checked",t,flush=True)
