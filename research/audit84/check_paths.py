"""Independent reverse dynamic program for the old-disk inequalities in paths.md.

Run with python -B research/audit84/check_paths.py. The only reused functions
generate new-disk length cases / budgets, audited separately in check_new.py.
Inputs for the old disks are the nine text files of integer multipliers.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1] / "next32"
LONG = {
    "A": ((7, 17, 7, 16), "35-579-35-579", 134),
    "B": ((15, 9, 15, 16), "579-57-579-579", 134),
    "C": ((15, 25, 15, 16), "579-579-579-579", 124),
}
STILL = {
    "A": ((7, 9, 7, 9, 1), "35-57-35-57-0", 119),
    "B": ((13, 13, 13, 13, 1), "579-579-579-579-0", 107),
}
DEN = 10**7
SIGN_DEN = 10**6


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def load(name):
    for line in (ROOT / (name+"_weights.txt")).read_text(encoding="ascii").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        terms, weights, n = [], {}, None
        for token in line.split():
            if "=" not in token:
                terms.append(token)
                continue
            key, value = token.split("=")
            value = int(value)
            require(value > 0, key)
            if key == "n":
                require(n is None, token)
                n = value
                continue
            step, key = re.fullmatch(r"(\d+)[.:]?([A-Za-z].*)", key).groups()
            if ":" in key:
                # Map the + / - table into the notation of two-66.md.
                fields = key.split(":")
                t = fields[-1]
                if fields[0] == "early":
                    key = "early"+t.upper()
                else:
                    mark = {"2": "one", "-2": "two"}.get(t, t)
                    if fields[0] in ("L", "R"):
                        key = ("out" if fields[0]=="L" else "in")+fields[1].upper()+mark
                    elif fields[0] == "X":
                        key = "X"+mark
                    elif fields[0] == "in":
                        key = "toX"+t.removeprefix("-")
                    else:
                        key = "".join(fields[:2]).upper()+("" if mark=="one" else mark)
            pair = int(step), key
            require(pair not in weights, token)
            weights[pair] = value
        yield terms, weights, n or 0


def cuts(p, code):
    plan = tuple(() if x == "0" else tuple(map(int, x)) for x in code.split("-"))
    require(len(plan) == len(p) and min(p) >= 1 and all(plan[1:-1]), p, code)
    require(plan[0] or plan[1][0] == 1, p, code)
    result = [(-1, 0)]
    for b, steps in enumerate(plan):
        if steps:
            require(steps[0] in ((3,5) if b in (0,len(p)-1) else (1,3,5)), code)
            require(steps == tuple(range(steps[0], steps[-1]+1, 2)), code)
            require(steps[-1] == 1 or p[b]-steps[-1] >= 2-(b==len(p)-1), p, code)
            result.extend((b, s) for s in steps)
    return result + [(len(p), 0)]


def intervals(p, code, merges=None):
    obs = cuts(p, code)
    for (b,s), (c,t) in zip(obs, obs[1:]):
        kind = ("inner" if c==b else "start" if c==0 else "early" if b==-1
                else "finish" if b==len(p)-1 else "last" if c==len(p) else "between")
        branch = merges[b-1] if merges and kind=="between" and b in (1,2) else None
        yield kind, p[max(b,0)]-s, t-1, branch


def terms(segment):
    """Yield (column, cap, predicate, statistic) for a length-qualified edge."""
    kind, left, right, merge = segment
    signed = kind in ("+", "-")
    inner = kind in ("inner", "-")
    first = kind in ("early", "start")
    last = kind in ("finish", "last")
    # A signed first/last interval uses the same local rules as a positive one.
    sources = "H" if first else "XWF"
    targets = "XO" if last else "XWF"
    for suffix, cap in (("one",3), ("3",9), ("4",21), ("8",97), ("16",369), ("two",6)):
        yield "X"+suffix, cap, "*X", "p"+suffix
        if suffix=="two":
            continue
        for z in "WF":
            if inner and z=="W":
                continue
            if not first and not (z=="W" and kind=="finish"):
                yield "out"+z+suffix, cap, z+"*", suffix
            if not last and not (z=="W" and kind=="start"):
                yield "in"+z+suffix, cap, "*"+z, suffix
    if first:
        if kind=="start":
            yield "preF", 1, "HF", "one"
        else:
            yield "early2", (9 if left>=5 else 18), "HW HF", "few"
            for v in "WF":
                yield "early"+v, 1+(left<3), "H"+v, "one"
        return
    for u,v in product(sources,targets):
        uv = u+v
        if uv=="XX" or (uv=="WW" and inner):
            continue
        if v=="O":
            yield uv, (0 if right==-2 and u=="F" and left>=1 else 2), uv, "one"
            continue
        yield uv, int(not (inner and signed and left==2 and uv=="FF")), uv, "one"
        for stat, cap in (("two",3), ("4",9), ("8",49), ("16",209)):
            yield uv+stat, cap, uv, stat
    for stat, cap in (("2",5), ("4",16), ("8",84), ("16",340)):
        yield "toX"+stat, cap, "FX WX", stat if stat!="2" else "two"
        if not last:
            yield "fromX"+stat, cap, "XF XW", stat if stat!="2" else "two"
    if signed:
        if inner:
            yield "cross", 1+(left==1), "FX XF", "one"
        else:
            yield "weak", 2+(left==0), "FX XF XW", "one"
            yield "fout", 1+(left==0), "FF FW", "one"
        return
    if inner:
        yield "ax", 1, "FX XF", "one"
        yield "xw", 1, "XW WX", "one"
        yield "aw", 1, "FW WF", "one"
    if kind=="between":
        if left>=2:
            yield "orientl", 2, "FX FX XW XF", "one"
        if right>=2:
            yield "orientr", 2, "XF XF WX FX", "one"
        if min(left,right)>=2:
            yield "or", 1, "FX XF", "one"
            yield "or", 1, "FF", "two"
            if left>=4:
                yield "joint", 2, "FX WW XW", "one"
                yield "joint", 2, "FW", "two"
            if right>=4:
                yield "joint2", 2, "XF WW WX", "one"
                yield "joint2", 2, "WF", "two"
        if merge is not None:
            yield "merge", (3690,320,180)[merge], "**", "merge"
            yield "four8", 31, "WW", "four"
            if merge==2:
                yield "large", -21, "**", "large"
    if kind=="last":
        yield "last", 2+(left==0), "FO WO", "one"
        if left>=2 or right==-2:
            yield "ord" if right!=-2 else "orient", 2+2*(left==0), "FX FX XO", "one"


def allowed(segment, uv, split):
    kind, left, right, _ = segment
    fixed = uv=="XX" or (kind in ("-", "inner") and uv=="WW")
    zero = fixed and not (split and uv=="XX")
    zero |= (uv=="HW" and kind=="start") or (uv=="WO" and kind=="finish")
    direct = not fixed
    if kind=="inner" and uv=="FF":
        direct = False
    if kind in ("between", "last") and "X" not in uv:
        if left>=2 and uv.startswith("F") or right>=2 and uv.endswith("F"):
            direct = False
    return (*((0,) if zero else ()), *range(1 if direct else 2,16))


def statistic(tag, m):
    if tag=="one": return m==1
    if tag=="two": return m==2
    if tag=="few": return m<=2
    if tag=="3": return m<=3
    return max(0,int(tag)-m)


def prices(segment, w):
    """Compile a price vector per endpoint pair, indexed by moves or by prefix."""
    by_pair = {u+v: [0]*16 for u,v in product("HXWF","XWFO")}
    at_x, caps = [0]*16, {}
    for key, cap, pairs, stat in terms(segment):
        if key not in w:
            continue
        require(caps.setdefault(key,cap)==cap,key)
        if stat in ("merge","large","four"):
            continue
        if stat.startswith("p"):
            vectors, stat = [at_x], stat[1:]
        else:
            vectors = [v for pat in pairs.split() for uv,v in by_pair.items()
                       if all(a=="*" or a==b for a,b in zip(pat,uv))]
        for v in vectors:
            for m in range(16):
                v[m] += statistic(stat,m)*w[key]
    require(set(caps)==set(w),segment,set(w)-set(caps))
    return at_x, by_pair, sum(w[k]*cap for k,cap in caps.items())


def merge_fee(w, branch, uv, p, m):
    if branch is None or uv[0] not in "XW":
        return 0
    # For WW use the lesser cost of including the disk in the reconstructed
    # tower and transferring it externally. These alternatives are exhaustive.
    if uv[0]!="X" and uv not in ("WX","WW"):
        return 0
    z = int(uv[0]!="X" or m>0)
    cost = ((10,1,1)[branch]*(16-p) - (31,8,15)[branch]*z)*w.get("merge",0)
    cost -= z*w.get("large",0)
    if uv=="WW":
        cost = min(cost,max(0,8-m)*w.get("four8",0))
    return cost


def reverse(segments, split, weights, n, denominator):
    end = len(segments)
    require(0<=split<end and all(1<=i<=end for i,_ in weights), split)
    # The terminal cost moves the entire required single-disk lower bound to
    # the left. The backward minimum then has to be nonnegative at (H,0).
    terminal = [denominator*(q-16) for q in range(16)]
    suffix = {"X": terminal, "O": terminal}
    fixed = terminal.copy()
    bound = 55*n
    for i in range(end,0,-1):
        segment = segments[i-1]
        w = {k:v for (j,k),v in weights.items() if j==i}
        at_x, cost, charge = prices(segment,w)
        bound += charge
        fixed = [x+y for x,y in zip(fixed,at_x)]
        suffix["X"] = [x+y for x,y in zip(suffix["X"],at_x)]
        previous = {}
        merge = segment[3]
        for u in ("H" if i==1 else "XWF"):
            a = [10**30]*16
            for v, values in suffix.items():
                uv = u+v
                steps = allowed(segment,uv,i==split+1 and split>0)
                for m in steps:
                    fee = cost[uv][m]
                    for p in range(16-m if i>1 else 1):
                        t = fee+values[p+m]
                        if merge is not None:
                            t += merge_fee(w,merge,uv,p,m)
                        if t < a[p]:
                            a[p] = t
            previous[u] = a
        if i==1:
            if split:
                require(all(n+f+v>=0 for f,v in zip(cost["HX"][1:],fixed[1:])),split,"fixed")
            require(n+previous["H"][0]>=0,segments,split,"minimum",n+previous["H"][0])
        suffix = previous
    return bound


def explicit(name):
    groups = defaultdict(dict)
    count = 0
    for (pattern,code,split),w,n in load(name):
        p = tuple(map(int,pattern if name=="three13" else pattern.split(",")))
        require(len(p)==(4 if name.startswith("two") else 5), p)
        j = int(split)
        segs = list(intervals(p,code))
        rows = groups[p,code]
        require(j not in rows, name,p,code,j)
        rows[j] = reverse(segs,j,w,n,DEN)
        count += 1
    print(f"{name}: {count} rows, {len(groups)} plans")
    result = []
    for (p,code), rows in groups.items():
        require(set(rows) in ({0},set(range(1,len(cuts(p,code))-1))), name,p,code)
        result.append((p,max(rows.values())))
    return result


def grids(name, plans, cases):
    gaps = []
    for lengths,budget in cases:
        bound = min(cost for p,cost in plans if len(p)==len(lengths)
                    and all(x<=y for x,y in zip(p,lengths)))
        gaps.append(DEN*(370+budget)-bound)
        require(gaps[-1]>0, name,lengths,budget,bound)
    print(f"{name}: {len(gaps)} bins, min gap {min(gaps)}/{DEN}")


def exceptional(name):
    long = name=="two_long"
    data = LONG if long else STILL
    gaps = {}
    for (tag,a,b),w,n in load(name):
        p,code,budget = data[tag]
        branch = (int(a),int(b))
        segs = list(intervals(p,code,branch if long else None))
        upper = reverse(segs,0,w,n,DEN)
        key = tag,branch
        require(key not in gaps,key)
        gaps[key] = DEN*(370+budget)-upper
    want = list(product(range(3),repeat=2)) if long else [(0,0)]
    require(set(gaps)==set(product(data,want)) and min(gaps.values())>0,name)
    print(f"{name}: {len(gaps)} rows, min gap {min(gaps.values())}/{DEN}")


def sign_steps(p):
    # Positive lengths include the observation itself. A gap within a block
    # spans either one or two moves. A zero here means a one-move lower bound.
    vals = [("early",p[0],-2,None)]
    for i,x in enumerate(p[1:],1):
        for distance in {1:(), 2:(), 3:(1,), 4:(2,), 5:(2,1), 6:(2,2)}[x]:
            vals.append(("-",distance,-2,None))
        vals.append(("last" if i==len(p)-1 else "+",int(x>=2),-2,None))
    return vals


def signed(name, total_cases):
    # Price each row once using the weakest lengths, then update only caps
    # that change in a stronger length bin. Edge prices are unchanged.
    table = defaultdict(list)
    for (shape,split),w,n in load(name):
        j = int(split)
        require(shape.count("+")==total_cases and shape[0]==shape[-1]=="+"
                and set(shape)<=set("+-") and j>0, shape)
        segs = [("early",1,-2,None)]+[(s,int(s=="-"),-2,None) for s in shape[1:-1]]
        segs.append(("last",0,-2,None))
        bound = reverse(segs,j,w,n,SIGN_DEN)
        table[shape,j].append((bound,w))
    print(f"{name}: {sum(map(len,table.values()))} rows")
    return table


def sign_bound(table, p):
    segs = sign_steps(p)
    shape = "".join("-" if k=="-" else "+" for k,*_ in segs)
    end = len(segs)

    def adjust(bound,w):
        def pay(index, *names):
            return sum(w.get((index,key),0) for key in names)
        if p[0]>=3:
            bound -= pay(1,"earlyW","earlyF")
        if p[0]>=5:
            bound -= 9*pay(1,"early2")
        for i,(kind,length,_,_) in enumerate(segs,1):
            if kind=="-" and length==2:
                bound -= pay(i,"cross","FF")
            if kind=="+" and length:
                bound -= pay(i,"weak","fout")
        if p[-1]>=2:
            bound -= pay(end,"last")+2*pay(end,"orient","FO")
        return bound

    return max(min((adjust(b,w) for b,w in table[shape,j]),default=10**30)
               for j in range(1,end))


def sign_grids(four_budget, savings):
    small = signed("three66",4)
    four = signed("four_all",5)
    short_gaps, coarse, fine = [],[],[]
    for p in product((1,3,5),*(range(1,5),)*3):
        upper = [{1:2,3:4,5:99}[p[0]]] + [x if x<4 else 99 for x in p[1:]]
        r = 10 if sum(upper)<=12 else 11 if sum(upper[1:])<=6 else 12
        goal = 119 + 16*(14-r) + savings([min(5,x) for x in upper],3)
        short_gaps.append(SIGN_DEN*(370+goal)-sign_bound(small,p))
    for p in product((1,3,5),*(range(1,5),)*4):
        margin = SIGN_DEN*(370+four_budget(p,4))-sign_bound(four,p)
        if margin>0:
            coarse.append(margin)
        else:
            for q in product(*[(4,5,6) if x==4 else (x,) for x in p]):
                fine.append(SIGN_DEN*(370+four_budget(q,6))-sign_bound(four,q))
    for label,gaps in zip(("three_small","four coarse","four refined"),(short_gaps,coarse,fine)):
        require(min(gaps)>0,label)
        print(f"{label}: {len(gaps)} bins, min gap {min(gaps)}/{SIGN_DEN}")


def main():
    sys.path.insert(0,str(ROOT))
    from check_two_all import cases as two
    from check_three13 import cases as thirteen
    from check_three_many import cases as many
    from check_three_86 import cases as eight_six
    from check_four_all import budget
    from check_short_62 import savings
    groups = explicit("two_66")+explicit("two_all")
    grids("two_all",groups,((p,b) for _,p,b in two()))
    exceptional("two_long")
    exceptional("three_still")
    for name,cases in (("three13",thirteen),("three_many",many),("three_86",eight_six)):
        grids(name,explicit(name),cases())
    sign_grids(budget,savings)


if __name__=="__main__":
    main()
