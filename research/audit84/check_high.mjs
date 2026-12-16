// Second implementation for five or more covers. No imports from the search
// or initial checkers. Use node research/audit84/check_high.mjs from any cwd.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'

const read = name => readFileSync(new URL('../next32/'+name+'_weights.txt', import.meta.url),'ascii')
    .trim().split(/\r?\n/).filter(x=>x && !x.startsWith('#')).map(x=>x.trim().split(/\s+/))

function parse(items) {
    const prices = Object.create(null)
    let sum = 0
    for (const item of items) {
        const [a,v,...tail] = item.split('=')
        assert(!tail.length && !Object.hasOwn(prices,a))
        assert(/^\d+$/.test(v) && +v>0 && Number.isSafeInteger(+v))
        sum += +v
        prices[a] = +v
    }
    // A variable in a row has coefficient at most 369 for capacities,
    // and at most 16 on an entire path. All row arithmetic is exact.
    assert(sum < 1e12)
    return prices
}
const INC = [[2,3],[3,9],[4,21],[8,97],[16,369],[-2,6]]
const capped = (d,m) => d===-2 ? +(m===2) : d===3 ? +(m<=3) : Math.max(0,d-m)
const seq = n=>Array.from({length:n},(_,i)=>i)
const infinity=Number.POSITIVE_INFINITY

// A step represents one interval. Precompute a price for every possible
// non-stationary interval, and add X prices at the instant of observation.
function makeEdges(pattern, high, unit, w) {
    const n = pattern.length
    const present = i => i===0 ? ['h'] : high || i===n ? ['x','o'] : ['x','w','f']
    const layers = seq(n+1).map(i=>({states:present(i),arcs:{},x:Array(16).fill(0)}))
    for(let i=1;i<=n;i++) {
        const neg=pattern[i-1]==='-'
        const pay = k=>w[i+':'+k] ?? 0
        const hi = k=>w[k+i] ?? 0
        const stage = layers[i-1]
        for(let p=1;p<=15;p++) {
            for(const [d] of INC) {
                const key = high ? 'x'+i+'.'+(d===-2?'t':d) : i+':X:'+d
                layers[i].x[p] += (w[key]??0)*capped(d,p)
            }
        }
        for(const a of stage.states) {
            const arcs=[]
            stage.arcs[a]=arcs
            for(const c of layers[i].states) for(let m=0;m<=15;m++) {
                const staticW=neg && a==='w' && c==='w'
                if (m===0 && !staticW) continue // X stays handled in maximal runs
                if (m===1 && (staticW || a==='x' && c==='x')) continue
                let value=m*unit
                const enter=c==='x' && a!=='x'
                const leave=a==='x' && c!=='x'
                const outside=a!=='x' && c!=='x'
                if (high) {
                    if(m===1) {
                        if(enter) value+=hi('w')+2*hi('o')
                        if(leave) value+=hi('u')+hi('o')
                        if(outside) value+=hi('c')
                    }
                    if(outside && m===2) value+=hi('f')
                    if(a!=='x' && m===1) value+=w['r'+i+'.2']??0
                    if(a!=='x' && m<=3) value+=w['r'+i+'.3']??0
                    if(c!=='x' && m===1) value+=w['a'+i+'.2']??0
                    if(c!=='x' && m<=3) value+=w['a'+i+'.3']??0
                    if(enter && m===2) value+=w['d'+i+'.2']??0
                    if(enter) value+=Math.max(4-m,0)*(w['d'+i+'.4']??0)
                } else {
                    if(m===1) {
                        if(i===1 && c!=='x') value+=pay('early:'+c)
                        if(leave) value+=pay('weak')+pay('orient')
                        if(a==='f' && c==='x') value+=pay('weak')+2*pay('orient')+pay('cross')
                        if(a==='x' && c==='f') value+=pay('cross')
                        if(a==='f' && c!=='x') value+=pay('fout')
                        if(outside && c==='o') value+=pay('last')
                    }
                    if(i===1 && c!=='x' && m<=2) value+=pay('early2')
                    for(const [d] of INC) {
                        const rate=pay('L:'+a+':'+d)+pay('R:'+c+':'+d)+pay(a+':'+c+':'+d)
                                  +(enter ? pay('in:'+d) : 0)
                        value+=rate*capped(d,m)
                    }
                }
                arcs.push([c,m,value])
            }
        }
    }
    return layers
}

// Backwards. Positive intervals plus an entire maximal run of zero X moves.
// A run [i,k] containing a chosen gap j must contain [a,t]. This uses no
// recursion on subinterval paths, in contrast with the forward verifier.
function checkPrice(pattern, choices, high, w) {
    const den=high ? 1e7 : 1e6, n=pattern.length
    const dp=makeEdges(pattern,high,den,w)
    for(let i=n;i>=0;i--) {
        const level=dp[i]
        level.best={}
        for(const src of level.states) {
            const score=Array(16).fill(i===n?0:infinity)
            level.best[src]=score
            if(i===n) continue
            for(const [dst,m,price] of level.arcs[src]) {
                const after=dp[i+1].best[dst]
                for(let p=src==='h'?0:1;p+m<=15;p++) {
                    const cost=price+after[p+m]+(dst==='x' ? dp[i+1].x[p+m] : 0)
                    if(cost<score[p]) score[p]=cost
                }
            }
            if(src!=='x') continue
            level.moving=score.slice()
            const runCost=Array(16).fill(0)
            for(let k=i+1;k<=n;k++) {
                for(let p=1;p<=15;p++) runCost[p]+=dp[k].x[p]
                if(choices.some(([a,j,t])=>i<=j && j<k && (i>a || k<t))) continue
                for(let p=1;p<=15;p++) {
                    const option=runCost[p]+(k===n?0:dp[k].moving[p])
                    if(option<score[p]) score[p]=option
                }
            }
        }
    }
    const price=dp[0].best.h[0]+(w.n??0)
    assert(Number.isSafeInteger(price) && price>=16*den, JSON.stringify({pattern,choices,price}))
}

// Sum the mass of the leaves under a uniform choice per interval. Use
// integer leaf counts at a common denominator instead of a recursive tree.
function checkSplits(s, paths) {
    let total=0n
    const seen=new Set(), prefix=new Map()
    const common=seq(s).reduce((a,v)=>a*BigInt(v+1),1n)**BigInt(s)
    for(const path of paths) {
        const active=new Set(['1/'+(s+1)])
        let mass=common, key=''
        for(const [a,j,t] of path) {
            const span=a+'/'+t
            assert(Number.isInteger(j) && a<=j && j<t && active.delete(span))
            if(prefix.has(key)) assert.equal(prefix.get(key),span)
            else prefix.set(key,span)
            mass/=BigInt(t-a)
            active.add(a+'/'+j)
            active.add((j+1)+'/'+t)
            key+='/'+j
        }
        assert(!seen.has(key))
        seen.add(key)
        total+=mass
    }
    for(const k of seen) assert(!prefix.has(k))
    assert.equal(total,common)
}

function highCaps(s,w) {
    const cap={n:55}, den=1e7
    let offset=0
    for(let i=1;i<=s+1;i++) {
        for(const [x,c] of INC) cap['x'+i+'.'+(x===-2?'t':x)]=c
        cap['a'+i+'.2']=6
        cap['a'+i+'.3']=18
        cap['c'+i]=i===s+1 && s<18 ? 3:4
        if(i>=2) {
            cap['u'+i]=cap['w'+i]=2
            cap['r'+i+'.2']=6
            cap['r'+i+'.3']=18
            cap['d'+i+'.2']=5
            cap['d'+i+'.4']=16
            if(i<=s) {
                cap['o'+i]=6
                cap['f'+i]=8
            }
        }
        // Direct maximization over each possible local deficit z.
        const a=w['c'+i]??0, b=w['o'+i]??0
        const theta=s<=14 ? den/2 : s===15 ? den/4 : 0
        offset+=Math.max(...[0,1,2].map(z=>(a+b)*(z-2)-theta*z))
    }
    const base=s<15?86-5*s:s===15?13:30-s
    const bound=Object.entries(w).reduce((v,[k,c])=>v+cap[k]*c,offset)
    const margin=(370+base)*den-bound
    assert(Number.isSafeInteger(margin)&&margin>0)
    return margin
}

function highCheck() {
    const rows=read('high')
    assert(rows.every(([s])=>Number(s)>=8 && Number(s)<=18))
    for(let s=8;s<=18;s++) {
        const paths=[]
        let min=infinity
        for(const [b,marks,...terms] of rows) {
            if(+b!==s)continue
            const w=parse(terms)
            const path=marks.split(',').map(x=>x.split(':').map(Number))
            assert(path.every(a=>a.length===3))
            paths.push(path)
            checkPrice('+'.repeat(s+1),path,true,w)
            min=Math.min(min,highCaps(s,w))
        }
        checkSplits(s,paths)
        console.log('s',s,'rows',paths.length,'min margin',min,'/ 10000000')
    }
}

function mediumCaps(lengths) {
    const cap={n:55}
    const ns=lengths.length
    for (let i=1;i<=ns;i++) {
        const len=lengths[i-1], neg=len<0
        const put=(name,c)=>{cap[i+':'+name]=c}
        for(const [d,c] of INC) put('X:'+d,c)
        for(const [d,c] of INC) {
            if(d<0 || d>8) continue
            for(const side of ['w','f']) {
                if(neg && side==='w')continue
                if(i>1)put('L:'+side+':'+d,c)
                if(i<ns)put('R:'+side+':'+d,c)
            }
        }
        if(i===1) {
            put('early2',len>4?9:18)
            put('early:w',len<3?2:1)
            put('early:f',len<3?2:1)
            continue
        }
        put('in:4',16)
        put('in:-2',5)
        for(const src of 'xwf') for(const dst of i===ns?'x':'xwf') {
            if(src===dst && (src==='x'||neg&&src==='w'))continue
            const prefix=src+':'+dst+':'
            put(prefix+2,src==='f' && dst==='f' && len===-2?0:1)
            put(prefix+4,9); put(prefix+8,49); put(prefix+'-2',3)
        }
        if(neg)put('cross',len===-1?2:1)
        else if(i===ns) {
            put('last',len===1?3:2)
            put('orient',len===1?4:2)
            put('f:o:2',len===1?2:0)
            put('x:o:2',2)
        } else {
            put('weak',len===1?3:2)
            put('fout',len===1?2:1)
        }
    }
    return cap
}

// Each choice reserves two or three consecutive virtual transfers. Search
// all valid ways of selecting them from left to right, no overlap.
const pair=[[18,15,14,13],[15,12,9,8],[14,9,7,6],[13,8,6,5]]
function savings(upper,disks,i=0){
    if(i>=upper.length)return 0
    const len=upper[i], next=upper[i+1]
    const single=disks===6 ? ([0,10,7,4,3][len]??0) : Math.max(3-len,0)
    let result=savings(upper,disks,i+1)
    if(single)result=Math.max(result,single+savings(upper,disks,i+2))
    if(disks===6 && len<=4 && next<=4)
        result=Math.max(result,pair[len-1][next-1]+savings(upper,disks,i+3))
    return result
}

function mediumCheck(){
    const table=new Map()
    for(const [tag,gap,...terms] of read('five_seven')){
        const w=parse(terms)
        assert(1<=+gap && +gap<tag.length && Number.isInteger(+gap))
        checkPrice(tag,[[1,+gap,tag.length]],false,w)
        const key=tag+'/'+gap
        assert(!table.has(key))
        table.set(key,Object.entries(w))
    }
    const used=new Set()
    for(let b=5;b<=7;b++){
        let min=infinity, count=0
        for(let i=0;i<4**b;i++) for(const first of [1,3,5]){
            const obs=[first], hi=[first===5?Infinity:first+1]
            let id=i
            for(let j=0;j<b;j++){
                const g=1+id%4
                id=Math.floor(id/4)
                hi.push(g===4?Infinity:g)
                if(g===3 || g===4) obs.push(2-g,2)
                else obs.push(g)
            }
            const h=Math.min(...[hi.slice(1),hi.slice(0,b)].map(x=>x.reduce((a,t)=>a+t)))
            const delta=Math.max((h<=16?160:96)-5*(b+2)+savings(hi,3),
                                   192-17*(b+2)+savings(hi,6))
            const cap=mediumCaps(obs)
            const tag=obs.map(x=>x<0?'-':'+').join('')
            for(let j=1;j<obs.length;j++) {
                const key=tag+'/'+j
                used.add(key)
                let total=0
                for(const [label,price] of table.get(key)) total+=cap[label]*price
                const margin=(370+delta)*1e6-total
                assert(Number.isSafeInteger(margin) && margin>0)
                min=Math.min(min,margin)
                count++
            }
        }
        console.log('b',b,'tests',count,'min margin',min,'/ 1000000')
    }
    assert.equal(table.size,used.size)
}
highCheck()
mediumCheck()
