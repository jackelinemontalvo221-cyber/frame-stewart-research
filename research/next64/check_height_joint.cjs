"use strict";
// Four-peg paths for 10 virtual disks across two adjacent short blocks.
const n = 10, size = 4**n, profiles = 2**n, limit = 148;
function support(still,free) {
    return Array.from({length:profiles},(_,mask) => {
        let p=0;
        for (let i=0;i<n;i++)
            p |= (mask>>i & 1 ? free : still) << (2*i);
        return p;
    });
}

function distances(sources,starts) {
    // Bucketed shortest paths. Values above 147 are dispensable.
    const buckets=Array.from({length:limit},()=>[]);
    const D=new Uint8Array(size).fill(limit);
    sources.forEach((v,i)=>{
        if (starts[i]<D[v]) {
            D[v]=starts[i];
            buckets[starts[i]].push(v);
        }
    });
    for (let k=0;k<limit-1;k++) for (const p of buckets[k]) {
        if (D[p]!==k) continue;
        let seen=0;
        for (let i=0;i<n && seen!==15;i++) {
            const a=(p>>(2*i)) & 3;
            if (seen & (1<<a)) continue;
            seen |= 1<<a;
            for (let b=0;b<4;b++) if (!(seen & (1<<b))) {
                const v=p+((b-a)<<(2*i));
                if (D[v]>k+1) {
                    D[v]=k+1;
                    buckets[k+1].push(v);
                }
            }
        }
    }
    return D;
}

function verify() {
    const first=support(2,3),second=support(2,1);
    function pair(start) {
        const fromTower=distances([start],[0]);
        const d=distances(first,first.map(p=>fromTower[p]));
        return second.map(p=>d[p]);
    }
    const outside=pair(0),free=pair(size-1);
    const fromSecond=distances(second,outside);
    let worst=0;
    for (const a of [0,1,3]) for (const b of [0,1,3]) if (a!==b) {
        const third=support(a,b);
        for (const back of [outside,free]) {
            const cost=Math.min(...third.map((p,i)=>fromSecond[p]+back[i]));
            worst=Math.max(worst,cost);
        }
    }
    if (worst!==106) throw Error("unexpected cost: "+worst);
    console.log("Two short blocks, 10 virtual disks: cost <= 106, saving >= 41.");
    return 3*49-worst;
}

module.exports={verify};
if (require.main===module) verify();
