"use strict";
// Exact lower bounds for the persistent x stack. No solver is used.
// Run check_height_split.py first to verify the small four-peg radii.
const { min, max, ceil } = Math;
const M = 83, N = M+1, INF = 1_000_000_000;
const vector = f => Array.from({length: M+3}, (_,n) => f(n));
function split(prev, ceiling, residual, fixed) {
    const a = [0];
    for (let n = 1; n <= M+2; ++n) {
        let best = INF;
        for (let j = max(0,n-residual); j < n && j <= ceiling; ++j)
            best = min(best, a0(j)+prev[n-j]+a[j]);
        a.push(best);
    }
    function a0(j) { return fixed ? fixed[j] : a[j]; }
    return a;
}
// An INF term omits that construction. In particular, we never need a
// three-peg transfer of 30 or more disks in any minimizing construction.
const phi3 = vector(n => n < 30 ? 2**n-1 : INF);
const phi4 = split(phi3,N+1,N+1), phi5 = split(phi4,N+1,N+1);
const C4 = split(phi3,10,N+1,phi4), A5 = split(phi4,N+1,10,phi5);
const C = vector(n => n ? min(...A5.slice(0,n).map((v,j)=>v+phi5[j]+C4[n-j])) : 0);
const V = vector(n => max(n,2*n-3,4*n-21,8*n-97,16*n-369,32*n-1249));
const E = vector(n => n ? V[n-1]+1 : 0);
const X = vector(n => V[n>>1]+V[n-(n>>1)]);
const J = vector(n => n && n<=M ? ceil((phi4[n+2]-1)/4) : 0);
const D = vector(n => n<=M ? max(E[n],V[n+2]-3) : 0);
// Check every four-peg transfer cost against the explicit increments.
let exponent=0;
for(let n=1;n<=M+2;n++){
    if (n>(exponent+1)*(exponent+2)/2) exponent++;
    if (phi4[n]-phi4[n-1]!==2**exponent) throw Error("four pegs: "+n);
}
for (let n=1; n<=M; n++) {
    if (phi4[n+2] >= INF || C[n] >= INF || C[n] < phi5[n] ||
        !Number.isSafeInteger(C[n]) || (n<=46 && C[n]!==phi5[n]))
        throw Error("construction: "+n);
}

// S_i(m) from height.md, with the terminal state restricted to all exterior.
// No input F_i is needed here: V(g)+S_i(m-g) is enough for this recurrence.
const S = [new Int32Array(N)];
function prepare(horizon) {
    while (S.length <= horizon) {
        const s = S.at(-1), next = new Int32Array(N);
        for (let m=0; m<=M; ++m) {
            let best = INF;
            for (let g=0; g<=m; ++g) {
                let p = V[g]+s[m-g];
                for (let i=0; i<=m-g; ++i) {
                    const t=m-g-i;
                    p = max(p,V[g+i]+s[t]-C[g+i]);
                    best = min(best,p+max(X[m],D[g]+max(X[m-g],J[t]+X[i],J[t]+2*i)));
                }
            }
            next[m]=best;
        }
        S.push(next);
    }
}
const pos = (h,d,p) => (h*N+d)*N+p;
const current = new Int32Array(N**3), after = new Int32Array(N**3);
const award = (e,rho,j) => 64*e-j*phi4[e]+32*max(0,27-e-rho);
function bound(K,rho,b,hi,verbose=false) {
    // b observations after t0 and one last interval. hi bounds the actual
    // number of covers from above, except hi=Infinity, which uses d=0.
    prepare(b);
    const B = hi===Infinity ? award(0,rho,0) :
        max(...phi4.slice(0,11).map((_,e)=>award(e,rho,hi+2)));
    const budget = 32*K-1249-B-1;
    let prev=current, next=after, visited=0;
    prev.fill(0);
    for (let i=0;i<=b;i++) {
        const s=S[i], span=b+1-i;
        let survivors=0;
        next.fill(INF);
        const reserve=vector(d=>{
            if (d>M) return INF;
            let v=span*J[d];
            if (i>0) for(let e=1;e<=min(d,10);e++)
                v=max(v,span*J[d-e]+award(e,rho,i+1)-B);
            return v;
        });
        for (let h=0;h<=K;h++) for(let d=0;d<=K-h;d++) {
            const z=K-h-d, rem=reserve[d];
            if (V[h]+s[d]+rem>budget) continue;
            let left=INF, pop=INF, raw=INF;
            for(let p=0;p<=z;p++) {
                const w=z-p, id=pos(h,d,p);
                let cost=max(prev[id],V[h+p]+s[w+d],V[K-d]-C[z]+s[d]);
                if(cost+rem+E[p]+X[w]>budget) continue;
                for(let l=1;l<w;l++)
                    cost=max(cost,V[h+p+l]-C[p+l]+s[w+d-l]);
                if(i>0) cost=max(cost,V[h]+s[d]+X[w]);
                if(cost+rem+E[p]+X[w]>budget) continue;
                survivors++;
                if(i===b) return {ok:false,i,h,d,p,visited};
                left=min(left,cost+E[p]+max(X[w+d],J[d]+X[w]));
                pop=min(pop,cost+E[p]+J[d]);
                raw=min(raw,cost);
                // Same permanent height, so the barred set is unchanged.
                for(let q=0;q<=z;q++) {
                    const v=z-q, dest=pos(h,d,q);
                    const delta=max(X[w+d],X[v+d],
                        J[d]+X[w]+E[max(0,p-q)],J[d]+X[v]+E[max(0,q-p)]);
                    next[dest]=min(next[dest],cost+delta);
                }
            }
            if (left>budget) continue;
            // An increase in permanent height clears the whole active top.
            for(let r=h+1;r<=K-d;r++) {
                if(pop+E[r-h]>budget) break;
                for(let t=d;t<=K-r;t++) {
                    if(pop+E[r-h]+(span-1)*J[t]>budget) break;
                    for(let q=0;q<=K-r-t;q++) {
                        const dest=pos(r,t,q), newTop=r-h+q, outside=K-r-q;
                        const val=max(left,pop+E[newTop],
                            raw+E[newTop]+max(X[outside],J[d]+X[outside-d]));
                        next[dest]=min(next[dest],val);
                    }
                }
            }
        }
        visited+=survivors;
        if(verbose) console.log(i,survivors);
        if(!survivors) return {ok:true,i,visited};
        [prev,next]=[next,prev];
    }
    throw Error("empty terminal test missing");
}
module.exports={bound,prepare};

function main(){
    const ranges=[];
    for(let b=9;b<=29;b++) ranges.push([b,b,b<12?89:b<15?90:92]);
    ranges.push([30,36,92],[37,Infinity,92]);
    let total=0;
    for(const [b,hi,limit] of ranges){
        let states=0, latest=-1;
        for(let rho=17;rho<=27;rho++){
            const item=bound(limit-rho,rho,b,hi);
            if(!item.ok) throw Error(JSON.stringify({b,hi,limit,rho,item}));
            latest=max(latest,item.i);
            states+=item.visited;
            total++;
        }
        console.log(b,hi,limit,latest,states);
    }
    console.log("Verified",total,"parameter sets.");
}
if (require.main===module) main();
