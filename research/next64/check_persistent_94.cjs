"use strict";
// Future visits and a single shifted observation. Based on check_persistent_extra.cjs.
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
const J = vector(n => n ? ceil((phi4[n+2]-1)/4) : 0);
// A tower ending on two other pegs. Add up to five large disks.
const D = vector(n => {
    let d = E[n];
    for (let j=1; j<=5 && n+j<=M+2; j++)
        d = max(d, V[n+j]-(2**j-1));
    return d;
});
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

// R counts all disks leaving x at least once, with at most two
// exterior pegs in the final position. T is a tower-to-tower bound.
const T = vector(n => n ? 2*V[n-1]+1 : 0);
const R = vector(n => {
    if (n===0 || n>M) return 0;
    let split=INF, pivot=INF;
    for (let j=0; j<=n; j++)
        split=min(split,D[j]+2*E[n-j]);
    for (let c=0; c<n; c++) {
        const h=n-1-c;
        pivot=min(pivot,
            2+max(V[n-1],D[h]+T[c])+V[c],
            1+max(V[n-1],T[h]+D[c])+X[c]);
    }
    return max(E[n],split,pivot);
});
const Y = vector(n => max(X[n],min(...D.slice(0,n+1).map((v,j)=>v+2*(n-j)))));

// F and S refer to arbitrary chosen subsets. S additionally requires
// that all the disks in the subset be outside x at the right endpoint.
const S=[new Int32Array(N)], F=[new Int32Array(N)];
function prepare(horizon) {
    while (S.length<=horizon) {
        const s=S.at(-1), f=F.at(-1);
        const nextS=new Int32Array(N).fill(INF);
        const nextF=new Int32Array(N).fill(INF);
        for (let m=0; m<=M; m++) {
            for (let g=0; g<=m; g++) for (let a=0; a<=g; a++) {
                let p=max(f[m],V[g]+s[m-g]);
                for (let i=0; i<=m-g; i++) {
                    const t=m-g-i;
                    p=max(p,V[g+i]+s[t]-C[a+i]);
                    nextF[m]=min(nextF[m],p+R[a]+max(X[m-g],J[t]+Y[i]));
                    if (a===g)
                        nextS[m]=min(nextS[m],p+max(X[m],
                            D[g]+max(X[m-g],J[t]+X[i],J[t]+2*i)));
                }
            }
            if (m && nextF[m]>nextF[m-1]+32)
                throw Error("padding increment");
        }
        S.push(nextS);
        F.push(nextF);
    }
}
const pos = (h,d,p) => (h*N+d)*N+p;
const current = new Int32Array(N**3), after = new Int32Array(N**3);
const award = (e,rho,j) => 64*e-j*phi4[e]+32*max(0,27-e-rho);
function firstGain(e) {
    let s=0;
    for(let u=1;u<=e;u++)
        s=max(s,2*(phi4[e]-phi4[e-u])-3*(2**u-1));
    return s;
}

function longPrefix(m,b) {
    const G=[0];
    for(let j=0;j<b;j++) {
        let best=INF;
        const s=S[j];
        for(let g=0;g<=m;g++) for(let a=0;a<=g;a++) {
            let p=max(G[j],V[g]+s[m-g]);
            for(let y=0;y<=m-g;y++) {
                const t=m-g-y;
                p=max(p,V[g+y]+s[t]-C[a+y]);
                const lower=p+R[a]+max(X[m-g],J[t]+Y[y]);
                if(lower>=best) continue;
                if(j>0) {
                    best=lower;
                    continue;
                }
                // On the first block, charge the other free peg at step two.
                for(let f=0;f<=m-g;f++) {
                    const q=max(p,V[g]+V[f]);
                    best=min(best,q+R[a]+max(V[f]+V[m-g-f],J[t]+Y[y]));
                }
            }
        }
        G.push(best);
    }
    return G;
}

function bound(K,rho,b,hi=b,mode="ordinary") {
    // b observations after t0 and one last interval. hi bounds the actual
    // number of covers from above, except hi=Infinity, which uses d=0.
    prepare(b);
    if(mode!=="ordinary" && rho===27) throw Error("padding not allowed in first-block cases");
    const G=mode==="long" ? longPrefix(K,b) : new Int32Array(b+1);
    const gain=e=>mode==="short" ? firstGain(e) : 0;
    const B = hi===Infinity ? award(0,rho,0) :
        max(...phi4.slice(0,11).map((_,e)=>award(e,rho,hi+2)+gain(e)));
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
                v=max(v,span*J[d-e]+award(e,rho,i+1)+(i>=2?gain(e):0)-B);
            return v;
        });
        for (let h=0;h<=K;h++) for(let d=0;d<=K-h;d++) {
            const z=K-h-d, rem=reserve[d];
            if (V[h]+s[d]+rem>budget) continue;
            let left=INF, pop=INF, raw=INF;
            for(let p=0;p<=z;p++) {
                const w=z-p, id=pos(h,d,p);
                let cost=max(G[i],F[i][K],prev[id],V[h+p]+s[w+d],V[K-d]-C[z]+s[d]);
                if(cost+rem+R[p]+X[w]>budget) continue;
                for(let l=1;l<w;l++)
                    cost=max(cost,V[h+p+l]-C[p+l]+s[w+d-l]);
                if(i>0) cost=max(cost,V[h]+s[d]+X[w]);
                if(cost+rem+R[p]+X[w]>budget) continue;
                if(cost+R[p]+X[w+d]+(span-1)*J[d]>budget) continue;
                let tails=INF;
                for(let a=0;a<=w;a++) tails=min(tails,reserve[d+w-a]+Y[a]);
                if(cost+R[p]+tails>budget) continue;
                survivors++;
                if(i===b) return {ok:false,i,h,d,p,visited};
                left=min(left,cost+R[p]+max(X[w+d],J[d]+X[w]));
                pop=min(pop,cost+E[p]+J[d]);
                raw=min(raw,cost);
                // Same permanent height, so the barred set is unchanged.
                for(let q=0;q<=z;q++) {
                    const v=z-q, dest=pos(h,d,q);
                    const delta=max(X[w+d],X[v+d],
                        J[d]+X[w]+D[max(0,p-q)],J[d]+X[v]+D[max(0,q-p)]);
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
                            raw+R[newTop]+max(X[outside],J[d]+X[outside-d]));
                        next[dest]=min(next[dest],val);
                    }
                }
            }
        }
        visited+=survivors;

        if(!survivors) return {ok:true,i,visited};
        [prev,next]=[next,prev];
    }
    throw Error("empty terminal test missing");
}
module.exports={bound,prepare};
if (require.main===module) {
    let total=0;
    for(let b of [...Array.from({length:22},(_,j)=>9+j),37]){
        const hi=b===30?36:b===37?Infinity:b;
        let count=0, depth=0, cases=0;
        for(let rho=17;rho<=27;rho++){
            const modes=(rho===22 && b<=10) ? ["short","long"] : ["ordinary"];
            for(const mode of modes) {
                const result=bound(94-rho,rho,b,hi,mode);
                if(!result.ok) throw Error(JSON.stringify({b,hi,rho,mode,result}));
                count+=result.visited;
                depth=max(depth,result.i);
                cases++;
            }
        }
        total+=cases;
        console.log(b,hi,cases,depth,count);
    }
    if(total!==255) throw Error("case count");
}
