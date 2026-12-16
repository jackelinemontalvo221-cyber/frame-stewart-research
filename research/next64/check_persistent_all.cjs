"use strict";
// Check persistent-all.md. Rebuild the interval tables from check_persistent_100.cjs.
// Run check_height_split.py and ../next/check_virtual_six.py first.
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
const J = vector(n => n>M ? 0 : n ? ceil((phi4[n+2]-1)/4) : 0);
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
        split=min(split,max(D[j]+2*E[n-j],E[n]+n-j));
    for (let c=0; c<n; c++) {
        const h=n-1-c;
        pivot=min(pivot,
            2+max(V[n-1],D[h]+T[c])+V[c],
            1+max(V[n-1],T[h]+D[c])+X[c]);
    }
    return max(E[n],split,pivot);
});
const Y = vector(n => max(X[n],min(...D.slice(0,n+1).map((v,j)=>v+2*(n-j)+max(0,n-j-4)))));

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
                            D[g]+max(X[m-g],J[t]+X[i],J[t]+2*i+max(0,i-4))));
                }
            }
            if (m && nextF[m]>nextF[m-1]+32)
                throw Error("padding increment");
        }
        S.push(nextS);
        F.push(nextF);
    }
}
// No disk in the selected group stays at x for this entire interval.
function cross(a,u,n) {
    let best=INF;
    for(let j=max(0,a+u-n);j<=min(a,u);j++) {
        const c=n-a-u+j, other=2*c+max(0,c-4);
        best=min(best,max(
            E[a]+E[u]+other,
            max(E[a]+j,D[a-j]+2*E[j],R[a])+D[u-j]+other,
            max(E[u]+j,D[u-j]+2*E[j],R[u])+D[a-j]+other
        ));
    }
    return best;
}
const crossData=vector(n=>vector(a=>vector(u=>a<=n&&u<=n?cross(a,u,n):INF)));
const cube=()=>Array.from({length:N},(_,m)=>
    Array.from({length:m+1},()=>new Int32Array(m+1).fill(INF)));
function edgeTables(J) {
    const forward=cube(), stay=cube();
    for(let m=0;m<=M;m++) for(let p=0;p<=m;p++) for(let u=0;u<=m;u++) {
        let best=INF;
        for(let n=max(p,u);n<=m;n++) {
            const t=m-n;
            best=min(best,J[t]+max(crossData[n][p][u],R[p]+Y[n-p],R[u]+Y[n-u]));
        }
        forward[m][p][u]=max(best,R[p]+X[m-p],R[u]+X[m-u]);
        stay[m][p][u]=p&&u?min(forward[m][p][u],stay[m-1][p-1][u-1]):forward[m][p][u];
    }
    return {forward,stay};
}
const W=vector(n=>n<=M?(phi4[n+1]-1)/2:0);
const JA=vector(n=>n>M?0:max(J[n],min(...W.slice(0,n+1).map((v,f)=>2*v+W[n-f]))));
const JB=vector(n=>n>M?0:max(JA[n],min(...W.slice(0,n+1).map((v,f)=>
    max(2*v+W[n-f],v+JA[n])))));
const rates=[null,null,J,JA,JB];
// Use the same cut between the first and second moves for each level.
function splitBlock(simple,rate) {
    const strong=edgeTables(rate);
    for(let m=0;m<=M;m++) for(let p=0;p<=m;p++) for(let u=0;u<=m;u++) {
        let bestS=INF, bestF=INF;
        for(let g=0;g<=m;g++) {
            const n=m-g, c0=simple.stay[m][g][u], c1=simple.forward[m][g][u];
            const v0=D[max(0,p-g)], v1=D[max(0,g-p)], r0=D[max(0,g-u)];
            const s=max(v0,v1);
            if(c0+s>=bestS && min(c1+s,c0+max(R[p],R[g]))>=bestF) continue;
            for(let f=0;f<=(n>>1);f++) {
                const z=V[f]+V[n-f], a0=max(v0,v1+V[f]), a1=max(R[p],R[g]+V[f]);
                const b0=max(c0,z+r0), b1=max(c1,z+R[g]);
                bestS=min(bestS,a0+b0);
                bestF=min(bestF,a0+b1,a1+b0);
            }
        }
        strong.forward[m][p][u]=max(strong.forward[m][p][u],bestF);
        strong.stay[m][p][u]=max(strong.stay[m][p][u],bestS);
    }
    return strong;
}
const edges=[null,null,edgeTables(J)];
for(let l=3;l<=4;l++) edges.push(splitBlock(edges[l-1],rates[l]));

// Compile the monotone map G_i -> G_(i+1) for each ordinary or long block.
// Candidate costs have the form max(G_i,q) + w.
const prefixTables=new Map();
function prefix(j,long) {
    const key=2*j+Number(long);
    if(prefixTables.has(key)) return prefixTables.get(key);
    const cap=1600, row=new Int32Array(cap+1).fill(INF), s=S[j];
    for(let g=0;g<=M;g++) for(let a=0;a<=g;a++) {
        let p=V[g]+s[M-g];
        for(let y=0;y<=M-g;y++) {
            const t=M-g-y;
            p=max(p,V[g+y]+s[t]-C[a+y]);
            const r=R[a]+max(X[M-g],J[t]+Y[y]);
            if(p+r>cap) continue;
            if(!long) {
                row[p]=min(row[p],r);
                continue;
            }
            for(let f=0;f<=M-g;f++) {
                const q=max(p,V[g]+V[f]+(j?V[M-g-f]:0))-V[f];
                const w=V[f]+R[a]+max(V[f]+V[M-g-f],J[t]+Y[y]);
                if(q<=cap) row[q]=min(row[q],w);
            }
        }
    }
    let best=INF;
    for(let v=0;v<=cap;v++) {
        best=min(best,row[v]);
        row[v]=min(cap,v+best);
    }
    for(let v=cap-1;v>=0;v--) row[v]=min(row[v],row[v+1]);
    prefixTables.set(key,row);
    return row;
}

// Guaranteed savings on the first len blocks. Only upper bounds 2 and 3
// are marked. All unmarked upper bounds are Infinity.
function savings(e,hi,len) {
    const dp=[0];
    for(let j=1;j<=len;j++) {
        const l=hi[j-1];
        let best=dp[j-1];
        if(l<Infinity) {
            for(let u=1;u<=e;u++) {
                const save=2*(phi4[e]-phi4[e-u])-(l+1)*(2**u-1);
                best=max(best,save+dp[max(0,j-2)]);
            }
        }
        if(e===6 && j>=2 && max(l,hi[j-2])===2)
            best=max(best,12+dp[max(0,j-3)]);
        if(e===6 && j>=3 && max(l,hi[j-2],hi[j-3])===2)
            best=max(best,19+dp[max(0,j-4)]);
        dp.push(best);
    }
    return dp.at(-1);
}

// Consecutive entries for legal triples only.
let size=0;
const offsets=Array.from({length:N},(_,h)=>Array.from({length:N-h},(_,d)=>{
    const base=size;
    size+=N-h-d;
    return base;
}));
const pos=(h,d,p)=>offsets[h][d]+p;
const layers=Array.from({length:18},()=>[new Int32Array(size),new Int32Array(size)]);
const amount=(e,j)=>64*e-j*phi4[e];
const virtual=(hi,len,j)=>Array.from({length:11},(_,e)=>amount(e,j)+savings(e,hi,len));
function check(b,depth) {
    prepare(b+1);
    const K=M, lo=Array(b+1).fill(2), hi=Array(b+1).fill(Infinity);
    let leaves=0, visits=0, reruns=0, last=0;
    const revisit=[];
    function explore(i,G,forced) {
        if(forced || i>=depth) {
            run(i,G,forced);
            return;
        }
        lo[i]=3;
        run(i,G,false);
        lo[i]=2;
        hi[i]=2;
        run(i,G,false);
        hi[i]=Infinity;
    }
    function run(i,G,forced) {
        const [prev,prev2]=layers[i], [next,next2]=layers[i+1];
        const B=max(...virtual(hi,b+1,b+2)), budget=32*K-1250-B;
        const s=S[i], span=b+1-i, Z=rates[lo[i]];
        const {forward,stay}=edges[lo[i]];
        next.fill(INF);
        next2.fill(INF);
        const per=virtual(hi,i-1,i+1);
        const reserve=vector(d=>{
            if(d>M) return INF;
            let v=(span-1)*J[d]+Z[d];
            for(let e=1;e<=min(d,10);e++)
                v=max(v,(span-1)*J[d-e]+Z[d-e]+per[e]-B);
            return v;
        });
        let survivors=0;
        for (let h=0;h<=K;h++) for(let d=0;d<=K-h;d++) {
            const z=K-h-d, rem=reserve[d];
            if (V[h]+s[d]+rem>budget) continue;
            const both=new Int32Array(z+1).fill(INF);
            const both2=new Int32Array(z+1).fill(INF);
            let left=INF, pop=INF, raw=INF;
            for(let p=0;p<=z;p++) {
                const w=z-p, id=pos(h,d,p);
                let cost=max(G,F[i][K],prev[id],V[h+p]+s[w+d],V[K-d]-C[z]+s[d]);
                if(cost+rem+R[p]+X[w]>budget) continue;
                for(let l=1;l<w;l++)
                    cost=max(cost,V[h+p+l]-C[p+l]+s[w+d-l]);
                if(i>0) cost=max(cost,V[h]+s[d]+X[w]);
                if(cost+rem+R[p]+X[w]>budget) continue;
                if(cost+R[p]+X[w+d]+(span-1)*J[d]>budget) continue;
                let tails=INF;
                for(let a=0;a<=w;a++) tails=min(tails,reserve[d+w-a]+Y[a]);
                const spare=max(F[i][K-d],V[h+p]+s[w],V[K-d]-C[z]);
                cost=max(cost,ceil((prev2[id]+spare)/2));
                const cost2=max(cost+s[d],prev2[id]);
                if(cost+R[p]+tails>budget) continue;
                if(i===b) {
                    let terminal=INF;
                    for(let u=0;u<=z;u++) {
                        const ending=max(F[b+1][K-d],V[h+u]+S[b+1][z-u]);
                        let visit=INF;
                        for(let n=max(p,u);n<=z;n++) {
                            const t=K-h-n;
                            visit=min(visit,reserve[t]+max(
                                crossData[n][p][u],R[p]+Y[n-p],R[u]+Y[n-u]));
                        }
                        const g=max(forward[K-h][p][u],rem+forward[z][p][u],visit);
                        terminal=min(terminal,max(cost+g,ceil((cost2+g+J[d]+ending)/2),
                            F[b+1][K],V[h+u]+S[b+1][K-h-u]));
                    }
                    if(terminal<=budget) survivors++;
                    continue;
                }
                survivors++;
                left=min(left,cost+R[p]+max(X[w+d],J[d]+X[w]));
                pop=min(pop,cost+E[p]+J[d]);
                raw=min(raw,cost);
                for(let u=1;u<=z;u++){
                   const val=max(forward[K-h][p][u],Z[d]+max(forward[z][p][u],E[p]+E[u]));
                   both[u]=min(both[u],cost+val);
                   both2[u]=min(both2[u],cost2+val+Z[d]);
                }
                // Same permanent height, so the barred set is unchanged.
                for(let q=0;q<=z;q++) {
                    const v=z-q, dest=pos(h,d,q);
                    const delta=max(stay[K-h][p][q],Z[d]+stay[z][p][q],X[w+d],X[v+d],
                        Z[d]+X[w]+D[max(0,p-q)],Z[d]+X[v]+D[max(0,q-p)]);
                    next[dest]=min(next[dest],cost+delta);
                    next2[dest]=min(next2[dest],cost2+delta+Z[d]);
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
                        const val=max(both[newTop],left,pop+E[newTop],
                            raw+R[newTop]+max(X[outside],J[d]+X[outside-d]));
                        next[dest]=min(next[dest],val);
                        next2[dest]=min(next2[dest],both2[newTop]+S[i+1][t-d]);
                    }
                }
            }
        }

        visits+=survivors;
        if(!survivors) {
            last=max(last,i);
            leaves++;
            return;
        }
        if(i===b) {
            if(forced || b!==9) throw Error(JSON.stringify({b,i,lo,hi,survivors}));
            revisit.push(lo.slice());
            return;
        }
        explore(i+1,prefix(i,lo[i]>=3)[G],forced);
    }
    explore(0,0,false);
    for(const pattern of revisit) {
        for(let j=0;j<=b;j++) {
            lo[j]=pattern[j];
            hi[j]=lo[j]===2 ? 2 : Infinity;
        }
        // On the second pass the entire length pattern can already be
        // used at t_0. Split block 7 again if its length is at least 3.
        if(lo[7]===3) {
            hi[7]=3;
            reruns++;
            explore(0,0,true);
            lo[7]=4;
            hi[7]=Infinity;
        }
        reruns++;
        explore(0,0,true);
    }
    console.log(b,depth,revisit.length,reruns,leaves,last,visits);
}

module.exports={edges};
if(require.main===module)for(const [b,depth] of [[9,10],[10,10],[11,11],[12,12],[13,7],[14,4],[15,3]])
    check(b,depth);
