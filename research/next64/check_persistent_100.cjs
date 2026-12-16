"use strict";
// Check persistent-100.md, building on the tables from check_persistent_many.cjs.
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
const pos = (h,d,p) => (h*N+d)*N+p;
const current = new Int32Array(N**3), after = new Int32Array(N**3);
const award = (e,rho,j) => 64*e-j*phi4[e]+32*max(0,27-e-rho);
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
                if(j>=bits || ((fl>>j)&1)) {
                    best=lower;
                    continue;
                }
                // In a known long block, use the second step.
                for(let f=0;f<=m-g;f++) {
                    const q=max(p,G[j]+V[f],V[g]+V[f]+(j?V[m-g-f]:0));
                    best=min(best,q+R[a]+max(V[f]+V[m-g-f],J[t]+Y[y]));
                }
            }
        }
        G.push(best);
    }
    return G;
}

const W=vector(n=>n<=M?(phi4[n+1]-1)/2:0);
const JA=vector(n=>n>M?0:max(J[n],min(...W.slice(0,n+1).map((v,f)=>2*v+W[n-f]))));
// Clear x in either half of a long block, after deleting all
// permanently stationary disks from the selected set.
const simple=edgeTables(J), strong=edgeTables(JA);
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
let bits=0,fl=0;
function bonus(e,L){
 let x=0;
 for(let i=0;i<bits&&i<L;i++)if(fl>>i&1){x++;i++}
 return x*max(...phi4.slice(0,e+1).map((_,j)=>2*(phi4[e]-phi4[e-j])-3*(2**j-1)))
}
function bound(K,rho,b,hi=b,verbose=false) {
    // b observations after t0 and one last interval. hi bounds the actual
    // number of covers from above, except hi=Infinity, which uses d=0.
    prepare(b);const G=longPrefix(K,b);
    const B = hi===Infinity ? award(0,rho,0) :
        max(...phi4.slice(0,11).map((_,e)=>award(e,rho,hi+2)+bonus(e,b)));
    const budget = 32*K-1249-B-1;
    let prev=current, next=after, visited=0;
    prev.fill(0);
    for (let i=0;i<=b;i++) {
        const s=S[i], span=b+1-i, Z=i<bits&&!(fl>>i&1)?JA:J;
        const {forward,stay}=Z===J?simple:strong;
        let survivors=0;
        next.fill(INF);
        const reserve=vector(d=>{
            if (d>M) return INF;
            let v=(span-1)*J[d]+Z[d];
            for(let e=1;e<=min(d,10);e++)
                v=max(v,(span-1)*J[d-e]+Z[d-e]+award(e,rho,i+1)-B+bonus(e,i-1));
            return v;
        });
        for (let h=0;h<=K;h++) for(let d=0;d<=K-h;d++) {
            const z=K-h-d, rem=reserve[d];
            if (V[h]+s[d]+rem>budget) continue;
            const both=new Int32Array(z+1).fill(INF);let left=INF, pop=INF, raw=INF;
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
                if(i===b) return {ok:false};
                left=min(left,cost+R[p]+max(X[w+d],J[d]+X[w]));
                pop=min(pop,cost+E[p]+J[d]);
                raw=min(raw,cost);
                for(let u=1;u<=z;u++){
                   // u denotes the active top at the next endpoint.
                   both[u]=min(both[u],cost+max(forward[K-h][p][u],Z[d]+max(forward[z][p][u],E[p]+E[u])));
                }
                // Same permanent height, so the barred set is unchanged.
                for(let q=0;q<=z;q++) {
                    const v=z-q, dest=pos(h,d,q);
                    const delta=max(stay[K-h][p][q],Z[d]+stay[z][p][q],X[w+d],X[v+d],
                        Z[d]+X[w]+D[max(0,p-q)],Z[d]+X[v]+D[max(0,q-p)]);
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
                        const val=max(both[newTop],left,pop+E[newTop],
                            raw+R[newTop]+max(X[outside],J[d]+X[outside-d]));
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
    return {ok:false};
}

// A bit equal to one means a block of length at most two.
// Splitting a cell adds one more observed length at the right end.
function cover(K, rho, b, depth=0, flags=0) {
    bits=depth; fl=flags;
    const result=bound(K,rho,b);
    if(result.ok) return [1,depth,result.i,result.visited];
    if(depth>=b) throw Error(JSON.stringify({b,rho,K,depth,flags}));
    const left=cover(K,rho,b,depth+1,flags);
    const right=cover(K,rho,b,depth+1,flags+(1<<depth));
    return [left[0]+right[0],max(left[1],right[1]),max(left[2],right[2]),left[3]+right[3]];
}

if(require.main===module) {
    for(let b=9;b<=15;b++) {
        const rows=[];
        for(let rho=17;rho<=27;rho++) rows.push(cover(100-rho,rho,b));
        const sum=j=>rows.reduce((s,r)=>s+r[j],0), peak=j=>max(...rows.map(r=>r[j]));
        console.log(b,sum(0),peak(1),peak(2),sum(3),rows.map(r=>r[0]).join(","));
    }
}
