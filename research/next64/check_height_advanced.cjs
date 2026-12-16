"use strict";
// Check height-advanced.md. The first tables extend check_persistent_extra.cjs.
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
const award=(e,rho,b)=>64*e-(b+2)*phi4[e]+32*max(0,27-e-rho);
const tau=vector(i=>vector(f=>{
    if(i>M || f>M) return INF;
    let best=INF;
    for(let h=0;h<=min(i,f);h++)
        best=min(best,max(T[h]+V[i-h]+V[f-h],V[i]+V[f-h],V[f]+V[i-h]));
    return max(i+f-1,best);
}));

// For a group never visiting x, find the first budget that passes
// all the tests at steps 2 through L-1.
const W=vector(n=>n<=M?(phi4[n+1]-1)/2:0);
const JL=[J,J,J];
for(let n=0;n<=M;n++){
    let target=J[n];
    for(let L=3;L<=15;L++){
        function feasible(v){
            let p=0;
            for(let r=2;r<=L-1;r++){
                let low=INF;
                for(let f=0;f<=n;f++)
                    if(p+2*W[f]+W[n-f]<=v) low=min(low,W[f]);
                if(low===INF) return false;
                p+=low;
            }
            return true;
        }
        let lo=target-1, hi=max(W[n],target);
        while(hi-lo>1){
            const v=(hi+lo)>>1;
            if(feasible(v)) hi=v;
            else lo=v;
        }
        if(!JL[L]) JL[L]=[];
        JL[L][n]=target=hi;
    }
}

// For each f, tabulate min over candidates of z + max(q,p).
// The last row is used at the unshifted endpoint.
const CUT=1800;
function table(m,j,L) {
    const s=S[j], base=Array.from({length:m+2},()=>new Int32Array(CUT+1).fill(INF));
    for(let g=0;g<=m;g++) for(let a=0;a<=g;a++){
        let p=V[g]+s[m-g];
        for(let y=0;y<=m-g;y++) {
            const t=m-g-y;
            p=max(p,V[g+y]+s[t]-C[a+y]);
            const z=R[a]+max(X[m-g],JL[L][t]+Y[y]);
            if(p+z>=CUT) continue;
            base[m+1][p]=min(base[m+1][p],z);
            for(let f=0;f<=m-g;f++){
                const h=m-g-f, u=min(f,h,t>>1);
                const pp=max(p,V[g]+V[f]+(j?V[h]:0));
                if(pp+z>=CUT) continue;
                const add=R[a]+max(V[f]+V[h],max(JL[L][t],W[u]+W[t-u])+Y[y]);
                base[f][pp]=min(base[f][pp],add);
            }
        }
    }
    for(const row of base) {
        let smallest=INF;
        for(let q=0;q<=CUT;q++) {
            smallest=min(smallest,row[q]);
            row[q]=min(CUT,q+smallest);
        }
        for(let q=CUT-1;q>=0;q--) row[q]=min(row[q],row[q+1]);
    }
    return base;
}

function compiled(m,j){
    const tables=new Map();
    function get(L) {
        if(!tables.has(L)) tables.set(L,table(m,j,L));
        return tables.get(L);
    }
    const floor=[0,1].map(k=>vector(i=>{
        let p=INF;
        for(let g=0;g<=m-i;g++) {
            const w=j?V[i]+V[m-g-i]:k?V[i]:0;
            p=min(p,V[g]+max(S[j][m-g],w));
        }
        return p;
    }));
    const cache=new Map();
    function byShift(G) {
        if(cache.has(G)) return cache.get(G);
        const steps=[new Int32Array(m+1).fill(G)];
        for(let k=0;k<13;k++){
            const next=new Int32Array(m+1).fill(CUT);
            for(let i=0;i<=m;i++) {
                const p=max(steps[k][i],floor[k>0?1:0][i]);
                for(let f=0;f<=m;f++) next[f]=min(next[f],p+tau[i][f]);
            }
            steps.push(next);
        }
        cache.set(G,steps);
        return steps;
    }
    return (G,len)=>{
        const steps=byShift(G);
        let best=get(len)[m+1][G];
        for(let shift=1;shift<=len-2;shift++){
            const cost=get(len-shift);
            let candidate=CUT;
            for(let f=0;f<=m;f++) candidate=min(candidate,cost[f][steps[shift][f]]);
            best=max(best,candidate);
        }
        return best;
    };
}

function possible(b,rho,ls){
    if(b!==3) return true;
    const [a,b1,c,d]=ls;
    if(rho===16 && ls.length===3 && a===2 && b1===2 && c===2) return false;
    if(rho>=17 && ls.length===4)
        return (a>=7 && b1>=4 && c+d>=7) ||
               (d>=7 && c>=4 && a+b1>=7) ||
               (d>=8 && a>=3 && b1>=3);
    return true;
}

// A retained state has no larger costs and no stronger restrictions
// on possible suffixes than the discarded state.
function dominates(A,B,b) {
    for(let i=0;i<5;i++) if(A[i]>B[i]) return false;
    return b!==3 || A[5].length===4 ||
        A[5].every((L,i)=>L>=min(B[5][i],7));
}
function maximize(m,rho,b){
    prepare(b);
    let states=[[0,0,0,0,0,[]]];
    const bonus=(n,l)=>max(...phi4.slice(0,n+1).map((_,u)=>
        2*(phi4[n]-phi4[n-u])-(1+l)*(2**u-1)));
    for(let j=0;j<=b;j++){
        const gstep=compiled(m,j), cache=new Map();
        let next=[];
        for(const [g,a,prev6,c,prev10,ls] of states) for(let l=2;l<=15;l++){
            const lengths=ls.concat(l);
            if(!possible(b,rho,lengths)) continue;
            const key=g*100+l;
            if(!cache.has(key)) cache.set(key,gstep(g,l));
            const row=[cache.get(key),max(a,prev6+bonus(6,l)),a,
                       max(c,prev10+bonus(10,l)),c,lengths];
            if(next.some(other=>dominates(other,row,b))) continue;
            next=next.filter(other=>!dominates(row,other,b));
            next.push(row);
        }
        states=next;
    }
    let gap=-INF, worst=[];
    for(const [p,s6,_,s10,unused,ls] of states){
        const v=32*m-1249-p-max(s6+award(6,rho,b),s10+award(10,rho,b));
        if(v>gap) {gap=v;worst=ls;}
    }
    if(gap===-INF || gap>0) throw Error(JSON.stringify({m,rho,b,gap,worst}));
    console.log(b,rho,m,states.length,gap,worst.join(","));
}
for(const b of [3,4]){
    for(let rho=(b===3?15:17);rho<=b+15;rho++)
        maximize(92-rho,rho,b);
}
