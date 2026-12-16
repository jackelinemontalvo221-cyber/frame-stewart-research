"use strict";
// Integer verification for height-edge.md. Run check_height_split.py first.
const {min,max,ceil}=Math;
const JOINT=require("./check_height_joint.cjs").verify();
const M=77, N=M+1, INF=1000000000;
const row=(n,f)=>Array.from({length:n+1},(_,i)=>f(i));
const indices=row(M,i=>i);
const range=(n,f)=>indices.slice(0,n+1).map(f);
function split(prev,top=M+5,bottom=M+5,fixed=null) {
    const a=[0];
    for (let n=1;n<=M+5;n++) {
        let v=INF;
        for (let j=max(0,n-bottom);j<n && j<=top;j++)
            v=min(v,(fixed?fixed[j]:a[j])+prev[n-j]+a[j]);
        a.push(v);
    }
    return a;
}
const phi3=row(M+5,n=>n>=29 ? INF : 2**n-1);
const phi4=split(phi3), phi5=split(phi4);
const C4=split(phi3,10,M+5,phi4), A5=split(phi4,M+5,10,phi5);
const C=row(M,n=>n ? min(...range(n-1,j=>phi5[j]+A5[j]+C4[n-j])) : 0);
let power=0;
for (let n=1;n<=M+5;n++) {
    if (n>(power+1)*(power+2)/2) power++;
    if (phi4[n]-phi4[n-1]!==2**power) throw Error("four pegs");
    if (n<=M && (C[n]>=INF || (n<=46 && C[n]!==phi5[n])))
        throw Error("assignment");
}
const V=row(M+5,n=>max(n,2*n-3,4*n-21,8*n-97,16*n-369,32*n-1249));
const E=row(M,n=>n?1+V[n-1]:0), T=row(M,n=>n?1+2*V[n-1]:0);
const J=row(M,n=>n?ceil((phi4[n+2]-1)/4):0);
const X=row(M,n=>min(...range(n,i=>V[i]+V[n-i])));
const D=row(M,n=>max(E[n],...range(5,j=>V[n+j]-phi3[j])));
const Y=row(M,n=>max(X[n],min(...range(n,j=>D[j]+2*(n-j)))));
const R=row(M,n=>{
    if (!n) return 0;
    let pivot=INF;
    for (let c=0;c<n;c++) {
        const h=n-1-c;
        pivot=min(pivot,2+max(V[n-1],D[h]+T[c])+V[c],
                        1+max(V[n-1],T[h]+D[c])+X[c]);
    }
    return max(pivot,min(...range(n,j=>max(D[j]+2*E[n-j],E[n]+n-j))));
});
const tau=row(M,i=>row(M,j=>max(i+j-1,min(...range(min(i,j),
    h=>max(T[h]+V[i-h]+V[j-h],V[i]+V[j-h],V[j]+V[i-h]))))));

// Ordinary universal prefix bounds, for arbitrary projected disk sets.
const S=[row(M,()=>0)], F=[row(M,()=>0)];
for (let j=0;j<8;j++) {
    const f=row(M,()=>INF), s=row(M,()=>INF);
    for (let m=0;m<=M;m++) for (let g=0;g<=m;g++) for (let a=0;a<=g;a++) {
        let p=max(F[j][m],V[g]+S[j][m-g]);
        for (let i=0;i<=m-g;i++) {
            const t=m-g-i;
            p=max(p,V[g+i]+S[j][t]-C[a+i]);
            const c=max(X[m-g],J[t]+Y[i]);
            f[m]=min(f[m],p+R[a]+c);
            if (a===g) s[m]=min(s[m],p+max(X[m],D[g]+c,D[g]+J[t]+2*i));
        }
    }
    F.push(f); S.push(s);
}

// Prefix ending at the next original cut, using a shifted cut inside this block.
const cache=new Map();
function prefix(m,j,prior,length) {
    const key=[m,j,prior,length].join(",");
    if (cache.has(key)) return cache.get(key);
    let q=row(m,()=>prior);
    for (let l=1;l<length-1;l++) {
        const v=row(m,()=>INF);
        for (let i=0;i<=m;i++) {
            let p=INF;
            for (let g=0;g<=m-i;g++)
                p=min(p,max(q[i],V[g]+S[j][m-g],
                    V[g]+(j?V[i]+V[m-g-i]:(l>=2?V[i]:0))));
            for (let f=0;f<=m;f++) v[f]=min(v[f],p+tau[i][f]);
        }
        q=v;
    }
    let best=INF;
    for (let g=0;g<=m;g++) for (let a=0;a<=g;a++) {
        let p=max(prior,V[g]+S[j][m-g]);
        for (let i=0;i<=m-g;i++) {
            const t=m-g-i;
            p=max(p,V[g+i]+S[j][t]-C[a+i]);
            const c=J[t]+Y[i], lo=p+R[a]+max(X[m-g],c);
            if (lo>=best) continue;
            if (!length) best=lo;
            else for (let f=0;f<=m-g;f++)
                best=min(best,max(p,q[f],V[g]+V[f])+R[a]+max(c,V[f]+V[m-g-f]));
        }
    }
    cache.set(key,best);
    return best;
}

function saving(d,l) {
    return max(...range(d,u=>2*(phi4[d]-phi4[d-u])-(l+1)*phi3[u]));
}
function award(d,rho,turns,mask,L) {
    let bonus=0;
    if (mask===15 && turns>=5 && L<15) bonus=saving(d,L);
    if (mask>=0 && mask<15) {
        const eligible=[];
        for (let i=0;i<min(4,turns-2);i++)
            if (!(mask & (1<<i))) eligible.push(i);
        if (eligible.length) bonus=saving(d,2);
        if (eligible.length>=2) {
            if (eligible.at(-1)-eligible[0]>=2) bonus*=2;
            else if (d===10) bonus=max(bonus,JOINT);
        }
    }
    return 64*d-turns*phi4[d]+32*max(0,27-d-rho)+bonus;
}

// Rows at original cuts only. The shifted cuts improved G, not the suffix.
function candidates(m,j,G,limit) {
    const out=[];
    for (let g=0;g<=m;g++) for (let a=0;a<=g;a++) {
        let p=max(G,V[g]+S[j][m-g]);
        for (let i=0;i<=m-g;i++) {
            const t=m-g-i;
            p=max(p,V[g+i]+S[j][t]-C[a+i]);
            if (p+R[a]+X[m-g]>limit) break;
            const c=R[a]+max(X[m-g],J[t]+Y[i]);
            if (p+c<=limit) out.push({p,g,a,i,t,c,h:g-a,total:p+c});
        }
    }
    return out.sort((x,y)=>x.total-y.total);
}

// z is the number of moving disks at x when looking backwards.
function edge(m,x,right) {
    const {g,a,i,t,h}=x;
    if (right<0) return range(min(t,10),e=>R[a]+max(X[m-g-e],J[t-e]+Y[i]));
    const z=right-h;
    let cost=INF, part=INF;
    for (let u=max(0,z-i);u<=min(a,z);u++) {
        const v=a-u, y=z-u, f=i-y;
        const A=max(R[a],E[a]+u,D[v]+2*E[u]);
        const B=max(R[z],E[z]+u,D[y]+2*E[u]);
        const pair=max(A+max(Y[i],D[y]+2*f), B+max(Y[i+a-z],D[v]+2*f));
        part=min(part,pair);
        cost=min(cost,max(A+X[m-g],B+X[m-right],J[t]+pair));
    }
    if (cost>=INF) throw Error("empty edge");
    return range(min(t,10),e=>e?max(R[a]+X[m-g-e],R[z]+X[m-right-e],J[t-e]+part):cost);
}

function verify(b,m,mask,L) {
    const cap=32*m-1250, rho=94-m;
    const pay=row(b+2,l=>row(10,d=>award(d,rho,l,mask,L)));
    const B=max(...pay[b+2]);
    if (F[b][m]+B>cap) return true;
    const G=[0];
    for (let j=0;j<b;j++) {
        const length=j<4 && mask>=0 && (mask & (1<<j)) ? (j<3?L:3) : 0;
        G.push(prefix(m,j,G[j],length));
    }
    let states=[{g:-1,h:m,t:m,tail:B,fees:row(10,()=>0)}];
    for (let j=b;j>=3;j--) {
        const rows=candidates(m,j,G[j],cap-min(...states.map(x=>x.tail)));
        const next=new Map();
        for (const state of states) {
            for (const x of rows) {
                if (x.total+state.tail>cap) break;
                if (j<b && (x.h>state.g || x.g+x.i<state.g)) continue;
                const h=min(x.h,state.h), t=min(x.t,state.t);
                const fees=edge(m,x,state.g);
                let tail=state.tail+fees[0];
                if (x.p+tail>cap) continue;
                let need=j===b?x.t:0;
                if (j<b) for (let l=1;l<=m-x.g;l++) {
                    const p=V[x.g+l]+S[j][m-x.g-l]-C[x.g-h+l];
                    if (p+tail>cap) { need=m-x.g-l+1; break; }
                }
                if (need>t) continue;
                for (let e=1;e<=min(10,need);e++)
                    tail=max(tail,fees[e]+state.fees[e]+pay[j+1][e]);
                if (x.p+tail>cap) continue;
                const key=x.g*N+h;
                if (!next.has(key)) next.set(key,
                    {g:x.g,h,t,tail,fees:row(10,()=>INF)});
                const item=next.get(key);
                item.tail=min(item.tail,tail);
                item.t=max(item.t,t);
                for (let e=1;e<=min(10,t);e++)
                    item.fees[e]=min(item.fees[e],fees[e]+state.fees[e]);
            }
        }
        if (!next.size) return true;
        states=next.values();
        states=Array.from(states);
    }
    return false;
}

for (let b=5;b<=8;b++) {
    const expanded=[];
    let cases=0;
    for (let m=0;m<=M;m++) {
        if (verify(b,m,-1,0)) continue;
        expanded.push(m);
        for (let mask=0;mask<16;mask++)
            for (let L=3;L<=(mask===15?15:3);L++) {
                cases++;
                if (!verify(b,m,mask,L)) throw Error(JSON.stringify({b,m,mask,L}));
            }
    }
    console.log("b="+b,"expanded="+expanded,"length cases="+cases);
}
