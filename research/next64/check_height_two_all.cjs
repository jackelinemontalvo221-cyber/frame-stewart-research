"use strict";
// Integer verification for height-two-all.md. Run check_height_split.py first.
const {min,max,ceil}=Math;
const M=83, N=M+1, INF=1000000000;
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
for (let j=0;j<3;j++) {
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


const Z=6, CAP=1100, ANY=Z;
const W=row(M,n=>(phi4[n+1]-1)/2);
const X4=row(M,t=>row(M,f=>min(...range(min(t,f),d=>W[d]+W[t-d]))));
const G=row(M,t=>row(M,f=>row(Z,y=>{
    if (y===ANY) return max(J[t],X4[t][f]);
    const h=max(0,t-f-y);
    return max(J[t],X4[t][f],X4[t][y],phi4[h]+J[t-h]);
})));

// For a fixed peg count f and an endpoint band y, keep all non-dominated
// pairs (prefix lower bound, cost from the observation to that endpoint).
function profiles(m,j,atFirst=false) {
    const grid=row(m,()=>new Int32Array((Z+1)*(CAP+1)).fill(INF));
    for (let g=0;g<=m;g++) for (let a=0;a<=g;a++) {
        const n=m-g;
        let p=V[g]+S[j][n];
        for (let i=0;i<=n;i++) {
            const t=n-i;
            p=max(p,V[g+i]+S[j][t]-C[a+i]);
            if (p+X[n]+R[a]>CAP) break;
            if (p+R[a]+J[t]+Y[i]>CAP) continue;
            for (let f=0;f<=n;f++) {
                const towers=V[f]+V[n-f];
                const q=max(p,V[g]+(j?towers:(atFirst?0:V[f])));
                if (q+towers+R[a]>CAP) continue;
                const slot=grid[f], index=q*(Z+1);
                for (let y=0;y<=Z;y++) {
                    // At least n-f-y disks go from the current unused peg to x or the next unused peg.
                    const plus=y===ANY?0:V[f]+D[max(0,n-f-y)]+E[min(n-f,y)];
                    const cost=R[a]+max(towers,plus,Y[i]+G[t][f][y]);
                    slot[index+y]=min(slot[index+y],cost);
                }
            }
        }
    }
    return row(Z,y=>grid.map(slot=>{
        const pairs=[];
        let best=INF;
        for (let p=0;p<=CAP;p++) {
            const cost=slot[p*(Z+1)+y];
            if (cost<best) {
                pairs.push([p,cost]);
                best=cost;
            }
        }
        return pairs;
    }));
}

function lower(m,states,previous,count) {
    function possible(budget) {
        let q=row(m,f=>previous[min(f,Z)]);
        for (let l=0;l<count;l++) {
            const next=row(m,()=>INF);
            for (let f=0;f<=m;f++) q[f]=max(q[f],previous[min(f,Z)]);
            let ok=false;
            for (let f=0;f<=m;f++) {
                if (q[f]>budget) continue;
                let cost=INF;
                for (const [p,c] of states[f]) {
                    if (max(p,q[f])+c<=budget) {
                        cost=max(p,q[f]);
                        break;
                    }
                }
                if (cost===INF) continue;
                ok=true;
                if (l+1<count) for (let i=0;i<=m;i++)
                    next[i]=min(next[i],cost+tau[f][i]);
            }
            if (!ok) return false;
            q=next;
        }
        return true;
    }
    let lo=min(...previous),hi=CAP+1;
    while (lo<hi) {
        const mid=(lo+hi)>>1;
        if (possible(mid)) hi=mid;
        else lo=mid+1;
    }
    return lo;
}

// Same length hypotheses as check_two_more.py. No weights needed here.
function* shapes(r) {
    const base=max(W[r],W[r+6]-4*phi4[6]);
    function boosts(m) {
        if (m<=10) return [[]];
        if (m===11) return [[1],[2]];
        return [[0,1],[0,2],[1,2]];
    }
    if (r<=13) for (const pair of boosts(r))
        yield [row(3,j=>pair.includes(j)?7:1),base];
    for (let h=1;h<=6;h++) {
        if (r-h>13) continue;
        for (let j=0;j<=7-h;j++) {
            if (j && min(j,2)+phi3[h]*2**(j-1)>63) continue;
            const s=r-h-j;
            if (s<0 || s>11) continue;
            const tail=phi3[h]*2**j;
            for (let t=s>=8?s-6:0;t<=(s>=8?5:0);t++) {
                const outer=t?phi3[t]:1;
                const middle=t?max(1,phi3[s-t]-2*phi3[7-t]):1;
                const transfer=t?max(phi4[s],2*phi3[t]+phi3[s-t]):phi4[s];
                const prefix=max(transfer+j,W[r-h-1]+1);
                const length=max(base,transfer+phi4[j]+tail,prefix+tail);
                for (let x=0;x<3;x++) for (const pair of boosts(r-h)) {
                    const L=[outer,middle,outer,tail];
                    L[x]=max(L[x],ceil(prefix/3));
                    for (const z of pair) L[z]=max(L[z],7);
                    if (s>=8 && r-h>=12) L[1]=max(L[1],7);
                    yield [L,length,prefix];
                }
            }
        }
    }
}

function checker(m) {
    const tables=row(2,j=>profiles(m,j));
    const short=profiles(m,0,true);
    const cache=new Map();
    return L=>{
        let prev=row(Z,()=>0);
        for (let j=0;j<3;j++) {
            const key=L.slice(0,j+1).join(".");
            if (!cache.has(key)) {
                const table=!j && L[j]<3 ? short : tables[j];
                const count=max(1,L[j]-(j?1:2));
                cache.set(key,table.map(states=>lower(m,states,prev,count)));
            }
            prev=cache.get(key);
        }
        if (L[3]<3) return min(...prev);
        let q=prev;
        const gap=(i,j)=>i===Z || j===Z ? max(i+j-1,V[i],V[j]) : tau[i][j];
        for (let l=2;l<L[3]-1;l++) {
            const next=row(Z,i=>max(prev[i],min(...row(Z,j=>q[j]+gap(j,i)))));
            if (next.every((v,i)=>v===q[i])) break;
            q=next;
        }
        return min(...q.map((p,f)=>p+V[f]));
    };
}

const logs=new Map();
for (let r=12;r<=17;r++) logs.set(r,{cases:0,refined:0,gap:-INF});
for (let m=0;m<=83;m++) {
    let calc;
    for (let r=12;r<=17;r++) {
        const log=logs.get(r);
        for (const [L,len,prefix] of shapes(r)) {
            const target=32*m-1249+64*r-1344-len;
            let value=F[3][m];
            if (target>value) {
                if (!calc) calc=checker(m);
                value=max(value,calc(L));
                if (target>value && prefix!==undefined) {
                    // v>=3 or w>=3 or u >= prefix-4.
                    log.refined++;
                    const required=[prefix-4,3,3];
                    const three=required.map((n,i)=>{
                        const copy=L.slice();
                        copy[i]=max(copy[i],n);
                        return calc(copy);
                    });
                    value=max(value,min(...three));
                }
            }
            log.cases++;
            log.gap=max(log.gap,target-value);
            if (target>value) throw Error(JSON.stringify({r,m,L,len,target,value}));
        }
    }
}
for (const [r,log] of logs) console.log({r,...log});
