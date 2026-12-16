"use strict";
// Integer verification for height-budget.md. Run check_height_split.py first.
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
const Y=row(M,n=>max(X[n],min(...range(n,j=>D[j]+2*(n-j)+max(0,n-j-4)))));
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
for (let j=0;j<16;j++) {
    const f=row(M,()=>INF), s=row(M,()=>INF);
    for (let m=0;m<=M;m++) for (let g=0;g<=m;g++) for (let a=0;a<=g;a++) {
        let p=max(F[j][m],V[g]+S[j][m-g]);
        for (let i=0;i<=m-g;i++) {
            const t=m-g-i;
            p=max(p,V[g+i]+S[j][t]-C[a+i]);
            const c=max(X[m-g],J[t]+Y[i]);
            f[m]=min(f[m],p+R[a]+c);
            if (a===g) s[m]=min(s[m],p+max(X[m],D[g]+c,D[g]+J[t]+2*i+max(0,i-4)));
        }
    }
    F.push(f); S.push(s);
}


const Z=10, CAP=1407, ANY=Z;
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
    const grid=row(Z,()=>new Int32Array((Z+1)*(CAP+1)).fill(INF));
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
                const slot=grid[min(f,Z)], index=q*(Z+1);
                for (let y=0;y<=Z;y++) {
                    const u=y===ANY?n-f:min(n-f,y), outer=V[f]+max(V[n-f],D[n-f-u]+E[u]);
                    const cost=R[a]+max(outer,Y[i]+G[t][f][y]);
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

const gaptau=row(Z,i=>row(Z,j=>INF));
for(let f=0;f<=M;f++)for(let i=0;i<=M;i++) gaptau[min(f,Z)][min(i,Z)]=min(gaptau[min(f,Z)][min(i,Z)],tau[f][i]);
const pay=(e,r,b)=>64*e-(b+2)*phi4[e]+32*max(0,27-e-r);
const bonus=(e,l)=>max(...range(e,j=>2*(phi4[e]-phi4[e-j])-(l+1)*phi3[j]));
// For a total budget and a prefix lower bound p, increase p until a pair fits.
function compile(states){
    const n=Z+1;
    const lo=new Int32Array((CAP+1)*n).fill(INF);
    const need=new Int32Array((CAP+1)*n).fill(INF);
    for(let i=0;i<n;i++){
        for(let [p,c] of states[i]){
            if(p+c>CAP)continue;
            need[c*n+i]=min(need[c*n+i],p);let k=(p+c)*n+i;
            lo[k]=min(lo[k],p);
        }
    }
    for(let k=n;k<lo.length;k++){
        lo[k]=min(lo[k],lo[k-n]);need[k]=min(need[k],need[k-n]);
    }
    const q=new Int32Array(n),t=new Int32Array(n);
    function can(prev,count,M){
        const shift=M*n;
        for(let i=0;i<n;i++)q[i]=prev[i];
        for(let k=0;k<count;k++){
           let keep=false;
           for(let u=0;u<n;u++){
              let p=max(q[u],lo[shift+u]);
              while(p<=M){
                const h=need[(M-p)*n+u];
                if(h<=p)break;
                p=h;
              }
              q[u]=p>M?INF:p;if(p<=M)keep=true;
           }
           if(!keep)return false;
           if(k===count-1)return true;
           for(let i=0;i<n;i++){
               let low=INF;
               for(let u=0;u<n;u++)low=min(low,q[u]+gaptau[i][u]);
               t[i]=max(prev[i],low);
           }
           for(let i=0;i<n;i++)q[i]=t[i];
        }
        return true;
    }
    return function(prev,count,floor){
        let l=floor,r=CAP+1;
        while(l<r){
           const mid=(l+r)>>1;
           if(can(prev,count,mid)) r=mid;
           else l=mid+1;
        }
        return l;
    }
}
function prep(m,b){
    const tab=row(b,j=>profiles(m,j).map(compile));
    const early=profiles(m,0,true).map(compile);
    const caches=row(b,()=>new Map());
    return function(prev,j,L){
        const key=prev.join()+"/"+L;const cache=caches[j];
        if(!cache.has(key)){
            const arr=!j&&L<3?early:tab[j];
            const l=max(1,L-(j?1:2));
            const low=min(...prev);
            cache.set(key,arr.map(fun=>fun(prev,l,low)));
        }
        return cache.get(key);
    }
}
function tail(prev,L){
    if(L<3)return min(...prev);
    let q=prev;
    for(let k=2;k<L-1;k++){
        const r=row(Z,i=>max(prev[i],min(...row(Z,j=>q[j]+gaptau[j][i]))));
        if(q.every((x,i)=>x===r[i]))break;
        q=r;
    }
    return min(...q.map((x,i)=>x+V[i]));
}

// Cover boxes of clipped lengths. The index 50 also represents every larger length.
const countSum=L=>L.reduce((a,b)=>a+b,0);
const budget=(e,L)=>{
 let p=0,q=0;
 for(const l of L)[p,q]=[q,max(q,p+bonus(e,l))];
 return q;
};
function solver(m,b){
    const advance=prep(m,b), initial=row(Z,()=>0);
    let total=0;
    function calc(lo) {
        let v=initial;
        for(let j=0;j<=b;j++)v=advance(v,j,lo[j]);
        return tail(v,lo[b+1]);
    }
    return function(r,L,submin,ceilings=[],verbose=0) {
        let lim=32*m-1249;
        let worst=0,bad=null,boxes=0,leaves=0;
        function go(lo,hi) {
            boxes++;
            for(let [T,I,n=0] of ceilings){
                let starts=0;
                for(let j of I)starts+=hi[j]===50?7:max(...range(7,k=>2**(k-1)<=hi[j]?k:0));
                if(starts<n)return;
                let slack=-T;
                for(let j of I)slack+=(hi[j]===50?999:hi[j]);
                if(slack<0)return;
                for(let j of I)lo[j]=max(lo[j],min(50,(hi[j]===50?999:hi[j])-slack));
            }
            if (b===4 && r>=17) {
                if(L[b+1]===2){
                    let count=13;
                    if(!hi.slice(0,3).includes(50))while(W[count-1]+1>countSum(hi.slice(0,3)))count--;
                    for(const j of [3,4]){
                        let best=count+1;
                        for(let h=0;h<=count;h++)for(let d=2;d<=7;d++){
                            let i=max(0,h-8-j);
                            if(hi[j]<50 && hi[j]<(2**(d-1)-1)*2**i+1)continue;
                            if(i&&min(i,2)+(2**(d-1)-1)*2**(i-1)>63)continue;
                            best=max(best,h+d);
                        }
                        count=best;
                    }
                    if(count<r)return;
                } else {
                    const s=r-7;
                    const v=hi[0]+hi[1],w=hi[3]+hi[4];
                    if(max(v,w)<W[s-2]+1 && min(v,w)<phi4[s-7])return;
                }
            }
            const lower=max(submin,...ceilings.map(x=>x[0]))-64*r+1344;
            const savings=max(...[6,10,15].map(e=>pay(e,r,b)+budget(e,hi.slice(0,-1))));
            const B=max(lower,savings);
            const c=calc(lo), gap=lim-c-B;
            if(!Number.isFinite(gap)) throw Error("bad number");
            if(gap<=worst)return;
            let best=0,idx=-1,mid;
            for(let j=0;j<=b+1;j++) {
                if(hi[j]===lo[j])continue;
                let w=hi[j];
                let score=(w-lo[j])/(lo[j]+1)*(j===b+1?0.6:1);
                if(score>best){best=score;idx=j;}
            }
            if(idx===-1){
                worst=gap;bad=[lo.join("-"),c,B,lower];leaves++;
                if(verbose)console.log('bad',r,worst,bad);
                return;
            }
            const i=idx;
            mid=min(hi[i]-1,max(lo[i],(Math.sqrt(lo[i]*min(hi[i],40)))|0));
            const u=hi.slice();u[i]=mid;
            const w=lo.slice();w[i]=mid+1;
            go(lo,u);go(w,hi);
        }
        const lo=L.map(x=>max(2,min(50,x))),hi=L.map(()=>50);
        // Represent a length at least 50 by 50. Upper bounds on sums with this symbol are infinite.
        go(lo,hi);total+=boxes;
        return {r,worst,bad,boxes,total};
    }
}
// Each case gives lower endpoints and a list of (required sum, indices, launches).
function* cases(b,r) {
    const full=row(b,j=>j);
    const L=row(b+1,()=>2);
    if(b===3 && r>=16){
        for(let t=r-8;t<=11;t++){
            for(let k=t-6;k<=5;k++){
                yield [[phi3[k],max(1,phi3[t-k]-2*phi3[7-k]),phi3[k],2**(r-14),2],
                    [[W[r-1]+1,full,r]]];
            }
        }
    } else {
        yield [L, [[W[r-1]+1,full,r],[W[r-8]+1,full.slice(0,-1),r-7]]];
    }
    if(r<=12)return;
    for(let s=max(1,r-7);s<=min(r-1,12);s++) {
        const e=r-s, h=b===3&&s>=8?max(1,r-14):1;
        if(h>e)continue;
        const a=phi3[h]*2**(e-h),P=phi4[s];
        const hs=[[P,full,s]];
        if (s>=8)hs.push([W[s-1]+1,full.slice(0,-1),s],[W[s-1]+1,full.slice(1),s]);
        if(b===4||s<=7)yield [L.slice(0,-1).concat(a),hs];
        else for(let k=s-7;k<=5;k++){
            const u=phi3[k],v=max(1,2**(s-k-1)-phi3[7-k]),D=u+2**(s-k-1);
            yield [[u,v,2,2,a],hs.concat([[D+u+a,row(4,j=>j)],[D,[0,1]],[u,[2,3]]])];
            yield [[2,2,v,u,a],hs.concat([[D+u+a,row(4,j=>j)],[D,[2,3]],[u,[0,1]]])];
        }
    }
}
module.exports={row,phi4,phi3,pay,W,Z,prep,tail};
if(require.main===module)for(const b of [3,4]){
  const solve=solver(83,b);
  for(let r=15+b;r>=12;r--){
    let worst=0,bad=null,t,n=0;
    const tasks=r===12 ? [[row(b+1,()=>2),[]]] : cases(b,r);
    for(const [L,hs] of tasks){
        t=solve(r,L,W[r],hs);
        n++;
        if(t.worst>worst){worst=t.worst;bad=[L,hs,t.bad];}
    }
    if(!n || worst>0) throw Error(JSON.stringify([b,r,n,worst,bad]));
    console.log("b",b,"r",r,"initial boxes",n,"cumulative",t.total);
  }
}
