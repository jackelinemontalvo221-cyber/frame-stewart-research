"use strict";
// Verification for height-seven.md and height-eight.md. First run check_height_split.py.
const {max,min}=Math;
const {row,phi4,phi3,pay,W,Z,prep,tail}=require("./check_height_budget.cjs");
const M=83, CLIP=40, upper=k=>k===CLIP?Infinity:k;
function verify(b) {
if (b!==7 && b!==8) throw Error("cover count");
const extra=b===8 ? require("./check_virtual_six.cjs").fastVirtual(6) : ()=>0;
const A=[0,7,13,13,18,19,20,21,25,26,27];
const T=[0,6,6,11,12,13,13,17,18,19,19];
// Use the prior block counts and new length to bound the number started.
const add=row(CLIP,l=>row(26,p=>row(19,t=>{
    let val=p+1;
    for(let d=2;d<=7;d++)for(let i=0;d+i<=8;i++){
        if(i&&min(i,2)+(2**(d-1)-1)*2**(i-1)>63)continue;
        if(1+(2**(d-1)-1)*2**i>upper(l))continue;
        val=max(val,d+min(p,t+i));
    }
    return val;
})));
function matrix(){return row(b+2,()=>row(b+2,()=>0))}
const P=matrix(),R=matrix(),C=matrix(),sum=matrix(),cost=matrix();
// Intervals [i,j), computed in increasing order of length.
function bounds(hi){
    const n=b+2;
    for(let w=1;w<=n;w++){
        for(let i=0,j=w;j<=n;i++,j++){
            const u=sum[i][j]=sum[i][j-1]+upper(hi[j-1]);
            let a=A[w],v=T[w];
            while(a && W[a-1]+1>u)a--;
            while(v && phi4[v]>u)v--;
            P[i][j]=min(a,add[hi[j-1]][P[i][j-1]][C[i][j-1]]);
            R[i][j]=min(a,add[hi[i]][R[i+1][j]][C[i+1][j]]);
            let t=0,k=19;
            while(k&&phi4[k]>u)k--;
            cost[i][j]=k;
            for(let s=i;s<j && t<v;s++){
                const p=P[i][s],q=R[s+1][j],h=min(cost[i][s],cost[s+1][j]);
                t=max(t,min(P[i][s+1],R[s][j],max(min(p,q)+1,h+8),max(max(p,q)+1,h+7)));
            }
            C[i][j]=min(v,t);
        }
    }
}
// Number of required steps still unpaid after a launch, carried to later blocks.
function feasible(hi,r) {
    bounds(hi);
    const n=b+2,k=upper(hi[b+1]),a=P[0],t=C[0];
    if(a[n]<r)return false;
    const tailAllowed=t[b+1]+7>=r && k>=2**max(0,r-1-t[b+1]);
    if(!tailAllowed && a[b+1]<r)return false;
    const v=Array(r+1).fill(Infinity);v[0]=0;
    for(let j=0;j<n;j++){
        const len=upper(hi[j]),h=max(t[j],t[j+1]),pre=v[r-1];
        for(let i=1;i<=min(r,a[j+1]);i++){
            let base=v[i-1];
            if(i===r && j===b && k<W[r-9]+1 && t[b]+7<r)base=pre;
            if(i===r && j===b+1 && !tailAllowed)break;
            if(base<len)v[i]=min(v[i],base+1+W[max(0,i-1-h)]);
        }
        for(let i=1;i<=r;i++)if(v[i]<Infinity)v[i]=max(0,v[i]-len);
    }
    return v[r]===0;
}

// Blocks in each selected interval share a fixed height u.
function savings(d,b){
    const table=row(b+1,a=>row(CLIP*a,s=>
        max(...row(d,u=>(a+1)*(phi4[d]-phi4[d-u])-(s+1)*phi3[u]))));
    return hi=>{
        const v=[0,0];
        for(let j=0;j<=b;j++){
            let w=v[j+1],s=0;
            for(let i=j;i>=0 && hi[i]!==CLIP;i--){
                s+=hi[i];
                w=max(w,v[i]+table[j-i+1][s]);
            }
            v.push(w);
        }
        return v.at(-1);
    };
}

function solver(b) {
    const advance=prep(M,b),initial=row(Z,()=>0);
    const save6=savings(6,b),save10=savings(10,b);
    const caches=row(b,()=>new WeakMap());
    function calc(lo) {
        let v=initial;
        for(let j=0;j<=b;j++){
            const cache=caches[j];
            if(!cache.has(v))cache.set(v,[]);
            const slot=cache.get(v);
            if(!slot[lo[j]])slot[lo[j]]=advance(v,j,lo[j]);
            v=slot[lo[j]];
        }
        return tail(v,lo[b+1]);
    }
    return function(r) {
        let boxes=0;
        const L=row(b+1,()=>2);
        function go(lo,hi) {
            boxes++;
            const B=max(pay(6,r,b)+max(extra(hi,b),save6(hi)),pay(10,r,b)+save10(hi));
            if(r>=19 && hi.reduce((s,l)=>s+upper(l),0)<B+64*r-1344)return;
            const gap=32*M-1249-calc(lo)-B;
            if(!Number.isFinite(gap))throw Error("bad number");
            if(gap<=0)return;
            if(r>=19 && !feasible(hi,r))return;
            let best=0,i=-1;
            for(let j=0;j<=b+1;j++) {
                const z=(hi[j]-lo[j])/(lo[j]+1)*(j===b+1?0.6:1);
                if(z>best){best=z;i=j;}
            }
            if(i<0)throw Error(JSON.stringify({b,r,lo,gap}));
            const mid=min(hi[i]-1,max(lo[i],Math.floor(Math.sqrt(lo[i]*hi[i]))));
            const u=hi.slice();u[i]=mid;
            const w=lo.slice();w[i]=mid+1;
            go(lo,u);go(w,hi);
        }
        go(L,L.map(()=>CLIP));
        return boxes;
    }
}

const solve=solver(b);
for(let r=21;r>=18;r--)console.log("b",b,"r",r,"boxes",solve(r));
}
module.exports={verify};
if(require.main===module) verify(7);
