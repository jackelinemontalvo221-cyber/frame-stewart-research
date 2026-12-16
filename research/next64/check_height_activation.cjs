"use strict";
// Verification for height-activation.md. First run check_height_split.py.
const {max,min}=Math;
const {row,phi4,phi3,pay,W,Z,prep,tail}=require("./check_height_budget.cjs");
const M=83, CLIP=40, upper=k=>k===CLIP?Infinity:k;
const A=[0,7,13,13,18,19,20,21];
const T=[0,6,6,11,12,13,13,17];

// A block with d>=2 launches, i earlier active disks on its three pegs.
const choices=row(CLIP,k=>{
    const out=[];
    for(let d=2;d<=7;d++)for(let i=0;i+d<=8;i++){
        if(i && min(i,2)+(2**(d-1)-1)*2**(i-1)>63)continue;
        if((2**(d-1)-1)*2**i+1>upper(k))continue;
        out.push([d,i]);
    }
    return out;
});
function capacity(hi,indices) {
    let prefix=0,count=0,j=0;
    for(const index of indices){
        let frozen=T[j];
        while(phi4[frozen]>prefix)frozen--;
        let next=count+1;
        for(const [d,i] of choices[hi[index]])
            next=max(next,d+min(count,i+frozen));
        prefix+=upper(hi[index]);
        count=min(next,A[++j]);
        while(count>0 && W[count-1]+1>prefix)count--;
    }
    return count;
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
    return function(r,e) {
        const full=row(b,j=>j),L=row(b+1,()=>2),checks=[];
        if(e===0){
            checks.push([W[r-1]+1,full,r]);
        } else if(e>0){
            const s=r-e;
            L[b+1]=min(CLIP,2**(e-1));
            checks.push([phi4[s],full,s],
                        [W[s-1]+1,full.slice(0,-1),s],
                        [W[s-1]+1,full.slice(1).reverse(),s]);
        }
        let boxes=0;
        function go(lo,hi) {
            boxes++;
            for(const [cost,I,n] of checks){
                if(capacity(hi,I)<n)return;
                let rem=cost,large=-1;
                for(const j of I){
                    if(hi[j]===CLIP){
                        if(large>=0){rem=0; break;}
                        large=j;
                    } else rem-=hi[j];
                }
                if(large>=0)lo[large]=max(lo[large],min(CLIP,rem));
                else {
                    if(rem>0)return;
                    for(const j of I)lo[j]=max(lo[j],hi[j]+rem);
                }
            }
            const B=max(pay(6,r,b)+save6(hi),pay(10,r,b)+save10(hi));
            if(r>=18 && hi.reduce((s,l)=>s+upper(l),0)<B+64*r-1344)return;
            const gap=32*M-1249-calc(lo)-B;
            if(!Number.isFinite(gap))throw Error("bad number");
            if(gap<=0)return;
            let best=0,i=-1;
            for(let j=0;j<=b+1;j++) {
                const z=(hi[j]-lo[j])/(lo[j]+1)*(j===b+1?0.6:1);
                if(z>best){best=z;i=j;}
            }
            if(i<0)throw Error(JSON.stringify({b,r,e,lo,gap}));
            const mid=min(hi[i]-1,max(lo[i],Math.floor(Math.sqrt(lo[i]*hi[i]))));
            const u=hi.slice();u[i]=mid;
            const w=lo.slice();w[i]=mid+1;
            go(lo,u);go(w,hi);
        }
        go(L,L.map(()=>CLIP));
        return boxes;
    }
}

for(const b of [5,6]){
    const solve=solver(b);
    for(let r=17;r<=21;r++) {
        let n=0;
        if(r===17)n=solve(r,-1);
        else{
            n=solve(r,0);
            for(let e=max(1,r-T[b+1]);e<=7;e++)n+=solve(r,e);
        }
        console.log("b",b,"r",r,"boxes",n);
    }
}
