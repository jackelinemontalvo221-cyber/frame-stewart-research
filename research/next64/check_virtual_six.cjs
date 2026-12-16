"use strict";
// Upper bounds on the cost of inserting a small four-peg tower.
// See virtual-six-auto.md. No data files or external libraries are used.

function graph(d) {
    const N=1<<d, size=1<<(2*d);
    // The low bit is the smallest disk. In a mask, 0 denotes the
    // unused peg of the block and 1 the other free peg at this move.
    function states(a,b) {
        return Array.from({length:N},(_,mask)=>{
            let p=0;
            for(let i=0;i<d;i++)p|=((mask>>i)&1 ? b : a)<<(2*i);
            return p;
        });
    }

    function distances(source) {
        const queue=[source],D=new Int16Array(size).fill(-1);
        D[source]=0;
        for(const p of queue){
            let used=0;
            for(let i=0;i<d && used<15;i++){
                const a=(p>>(2*i))&3;
                if(used>>a&1)continue;
                used|=1<<a;
                for(let b=0;b<4;b++)if(!(used>>b&1)){
                    const v=p+((b-a)<<(2*i));
                    if(D[v]<0){
                        D[v]=D[p]+1;
                        queue.push(v);
                    }
                }
            }
        }
        if(queue.length!==size)throw Error("incomplete graph");
        return D;
    }
    const D=states(0,1).map(distances);
    const inside=[states(0,2)];
    const crossing=[states(2,3),states(1,2),states(2,1)];
    // A previous mask may be chosen separately for each new mask and
    // each disposition of free pegs. Then take the worst disposition.
    function move(v,options) {
        return Array.from({length:N},(_,j)=>{
            let x=-Infinity;
            for(const B of options){
                let w=Infinity;
                for(let i=0;i<N;i++)w=Math.min(w,v[i]+D[i][B[j]]);
                x=Math.max(x,w);
            }
            return x;
        });
    }
    const init=D.map(row=>row[size-1]); // Peg 3 is the source.
    const enter=v=>move(v,crossing), inner=v=>move(v,inside);
    // The final peg is different from peg 0. It is either peg 1 or
    // one of the two pegs interchanged by the remaining symmetry.
    function finish(v) {
        let a=Infinity,b=Infinity;
        for(let i=0;i<N;i++){
            a=Math.min(a,v[i]+D[i][crossing[0][0]]);
            b=Math.min(b,v[i]+D[i][crossing[1][0]]);
        }
        return Math.max(a,b);
    }
    return {init,enter,inner,finish};
}

function fastVirtual(d=6) {
    if(!Number.isInteger(d)||d<1||d>6)throw RangeError("expected 1 to 6 virtual disks");
    const {init,enter,inner,finish}=graph(d);
    const phi=[0,1,3,5,9,13,17][d];
    if(init[0]!==phi)throw Error("tower transfer");
    const front=[null],states=new Map(),table=[];
    let maxLength=0;
    for(let k=0;k<front.length;k++){
        const next=[];
        let x=k===0 ? init : enter(front[k]);
        for(let l=2;;l++){
            if(l>100)throw Error("inner iteration failed to stabilize");
            const y=inner(x);
            if(y.some((z,i)=>z<x[i]))throw Error("length bound");
            const stable=y.every((z,i)=>z===x[i]);
            x=y;
            const base=finish(x),z=x.map(q=>q-base),key=z.join();
            if(!states.has(key)){
                states.set(key,front.length);
                front.push(z);
            }
            next.push([states.get(key),(k===0?2:1)*phi-base]);
            if(stable)break;
        }
        maxLength=Math.max(maxLength,next.length+1);
        table.push(next);
    }
    if(d===6 && (table.length!==260 || maxLength!==24))
        throw Error("unexpected state count or stabilization length");

    // Upper bounds for the first b+1 non-tail blocks. An optional
    // tail length at L[b+1] is ignored when b is supplied.
    const saving=(L,b=L.length-1)=>{
        if(!Number.isInteger(b)||b<0||b>=L.length)throw RangeError("block count");
        let state=0,total=0;
        for(let i=0;i<=b;i++){
            const l=L[i];
            if(l!==Infinity && (!Number.isInteger(l)||l<1))throw RangeError("length bound");
            const v=table[state];
            const [newState,gain]=v[Math.min(v.length-1,Math.max(0,l-2))];
            total+=gain;
            state=newState;
        }
        return total;
    };
    saving.stateCount=table.length;
    saving.maxLength=maxLength;
    return saving;
}

module.exports={fastVirtual};
if(require.main===module){
    const saving=fastVirtual(6);
    console.log("states",saving.stateCount,"stabilization by length",saving.maxLength);
    for(const l of [2,3,4,5,6,7,Infinity]){
        const row=[1,2,3,4,10,15].map(n=>saving(Array(n).fill(l)));
        console.log("length",l,"savings",row.join(" "));
    }
}
