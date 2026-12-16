"use strict";
// Independent distances for old disks only. The only imported quantities
// are the lower bounds being tested, exactly as used in the proof script.
const {edges}=require("../next64/check_persistent_all.cjs");

function compare(n) {
    // Peg 4 is x. Each disk stores one base-5 digit, smallest disk first.
    const count=5**n;
    const outgoing=new Int32Array(10*count),degree=new Uint8Array(count);
    const exterior=new Uint8Array(count),height=new Uint8Array(count);
    for(let p=0;p<count;p++) {
        let used=0,v=p,place=1;
        for(let disk=0;disk<n;disk++){
            const a=v%5;
            if(a===4)height[p]++;
            if(!(used>>a&1)){
                used|=1<<a;
                for(let b=0;b<5;b++)if(!(used>>b&1)){
                    if(degree[p]===10)throw Error("too many edges");
                    outgoing[10*p+degree[p]++]=p+(b-a)*place;
                }
            }
            place*=5;
            v=Math.floor(v/5);
        }
        exterior[p]=used&15;
    }
    const atMostTwo=[],withoutZero=[],pair=Array.from({length:16},()=>[]);
    for(let p=0;p<count;p++){
        const mask=exterior[p];
        if([7,11,13,14,15].includes(mask))continue;
        atMostTwo.push(p);
        if(!(mask&1))withoutZero.push(p);
        for(const u of [3,5,9,12])if(!(mask&~u))pair[u].push(p);
    }

    // Vertex p+count has already seen x empty at least once.
    // Restrict the last observation to a set of positions, then allow
    // arbitrary legal moves until the next observation. Integer buckets
    // implement multi-source shortest paths with nonuniform entry costs.
    function extend(cost,set){
        const bins=[],D=new Float64Array(2*count).fill(Infinity);
        function relax(p,d){
            if(d>=D[p])return;
            D[p]=d;
            if(!bins[d])bins[d]=[];
            bins[d].push(p);
        }
        for(const p of set) {
            relax(height[p]?p:p+count,cost[p]);
            relax(p+count,cost[p+count]);
        }
        for(let d=0;d<bins.length;d++)if(bins[d])for(const code of bins[d]){
            if(D[code]!==d)continue;
            const seen=code>=count,p=seen?code-count:code;
            for(let i=0;i<degree[p];i++){
                const q=outgoing[10*p+i];
                relax(seen||!height[q]?q+count:q,d+1);
            }
        }
        return D;
    }

    let checked=0,tight=0;
    for(let p=0;p<=n;p++){
        const initial=new Float64Array(2*count).fill(Infinity);
        for(const v of pair[3])if(height[v]===p)initial[v]=0;
        const first=extend(initial,pair[3]);
        function audit(cost,l,word){
            for(const mode of ["stay","forward"]){
                const optimum=new Float64Array(n+1).fill(Infinity);
                for(const v of atMostTwo){
                    const u=height[v];
                    optimum[u]=Math.min(optimum[u],cost[v+count]);
                    if(mode==="stay")optimum[u]=Math.min(optimum[u],cost[v]);
                }
                for(let u=0;u<=n;u++){
                    const bound=edges[l][mode][n][p][u],actual=optimum[u];
                    if(!Number.isSafeInteger(bound)||!Number.isSafeInteger(actual)||bound>actual)
                        throw Error(JSON.stringify({n,p,u,l,word,mode,bound,actual}));
                    checked++;
                    if(bound===actual)tight++;
                }
            }
        }
        // For l=2, retain a single disjoint observation or two
        // observations whose consecutive intersections remove 1, then 0.
        audit(extend(first,pair[12]),2,[1]);
        const second=extend(first,pair[5]);
        audit(extend(second,withoutZero),2,[1,2]);
        // For l=3,4 the unused exterior peg is 0, the other free
        // pegs form the word. Peg 0 must be cleared afterwards.
        for(const f of [1,3]){
            const third=extend(second,pair[1+(1<<f)]);
            audit(extend(third,withoutZero),3,[1,2,f]);
            for(const y of [1,2,3])if(y!==f){
                const fourth=extend(third,pair[1+(1<<y)]);
                audit(extend(fourth,withoutZero),4,[1,2,f,y]);
            }
        }
    }
    if(checked!==16*(n+1)**2)throw Error("coverage");
    return {checked,tight};
}

let total=0,equal=0;
for(let n=1;n<=8;n++){
    const {checked,tight}=compare(n);
    console.log("n",n,"positions",5**n,"checked",checked,"tight",tight);
    total+=checked;
    equal+=tight;
}
if(total!==4544)throw Error("comparison count");
console.log("checked",total,"tight",equal,"violations",0);
