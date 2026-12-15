// Every bit 1 denotes a minus sign. All row masks have top bit zero.
import assert from 'node:assert/strict';
const seed=[0,65535,1846784684,1038104290,1390773965,458462550,
484214974,1658460883,230085209,66740716,1370200874,191707701,
2064434160,648980246,913392443,506194115,2017210703,1806748711];
function wt(x){let s=0;while(x){x&=x-1;++s}return s}
for (const [i,x] of seed.entries()){
  assert(x>=0 && x<2**31);
  for(const y of seed.slice(0,i))assert.equal(wt(x^y),16);
}
const key=(x,high)=>seed.map(row=>high?16-wt(x^(row>>>16)):wt(x^(row&65535))).join(',');
const low=new Set();
for(let x=0;x<65536;++x)low.add(key(x,false));
for(let x=0;x<65536;++x)assert(!low.has(key(x,true)));
console.log('18 x 32 seed. All 153 row pairs orthogonal. Checked 2^16 low halves against 2^16 high halves. No sign extension.');
// Test interpolation at inputs that need not be signs by summing the Lagrange basis.
for (const p of [3,5,7]){
  const inv2=(p+1)/2;
  for(let c=0;c<p**5;++c){
    const z=Array.from({length:5},(_,i)=>Math.floor(c/p**i)%p);
    const y=[1,p-1].find(s=>z.filter(w=>w===s).length>=3);
    if(!y)continue;
    let m=0;
    for(let v=0;v<32;++v){
      let a=wt(v)>2?1:-1;
      for(let j=0;j<5;++j)a=(a*(1+(((v>>>j)&1)?z[j]:-z[j]))*inv2)%p;
      m+=a;
    }
    assert.equal(((m%p)+p)%p,y);
  }
  console.log('Majority on 5 inputs, all strict sign majorities with arbitrary other values mod '+p+' passed.');
}
