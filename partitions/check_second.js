// Second checker of the partitions (Node.js, BigInt only; code and method differ from the first one).
// usage: node check_second.js cert.json
// All coordinates are brought to one denominator and become integers.
// Tiling: any two pieces are separated by the line through an edge of one of them, and the areas add up to the square.
// Outer circle: not taken from the certificate; the smallest circle is found among the circles through 2 or 3 vertices.
// Inner circle: only its centre is taken from the certificate; the least squared distance to the edges is computed here.
// Test: Rmin^2 <= gamma^2 * min dist^2.
const fs=require('fs');const d=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const fail=m=>{console.log('NG',m);process.exit(1)};
const abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
const parse=s=>{s=String(s).trim();let m;
 if(m=s.match(/^(-?\d+)\/(\d+)$/)){if(BigInt(m[2])==0n)fail('zero denominator');return[BigInt(m[1]),BigInt(m[2])]}
 if(m=s.match(/^(-?\d+)$/))return[BigInt(m[1]),1n];fail('number format '+s)};
const VR=d.vertices.map(v=>v.map(parse)),CR=d.pieces.map(p=>[parse(p.in[0]),parse(p.in[1])]);
let D=1n;const lcm=q=>{D=D/gcd(D,q)*q};VR.forEach(v=>v.forEach(q=>lcm(q[1])));CR.forEach(v=>v.forEach(q=>lcm(q[1])));
const I=q=>q[0]*(D/q[1]);const V=VR.map(v=>v.map(I)),C=CR.map(v=>v.map(I));const[gn,gd]=parse(d.gamma);
if(gn<=0n)fail('gamma');
const cr=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const polys=d.pieces.map(p=>p.v.map(i=>{if(!Number.isInteger(i)||i<0||i>=V.length)fail('index');return V[i]}));
let A=0n;
polys.forEach((q,k)=>{const n=q.length;if(n<3)fail('number of vertices');
 q.forEach(v=>{if(v[0]<0n||v[1]<0n||v[0]>D||v[1]>D)fail('outside the square')});
 // convex: all turns to the left, and the direction enters the upper half plane exactly once (one turn in total)
 let ups=0;const E=q.map((a,i)=>[q[(i+1)%n][0]-a[0],q[(i+1)%n][1]-a[1]]);
 const up=e=>e[1]>0n||(e[1]===0n&&e[0]>0n);
 E.forEach((e,i)=>{const f=E[(i+1)%n];if(e[0]*f[1]-e[1]*f[0]<=0n)fail('piece '+k+' not strictly convex');if(!up(e)&&up(f))ups++});
 if(ups!==1)fail('piece '+k+' turns more than once');
 for(let i=0;i<n;i++){const a=q[i],b=q[(i+1)%n];A+=a[0]*b[1]-a[1]*b[0]}});
if(A!==2n*D*D)fail('the areas do not add up to the square');
const sep=(p,q)=>p.some((a,i)=>{const b=p[(i+1)%p.length];return q.every(c=>cr(a,b,c)<=0n)});
for(let i=0;i<polys.length;i++)for(let j=0;j<i;j++)if(!sep(polys[i],polys[j])&&!sep(polys[j],polys[i]))fail(`pieces ${i} and ${j} overlap`);
let worst=0;
polys.forEach((q,k)=>{const n=q.length;
 // smallest enclosing circle: centre (X/W,Y/W), W>0; for each candidate the largest squared distance, then the minimum
 let best=null;const tryc=(X,Y,W)=>{if(W<0n){X=-X;Y=-Y;W=-W}let m=0n;for(const v of q){const x=v[0]*W-X,y=v[1]*W-Y,s=x*x+y*y;if(s>m)m=s}
  const w2=W*W;if(!best||m*best[1]<best[0]*w2)best=[m,w2]};
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){tryc(q[i][0]+q[j][0],q[i][1]+q[j][1],2n);
  for(let l=0;l<j;l++){const a=q[i],bx=q[j][0]-a[0],by=q[j][1]-a[1],cx=q[l][0]-a[0],cy=q[l][1]-a[1],w=2n*(bx*cy-by*cx);if(w===0n)continue;
   const b2=bx*bx+by*by,c2=cx*cx+cy*cy;tryc(a[0]*w+cy*b2-by*c2,a[1]*w+bx*c2-cx*b2,w)}}
 const c=C[k];
 for(let i=0;i<n;i++){const a=q[i],b=q[(i+1)%n],s=cr(a,b,c);if(s<=0n)fail('piece '+k+' centre outside');
  const L=(b[0]-a[0])**2n+(b[1]-a[1])**2n; // distance^2 = s^2/L
  // best0/best1 <= g^2 s^2/L
  if(best[0]*gd*gd*L>gn*gn*s*s*best[1])fail('piece '+k+' ratio exceeds gamma');
  const r2=Number((best[0]*L*10n**30n)/(best[1]*s*s))/1e30;worst=Math.max(worst,Math.sqrt(r2))}});
console.log(`OK pieces=${polys.length} vertices=${V.length} gamma=${d.gamma} largest ratio (computed)=${worst.toFixed(12)}`);
