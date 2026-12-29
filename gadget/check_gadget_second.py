#!/usr/bin/env python3
"""Second check of the gadgets of Section 4 and of the distortion lemma: a program written separately from check_gadget.py,
from the text of the proof and the numbers of the certificate, before that program was read; both were later revised together. Both were written by the same
AI system. Python 3 standard library only. Accept/reject decisions are made with integers (fixed point, S = 10^40) or
fractions and explicit error bounds. Floating point only proposes centres of circles, their points of contact and starting
values for roots, which are then verified, and is used to print.
usage: python3 check_gadget_second.py [gadget_cert.json]"""
import json,os,sys,math
from fractions import Fraction as Fr
from math import isqrt
from itertools import combinations
if not __debug__: sys.exit("run without -O: the checks are assert statements")
S=10**40
E=10**10            # bound for the error of a vertex (10^-30)
SQ3=isqrt(3*S*S)    # sqrt(3) from below (error one unit)
def fx(fr): fr=Fr(fr); return fr.numerator*S//fr.denominator
def cmul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def cpow(a,n):
    r=(1,0)
    for _ in range(n): r=cmul(r,a)
    return r
def power(z,p,q):
    """z^{p/q} (principal value; power_arg takes the argument separately) in integers; the error is bounded by the residual"""
    x,y=z[0]/S,z[1]/S
    return power_arg(z,p,q,math.atan2(y,x))
def power_arg(z,p,q,arg):
    m=math.hypot(z[0]/S,z[1]/S)
    w=(m**(p/q)*math.cos(arg*p/q), m**(p/q)*math.sin(arg*p/q))
    W=(int(w[0]*2**60)*S>>60, int(w[1]*2**60)*S>>60)
    Zp=cpow(z,p)                     # /S^p
    for _ in range(4):               # Newton: w -= (w^q - z^p)/(q w^{q-1})
        A=cpow(W,q); T=(Zp[0]*S**(q-p),Zp[1]*S**(q-p))   # both /S^q
        D=(A[0]-T[0],A[1]-T[1]); B=cpow(W,q-1); n2=B[0]**2+B[1]**2
        N=cmul(D,(B[0],-B[1]))
        W=(W[0]-N[0]//(q*n2),W[1]-N[1]//(q*n2))
    A=cpow(W,q); D2=(A[0]-Zp[0]*S**(q-p))**2+(A[1]-Zp[1]*S**(q-p))**2
    res=isqrt(D2)+1                  # |w0^q - z^p|*S^q
    # The residual |w^q - z^p| is the product of the distances of w from the q roots of x^q = z^p. The roots lie on a circle about 0,
    # 360/q degrees apart, so the nearest one is the one with the nearest argument, and the arguments of all others differ from
    # that of w by at least 180/q degrees. A point at an angle phi from w has distance at least |w| sin(phi) from w (at least |w| if
    # phi >= 90 degrees). For q <= 10 the q-1 other factors are at least |w| sin 18 deg = |w| (sqrt(5)-1)/4 > 0.3 |w|, hence
    # the distance from the nearest root is at most residual/(0.3|w|)^(q-1).
    absw=isqrt(W[0]**2+W[1]**2)      # from below
    assert 2<=q<=10 and absw>0; k=Fr(absw,S)*Fr(3,10)
    err=Fr(res,S**q)/k**(q-1)
    assert err*S < E//4, "root err"
    # the branch (the root is within 10^-30 of w): the principal value of z^{1/q} = z/w has an argument of absolute value at most 180/q degrees, and for the
    # other roots w it is at least 180/q >= 18 degrees; here it is less than 16.7 degrees
    assert p==q-1 and q<=10; t=cmul(z,(W[0],-W[1])); assert t[0]>0 and 10*abs(t[1])<3*t[0], "branch"
    return W

def fl(poly): return [(a/S,b/S) for a,b in poly]
def mec(P):
    best=None
    def ok(c,r2): return all((p[0]-c[0])**2+(p[1]-c[1])**2<=r2*(1+1e-13)+1e-15 for p in P)
    for a,b in combinations(P,2):
        c=((a[0]+b[0])/2,(a[1]+b[1])/2); r2=((a[0]-b[0])**2+(a[1]-b[1])**2)/4
        if ok(c,r2) and (best is None or r2<best[1]): best=(c,r2)
    for a,b,d in combinations(P,3):
        ax,ay=a;bx,by=b[0]-ax,b[1]-ay;cx,cy=d[0]-ax,d[1]-ay
        D=2*(bx*cy-by*cx)
        if abs(D)<1e-12: continue
        ux=(cy*(bx*bx+by*by)-by*(cx*cx+cy*cy))/D; uy=(bx*(cx*cx+cy*cy)-cx*(bx*bx+by*by))/D
        c=(ax+ux,ay+uy); r2=ux*ux+uy*uy
        if ok(c,r2) and (best is None or r2<best[1]): best=(c,r2)
    return best[0]
def mec_dist(P):
    """bounds for the distance of the centre o of the smallest enclosing circle of P from the origin, in units 1/S.
    For weights l_i >= 0 with sum 1 the radius satisfies rho^2 >= sum l_i |p_i|^2 - |sum l_i p_i|^2, and some vertex has distance^2
    at least rho^2 + |o-C|^2 from any point C. The weights and the points of contact are proposed in floating point."""
    f=fl(P); c=mec(f); d=[(a-c[0])**2+(b-c[1])**2 for a,b in f]; T=[i for i in range(len(f)) if d[i]>max(d)-1e-9]; best=None
    for k in (2,3):
        for t in combinations(T,k):
            if k==2: w=[.5,.5]
            else:
                (ax,ay),(bx,by),(cx,cy)=(f[i] for i in t); D=(bx-ax)*(cy-ay)-(by-ay)*(cx-ax)
                w=[((bx-c[0])*(cy-c[1])-(by-c[1])*(cx-c[0]))/D,((cx-c[0])*(ay-c[1])-(cy-c[1])*(ax-c[0]))/D]; w.append(1-w[0]-w[1])
            W=[max(0,round(x*10**15)) for x in w]; n=sum(W)
            m=[sum(a*P[i][j] for a,i in zip(W,t)) for j in (0,1)]
            low=Fr(sum(a*(P[i][0]**2+P[i][1]**2) for a,i in zip(W,t)),n)-Fr(m[0]**2+m[1]**2,n*n)      # lower bound for rho^2
            if best is None or low>best: best=low
    C=(fx(Fr(c[0])),fx(Fr(c[1]))); R2=max((p[0]-C[0])**2+(p[1]-C[1])**2 for p in P)
    e=isqrt(math.ceil(max(0,R2-best))+10**4*S)+1+E;      # the slack covers errors of the points up to 100 units
    r=isqrt(C[0]**2+C[1]**2)
    return r-e,r+1+e
def inc(P):
    n=len(P); L=[]
    for i in range(n):
        a,b=P[i],P[(i+1)%n]; dx,dy=b[0]-a[0],b[1]-a[1]; l=math.hypot(dx,dy)
        L.append((-dy/l,dx/l,(-dy*a[0]+dx*a[1])/l))    # n·x - d >= r
    best=(-1,None)
    for A in combinations(L,3):
        M=[[u[0],u[1],-1,u[2]] for u in A]
        def det(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
        d=det([r[:3] for r in M])
        if abs(d)<1e-12: continue
        s=[]
        for j in range(3):
            m=[r[:3] for r in M]
            for i in range(3): m[i][j]=M[i][3]
            s.append(det(m)/d)
        if s[2]>best[0] and all(u[0]*s[0]+u[1]*s[1]-u[2]>=s[2]-1e-11 for u in L): best=(s[2],(s[0],s[1]))
    return best[1]
def ratio_ub(poly,e=E):
    """checks strict convexity (with the error e) and returns an upper bound for the ratio, as a fraction"""
    n=len(poly); assert n>=3
    for i in range(n):
        a,b,c=poly[i],poly[(i+1)%n],poly[(i+2)%n]
        u=(b[0]-a[0],b[1]-a[1]);v=(c[0]-b[0],c[1]-b[1])
        cr=u[0]*v[1]-u[1]*v[0]
        L=max(abs(u[0])+abs(u[1]),abs(v[0])+abs(v[1]))
        assert cr>4*e*L+4*e*e, "not strictly convex"
        # every other vertex is to the left of every edge: the polygon is convex and runs around once
        assert all(u[0]*(poly[k][1]-a[1])-u[1]*(poly[k][0]-a[0])>0 for k in range(n) if k not in (i,(i+1)%n)), "not convex"
    f=fl(poly); c=mec(f); C=(fx(Fr(c[0])),fx(Fr(c[1])))
    R=max(isqrt((p[0]-C[0])**2+(p[1]-C[1])**2) for p in poly)+1+2*e
    c=inc(f); C=(fx(Fr(c[0])),fx(Fr(c[1]))); r=None
    for i in range(n):
        a,b=poly[i],poly[(i+1)%n]; u=(b[0]-a[0],b[1]-a[1])
        cr=u[0]*(C[1]-a[1])-u[1]*(C[0]-a[0]); assert cr>0
        d=cr//(isqrt(u[0]**2+u[1]**2)+1)-2*e
        r=d if r is None else min(r,d)
    return Fr(R,r), R, r
def up(fr,k=6): return -((-fr.numerator*10**k)//fr.denominator)/10**k

cert=json.load(open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'gadget_cert.json')))
G1={k:(fx(Fr(int(v[0]),10**9)),fx(Fr(int(v[1]),10**9))) for k,v in cert['G1'].items()}
GAMMA_UB=Fr(12886,10000)

# ---------- 1. G1 (the strip), with a naming scheme of its own ----------
# feet at u=0,2,4,...; cells: house H_k (between feet k and k+1), lattice points of the rows j>=3
def g1vertex(kind,b,m,frac):
    """vertex between rows b and b+1. kind='s' (two cells below, one above) / 't' (one below, two above).
    m = twice the abscissa, in the coordinate u of the feet. Returns (x,y) in fixed point"""
    period=m//4*4; r=m-period       # 2u modulo 4
    base=period*S//2
    tab={('s',3,1):('s_3_0',1),('s',3,3):('s_3_0',-1),('t',3,0):('t_3_0',1),('t',3,2):('t_3_1',1),
         ('s',4,2):('s_4_0',1),('s',4,0):('s_4_1',0),('t',4,1):('t_4_0',1),('t',4,3):('t_4_0',-1)}
    if b in(3,4):
        nm,sg=tab[(kind,b,r)]; x,y=G1[nm]
        if sg==0:                    # s_4_1 is given with x=2, congruent to 0
            assert x==2*S; return (base,y)
        return (base+x if sg==1 else base+2*S-x, y)
    y=(Fr(b)+(Fr(1,3) if kind=='s' else Fr(2,3)))
    return (m*S//2, y.numerator*SQ3//(2*y.denominator))
P1=G1['p'];A1=G1['a']
def regular(b,m):
    """the cell of the lattice point (m/2, b*sqrt(3)/2), b>=4"""
    return [g1vertex('s',b-1,m,0),g1vertex('t',b-1,m+1,0),g1vertex('s',b,m+1,0),g1vertex('t',b,m,0),g1vertex('s',b,m-1,0),g1vertex('t',b-1,m-1,0)]
def g1cells():
    out={}
    out['house']=[(0,0),(2*S,0),(P1[0]+2*S,P1[1]),(2*S-A1[0],A1[1]),A1,P1]
    # lattice point (row b, x=m/2)
    def cell(b,m):
        # lower vertices, between rows b-1 and b: 's' straight below, 't' left and right
        # upper vertices, between rows b and b+1: 't' straight above, 's' left and right
        if b==3: raise ValueError
        return regular(b,m)
    neg=lambda p:(-p[0],p[1])
    out['row 3 x=0']=[P1,A1,g1vertex('s',3,1,0),g1vertex('t',3,0,0),g1vertex('s',3,-1,0),neg(A1)]
    out['row 3 x=1']=[A1,(2*S-A1[0],A1[1]),g1vertex('s',3,3,0),g1vertex('t',3,2,0),g1vertex('s',3,1,0)]
    out['row 4 x=1/2']=cell(4,1); out['row 4 x=3/2']=cell(4,3)
    out['row 5 x=0']=cell(5,0); out['row 5 x=1']=cell(5,2)
    out['row 6']=cell(6,1); out['row 7']=cell(7,2)
    return out
def main():
    cells=g1cells(); types={}
    mx=Fr(0)
    for k,p in cells.items():
        q,R,r=ratio_ub(p); types[k]=(p,q); mx=max(mx,q); print('G1',k,len(p),'sides, ratio ≤',up(q))
    print('G1 maximum ≤',up(mx)); assert mx<=Fr(126323,100000)
    # Matching in the strip of period 2. The edges are sorted by the classes of their end points modulo the period, but two edges
    # are matched only if their full displacement vectors are opposite (up to 10^-30), not just their end points modulo 2.
    def key(p): return ((p[0]+E)%(2*S)//(4*E),(p[1]+E)//(4*E))
    def unmatched(cs):
        ed={}
        for k,p in cs.items():
            for i in range(len(p)):
                a,b=p[i],p[(i+1)%len(p)]; d=(b[0]-a[0],b[1]-a[1]); l=ed.setdefault((key(a),key(b)),[])
                assert all(max(abs(d[0]-x[0]),abs(d[1]-x[1]))>E for x,_,_ in l),('edge used twice',k); l.append((d,k,(a,b)))
        return [(k,e) for (u,v),l in ed.items() for d,k,e in l if sum(max(abs(d[0]+x[0]),abs(d[1]+x[1]))<E for x,_,_ in ed.get((v,u),[]))!=1]
    rows={k:p for k,p in cells.items() if k not in('row 6','row 7')}
    for b,ms in((6,(1,3)),(7,(0,2))):
        for m in ms: rows[f'row {b} x={m}/2']=regular(b,m)
    free=unmatched(rows); base=[(k,e) for k,e in free if e==((0,0),(2*S,0))]; top=[(k,e) for k,e in free if e!=((0,0),(2*S,0))]
    print('G1 cells with unmatched edges, rows 3 to 7:',sorted({k for k,_ in base}),sorted({k for k,_ in top}))
    assert [k for k,_ in base]==['house'] and len(top)==4 and all(k.startswith('row 7') and min(a[1],b[1])>=g1vertex('s',7,1,0)[1]-E for k,(a,b) in top)
    # from row 5 on the upper and from row 6 on all vertices are those of regular hexagons, so the matching of rows 6 and 7 repeats
    # mirror symmetry in x=0 and (with the period) in x=1: the mirror image of a cell is, up to a multiple of the period and 10^-30, a cell
    def same(p,q):
        k=round((sum(a[0] for a in p)-sum(a[0] for a in q))/(2*S*len(p)))*2*S if len(p)==len(q) else 0
        return len(p)==len(q) and all(any(abs(a[0]-b[0]-k)<E and abs(a[1]-b[1])<E for b in q) for a in p)
    assert all(any(same([(-a[0],a[1]) for a in p],q) for q in rows.values()) for p in rows.values()), "mirror symmetry"
    print('G1 is symmetric under x -> -x and x -> 2-x')
    # no overlap: the areas of the cells of one period up to row 5 add up to the area of the region below the top of row 5
    ar=lambda p:sum(p[i][0]*p[(i+1)%len(p)][1]-p[i][1]*p[(i+1)%len(p)][0] for i in range(len(p)))
    tot=sum(ar(cells[k]) for k in ['house','row 3 x=0','row 3 x=1','row 4 x=1/2','row 4 x=3/2','row 5 x=0','row 5 x=1'])
    top=[g1vertex('s',5,m,0) if m%2 else g1vertex('t',5,m,0) for m in range(4,-1,-1)]
    region=[(0,0),(2*S,0)]+top
    print('G1 difference of areas (doubled, unit 10^-30)',(tot-ar(region))//(S*E)); assert abs(tot-ar(region))<100*S*E

    # ---------- 2. the distortion lemma for each type of cell ----------
    def lemD(name,poly,e,rho,cap):
        q,R,r=ratio_ub(poly)
        # R, r: radii of the two circles of T; upper bound for eta as a fraction
        R=Fr(R,S);r=Fr(r,S); n=len(poly)
        L=max(Fr(isqrt((poly[i][0]-poly[i-1][0])**2+(poly[i][1]-poly[i-1][1])**2)+1+4*E,S) for i in range(n))
        def cr(i):
            a,b,c=poly[i-2],poly[i-1],poly[i]; return (b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])
        m=min(Fr(cr(i),S*S) for i in range(n))-Fr(8*E,S)*L
        # ρ^{1-e}(ρ-R)^{e-2} = (ρ/(ρ-R))^{1-e}/(ρ-R) ; Taylor polynomial of degree 3 (an upper bound, the fourth derivative is negative)
        x=R/(rho-R); a_=1-e
        eta=a_/2*R*R/(rho-R)*(1+a_*x+a_*(a_-1)/2*x*x+a_*(a_-1)*(a_-2)/6*x**3)
        ub=(R+eta)/(r-eta); conv=m>4*eta*L+4*eta*eta
        print('  distortion lemma,',name,'ρ=%s η≤%.6f ratio≤%.6f convex:%s margin %.4f>%.4f'%(rho,float(eta),up(ub),conv,float(m),float(4*eta*L+4*eta*eta)))
        assert conv and ub<=cap; return ub
    hexa=cells['row 7']
    print('G2, far cells (ρ≥12, e=9/10)')
    RHO=Fr(12)
    far=max(lemD(k,p,Fr(9,10),RHO,Fr(128037,100000)) for k,p in cells.items())
    print('G2 far cells, maximum ≤',up(far))
    # ---------- 3. G3 ----------
    # the apex
    # regular heptagon: ratio 1/cos(π/7); cos(π/7) is the largest root of 8x^3-4x^2-4x+1
    x=Fr(9009688679,10**10); g=lambda x:8*x**3-4*x**2-4*x+1
    assert g(x)<0 and g(x+Fr(1,10**9))>0 and all(24*y*y-8*y-4>0 for y in (Fr(9,10),))
    print('G3 apex ≤',up(1/x)); assert 1/x<=Fr(110993,100000)
    # a neighbour (distance 1, direction 0): the six vertices of the hexagon under z^{6/7}
    hv=[(S//2,SQ3//6),(S//2,-SQ3//6)]
    # centre (1,0), vertices (1/2,±√3/6),(1,±√3/3),(3/2,±√3/6)
    H=[(S//2,-(SQ3//6)),(S,-(SQ3//3)),(3*S//2,-(SQ3//6)),(3*S//2,SQ3//6),(S,SQ3//3),(S//2,SQ3//6)]
    q,_,_=ratio_ub([power(v,6,7) for v in H]); print('G3 neighbours ≤',up(q)); assert q<=Fr(116182,100000)
    g3=lemD('regular hexagon, distance √3',hexa,Fr(6,7),Fr(SQ3,S)-Fr(1,10**30),Fr(1254,1000)); print('G3 far cells ≤',up(g3))
    assert g3<=Fr(12534,10000)
    # ---------- 4. G2 ----------
    # lattice point (a,b) = a+bω, ω=e^{2πi/3}. Wall 1 = positive real axis (row b), wall 2 = direction ω (row a). a,b>=3.
    # a vertex is the frozenset of the three cells that meet there; 'W1','W2' are the outside
    over={}
    def conv(t):
        t=t.strip()
        if t in("'K'","'W1'","'W2'"): return t.strip("'")
        a=t.strip('()').split(','); return ('H',int(a[1]),int(a[2])) if 'H' in a[0] else (int(a[1]),int(a[2]))
    def mir(c):
        if c=='K': return c
        if c in('W1','W2'): return 'W2' if c=='W1' else 'W1'
        if c[0]=='H': return ('H',3-c[1],c[2])
        return (c[1],c[0])
    # reflection z -> e^{i108°} conj(z); sin 54° = (1+√5)/4
    s54=(S+isqrt(5*S*S))//4; c54=isqrt(S*S-s54*s54)      # errors of a few units
    c108=(2*c54*c54-S*S)//S; s108=2*c54*s54//S
    def mirpt(p): return ((c108*p[0]+s108*p[1])//S,(s108*p[0]-c108*p[1])//S)
    for ent in cert['G2']:
        k=frozenset(conv(t) for t in ent['k'])
        if ent['kind']=='bis':
            t=fx(Fr(int(ent['t']),10**9)); v=(t*c54//S,t*s54//S); assert k not in over; over[k]=v
        else:
            v=tuple(fx(Fr(int(x),10**9)) for x in ent['x']); assert k not in over; over[k]=v
            k2=frozenset(mir(c) for c in k); assert k2!=k; assert k2 not in over; over[k2]=mirpt(v)
    used=set()
    def flat(k,wall):
        """flat position in the strip along the wall (first foot at 1.5); written for wall 1, wall 2 by reflection"""
        ks=[c for c in k]
        hs=sorted([c for c in ks if c[0]=='H'],key=str); ls=[c for c in ks if c[0] not in('H','K','W1','W2')]
        if 'W1' in ks:    # foot
            if 'K' in ks: i=0
            else: i=max(h[2] for h in hs)
            return (Fr(3,2)+2*i,Fr(0))
        if hs or 'K' in ks:
            if len(ls)==1:  # p
                i=0 if 'K' in ks else max(h[2] for h in hs); return ('G',2*i,'p')
            i=hs[0][2]; lo=min(ls); vall=[c for c in ls if (c[0]-3)%2==0][0]; j=(vall[0]-3)//2
            return ('G',2*j,'a+' if j==i else 'a-')
        ls.sort(); b=min(c[1] for c in ls); low=[c for c in ls if c[1]==b]
        if len(low)==2: kind='s'; m=2*min(c[0] for c in low)+1-b
        else: kind='t'; m=2*low[0][0]-b
        return ('T',kind,b,m-3)     # coordinate of the feet u = x-3/2
    def flatpt(k):
        rows=lambda i:min(c[i] for c in k if c[0] not in('H','K','W1','W2'))
        w=None
        if any(c in('W1',) or c[0]=='H' and c[1]==1 for c in k): w=1
        if any(c in('W2',) or c[0]=='H' and c[1]==2 for c in k): assert w is None,('both walls',k); w=2
        if w is None:
            in1=rows(1)<=4; in2=rows(0)<=4
            assert not(in1 and in2),('vertex on both strips without a position',k)
            w=2 if in2 else 1
        kk=k if w==1 else frozenset(mir(c) for c in k)
        f=flat(kk,1); X=3*S//2
        if len(f)==2: p=(fx(f[0]),0)
        elif f[0]=='G':
            base=X+f[1]*S
            p=(base+P1[0],P1[1]) if f[2]=='p' else (base+A1[0] if f[2]=='a+' else base-A1[0],A1[1])
        else:
            x,y=g1vertex(f[1],f[2],f[3],0); p=(x+X,y)
        if w==2:    # reflection z -> e^{i120°} conj z
            p=((-S*p[0]+SQ3*p[1])//(2*S),(SQ3*p[0]+S*p[1])//(2*S))
        return p
    memo={}
    def pos(k):
        if k in memo: return memo[k]
        if k in over: used.add(k); memo[k]=over[k]; return over[k]
        z=flatpt(k); w=power(z,9,10); v=(w[0]*10//9,w[1]*10//9); memo[k]=v; return v
    def polyof(c):
        F=frozenset
        if c=='K': return [F(('K','W1','W2')),F(('K','W1',('H',1,0))),F(('K',('H',1,0),(3,3))),F(('K',('H',2,0),(3,3))),F(('K','W2',('H',2,0)))]
        if c[0]=='H':
            if c[1]==2: return [F(mir(x) for x in t) for t in polyof(mir(c))][::-1]
            i=c[2]; prev='K' if i==0 else ('H',1,i-1); nx=('H',1,i+1); a=3+2*i
            return [F((prev,c,'W1')),F((c,nx,'W1')),F((c,nx,(a+2,3))),F((c,(a+1,3),(a+2,3))),F((c,(a,3),(a+1,3))),F((prev,c,(a,3)))]
        a,b=c
        nb=[(a+1,b),(a+1,b+1),(a,b+1),(a-1,b),(a-1,b-1),(a,b-1)]   # counterclockwise 0°,60°,...,300°
        # neighbours outside a>=3, b>=3 are replaced by houses or K
        ring=[]
        for (x,y) in nb:
            if x>=3 and y>=3: ring.append((x,y)); continue
            if c==(3,3):
                g={(2,3):('H',2,0),(2,2):'K',(3,2):('H',1,0)}[(x,y)]
            elif b==3:   # lower neighbours (a-1,2),(a,2)
                i=(a-3)//2
                if (a-3)%2==0: g=('H',1,i-1) if x==a-1 else ('H',1,i)
                else: g=('H',1,i)
            else:        # a==3: neighbours (2,b),(2,b-1)
                i=(b-3)//2
                if (b-3)%2==0: g=('H',2,i-1) if y==b-1 else ('H',2,i)
                else: g=('H',2,i)
            if not ring or ring[-1]!=g: ring.append(g)
        if len(ring)>1 and ring[0]==ring[-1]: ring.pop()
        return [F((c,ring[j-1],ring[j])) for j in range(len(ring))]
    N=24
    # The list contains all near cells. The centre of the smallest enclosing circle is a convex combination of the vertices. All
    # vertices of a cell (a,b) without a tabulated vertex are within 1.1 of a+b*omega (asserted below for the list; beyond it the
    # flat cells are translates along a wall of cells in the list, or regular cells). With M=max(a,b) and n=min(a,b),
    # |a+b*omega|^2 = M^2-Mn+n^2 = 3M^2/4+(n-M/2)^2 >= 3M^2/4. The house i lies at distance >= 3/2+2i from the origin.
    assert 3*(2*N)**2>4*Fr(131,10)**2 and Fr(3,2)+2*N>12
    assert all(c[2]<N if c[0]=='H' else max(c)<2*N for k in over for c in k if c not in('K','W1','W2'))
    def reach(c,fp):
        if c[0]=='H': return all((p[0] if c[1]==1 else (SQ3*p[1]-S*p[0])//(2*S))>=(3+4*c[2])*S//2-E for p in fp)     # component along the wall
        x=c[0]*S-c[1]*S//2; y=c[1]*SQ3//2; return all(100*((p[0]-x)**2+(p[1]-y)**2)<121*S*S for p in fp)
    allc=['K']+[('H',w,i) for w in(1,2) for i in range(N)]+[(a,b) for a in range(3,2*N) for b in range(3,2*N)]
    near=[];mxn=Fr(0);arg=None; nover=0; worst=[]
    RHO12=12*S; edge=[]
    for c in allc:
        ks=polyof(c)
        # distance of the centre of the flat enclosing circle from the origin
        touched=any(k in over for k in ks)
        if touched: nover+=1
        else:
            fp=[flatpt(k) for k in ks]; assert reach(c,fp),('far from its lattice point',c)
            lo,hi=mec_dist(fp); assert hi-lo<S//10**5
            if lo>RHO12: continue
            if hi>=RHO12:       # not decided by the bounds: only allowed for a regular cell, whose centre is a+b*omega
                assert c[0]!='H' and min(c)>=6; edge.append((c,c[0]**2-c[0]*c[1]+c[1]**2))
                if edge[-1][1]>144: continue
        poly=[pos(k) for k in ks]; near.append(c)
        q,R,r=ratio_ub(poly); worst.append((q,c,len(ks)))
        if q>mxn: mxn=q;arg=c
    print('cells not decided by the bounds for the distance of the centre, with |a+b*omega|^2:',edge); assert edge==[((12,12),144)]
    worst.sort(key=lambda t:-t[0])
    print('G2 near cells',len(near),'(with a tabulated vertex:',nover,') maximum ≤',up(mxn),arg)
    assert mxn<=Fr(127273,100000)
    print('tabulated vertices used',len(used),'/',len(over)); assert used==set(over)
    print('list of cells: a,b<',2*N,'and houses i<',N,'; near cells have a,b<=',max(a for c in near if c!='K' and c[0]!='H' for a in c),'and i<=',max(c[2] for c in near if c[0]=='H'))
    # incidences: count the cells at each vertex
    cnt={}
    for c in near:
        for k in polyof(c): assert c in k; cnt.setdefault(k,[]).append(c)
    nset=set(near); full=0
    for k,cs in cnt.items():
        need=[c for c in k if c not in('W1','W2')]; assert len(set(cs))==len(cs) and set(cs)<=set(need)
        if set(need)<=nset: assert set(cs)==set(need),(k,cs); full+=1
        assert len(need)==(1 if {'W1','W2'}<=k else 2 if ('W1' in k or 'W2' in k) else 3)
    ed={}
    for c in near:
        ks=polyof(c)
        for i in range(len(ks)): e=(ks[i],ks[(i+1)%len(ks)]); assert e not in ed; ed[e]=c
    open_=[e for e in ed if (e[1],e[0]) not in ed]
    wall=[e for e in open_ if ('W1' in e[0] and 'W1' in e[1]) or('W2' in e[0] and 'W2' in e[1])]
    print('vertices',len(cnt),'with all their cells',full,'edges',len(ed),'wall edges',len(wall),'outer edges',len(open_)-len(wall))
    # no overlap: the outer boundary is one simple closed curve, and the areas add up to the area inside it
    nxt={}
    for a,b in open_: assert a not in nxt; nxt[a]=b
    cyc=[open_[0][0]]
    while nxt[cyc[-1]]!=cyc[0]: cyc.append(nxt[cyc[-1]])
    assert len(cyc)==len(open_)
    Q=[pos(k) for k in cyc]; n=len(Q)
    def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    TOL=100*E*S*30
    bad=0;amb=0
    for i in range(n):
        for j in range(i+1,n):
            if j==i+1 or (i==0 and j==n-1): continue
            a,b,c,d=Q[i],Q[(i+1)%n],Q[j],Q[(j+1)%n]
            if max(a[0],b[0])+E<min(c[0],d[0]) or max(c[0],d[0])+E<min(a[0],b[0]) or max(a[1],b[1])+E<min(c[1],d[1]) or max(c[1],d[1])+E<min(a[1],b[1]): continue
            o=[orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)]
            sep=(min(o[0],o[1])>TOL or max(o[0],o[1])<-TOL or min(o[2],o[3])>TOL or max(o[2],o[3])<-TOL)
            if not sep: amb+=1
    ar=lambda p:sum(p[i][0]*p[(i+1)%len(p)][1]-p[i][1]*p[(i+1)%len(p)][0] for i in range(len(p)))
    print('outer boundary:',n,'points, possible crossings',amb,'difference of areas',(sum(ar([pos(k) for k in polyof(c)]) for c in near)-ar(Q))/(S*S)); assert amb==0
    assert abs(sum(ar([pos(k) for k in polyof(c)]) for c in near)-ar(Q))<S*S//10**20
    # boundary: the feet are on the wall and in order; the bend at the first foot has the right sign
    F=frozenset
    c0=pos(F(('K','W1','W2'))); feet=[pos(F(('W1','K',('H',1,0))))]+[pos(F(('W1',('H',1,i-1),('H',1,i)))) for i in range(1,6)]
    assert all(abs(p[1])<=E for p in feet) and all(feet[i+1][0]>feet[i][0]+S for i in range(5))
    # all tabulated feet, also those beyond the first six (over contains both mirror images, so this covers wall 2)
    assert all(abs(p[1])<=E for k,p in over.items() if 'W1' in k and 'W2' not in k), 'a tabulated foot off the wall'
    assert orient(c0,feet[0],feet[1])<-E*S*10
    print('corner vertex',c0[0]/S,c0[1]/S,'feet',[round(p[0]/S,6) for p in feet],'bend (degrees) %.4f'%math.degrees(math.atan2(-c0[1],feet[0][0]-c0[0])))
    m=max(mxn,far); print('G2 all cells ≤',up(m)); assert m<=Fr(128037,100000)<GAMMA_UB
    # the cells with ρ>=12 have only the shapes of G1 (up to motions): compare invariants; some ratios are also computed directly
    def sig(p):
        """for each vertex the cross product of its two edges and the squared lengths of the edges before and after it"""
        n=len(p); d=[(p[i][0]-p[i-1][0],p[i][1]-p[i-1][1]) for i in range(n)]; l=[x*x+y*y for x,y in d]
        return [(d[i-1][0]*d[i][1]-d[i-1][1]*d[i][0],l[i-1],l[i]) for i in range(n)]
    def congruent(u,v):
        n=len(u); v2=[(x,b,a) for x,a,b in v][::-1]
        return n==len(v) and any(all(abs(x-y)<S*S//10**25 for i in range(n) for x,y in zip(u[i],w[(i+j)%n])) for w in (v,v2) for j in range(n))
    sigs=[(sig(p),k) for k,p in cells.items()][::-1]; seen={}; mf=Fr(0)
    for c in allc:
        if c in nset: continue
        ks=polyof(c); fp=[flatpt(k) for k in ks]
        u=sig(fp); k=next((k for v,k in sigs if congruent(u,v)),None); assert k,('unknown shape',c); seen[k]=seen.get(k,0)+1
        if max(c[-2:] if c[0]!='H' else (c[2]*2+5,))<20: q,_,_=ratio_ub([pos(x) for x in ks]); mf=max(mf,q)
    print('far cells by type',seen,'largest ratio computed directly ≤',up(mf))
    print('ALL OK')
if __name__=='__main__': main()
