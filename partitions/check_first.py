#!/usr/bin/env python3
"""First checker of the partitions (Python 3 standard library, exact fractions only).  usage: check_first.py cert.json
Input: {"gamma":"p/q", "vertices":[["p/q","p/q"],...],
        "pieces":[{"v":[indices, counterclockwise],"in":[cx,cy,r],"out":[ox,oy,R]},...]}; the square is [0,1]x[0,1].
A certificate is accepted if
 A  the vertices of each piece are distinct, and all other vertices are strictly to the left of each edge
    (so the piece is strictly convex and counterclockwise);
 B  all vertices are in the square; each oriented edge occurs once, and either its reverse occurs too or it lies on the
    boundary of the square, and these boundary edges cover the boundary exactly once (then the boundaries of the pieces
    add up to the boundary of the square, so the pieces tile it); the areas are also required to add up to 1;
 C  the inner circle is at distance at least r from every edge, the outer circle contains all vertices, R^2 <= gamma^2 r^2.
"""
import json,sys
from fractions import Fraction as F
class Bad(Exception): pass
def need(c,m):
    if not c: raise Bad(m)
def check(d):
    g=F(d["gamma"]); need(g>0,"gamma")
    V=[(F(a),F(b)) for a,b in d["vertices"]]
    need(len(set(V))==len(V),"two vertices with the same coordinates")
    for x,y in V: need(0<=x<=1 and 0<=y<=1,"vertex outside the square")
    P=d["pieces"]; need(len(P)>0,"no pieces")
    edges={}; area=F(0); worst=F(0)
    def cr(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    for k,p in enumerate(P):
        ids=p["v"]; n=len(ids)
        need(n>=3 and len(set(ids))==n and all(isinstance(i,int) and 0<=i<len(V) for i in ids),f"piece {k}: indices")
        q=[V[i] for i in ids]
        for i in range(n):
            a,b=q[i],q[(i+1)%n]
            for j in range(n):
                if j!=i and j!=(i+1)%n: need(cr(a,b,q[j])>0,f"piece {k}: not convex")
            e=(ids[i],ids[(i+1)%n]); need(e not in edges,f"piece {k}: edge {e} occurs twice"); edges[e]=k
            area+=(a[0]*b[1]-a[1]*b[0])/2
        cx,cy,r=map(F,p["in"]); ox,oy,R=map(F,p["out"])
        need(r>0 and R>0,f"piece {k}: radius")
        for i in range(n):
            a,b=q[i],q[(i+1)%n]; c=cr(a,b,(cx,cy))
            need(c>0 and c*c>=r*r*((b[0]-a[0])**2+(b[1]-a[1])**2),f"piece {k}: inner circle crosses an edge")
            need((a[0]-ox)**2+(a[1]-oy)**2<=R*R,f"piece {k}: outer circle misses a vertex")
        need(R*R<=g*g*r*r,f"piece {k}: ratio exceeds gamma")
        worst=max(worst,R/r)
    side=[[],[],[],[]]
    for (i,j) in edges:
        if (j,i) in edges: continue
        a,b=V[i],V[j]
        if a[1]==b[1]==0 and a[0]<b[0]: side[0].append((a[0],b[0]))
        elif a[0]==b[0]==1 and a[1]<b[1]: side[1].append((a[1],b[1]))
        elif a[1]==b[1]==1 and a[0]>b[0]: side[2].append((1-a[0],1-b[0]))
        elif a[0]==b[0]==0 and a[1]>b[1]: side[3].append((1-a[1],1-b[1]))
        else: raise Bad(f"edge {(i,j)} is not matched")
    for s in side:
        s.sort(); need(s and s[0][0]==0 and s[-1][1]==1 and all(s[i][1]==s[i+1][0] for i in range(len(s)-1)),"the boundary is not covered exactly once")
    need(area==1,"the areas do not add up to 1")
    return dict(pieces=len(P),vertices=len(V),worst=worst,gamma=g,bits=max(x.denominator.bit_length() for v in V for x in v))
if __name__=="__main__":
    try:
        r=check(json.load(open(sys.argv[1])))
    except Bad as e: print("NG",e); sys.exit(1)
    print(f"OK pieces={r['pieces']} vertices={r['vertices']} gamma={r['gamma']}={float(r['gamma']):.12f} largest R/r={float(r['worst']):.12f} denominator bits<={r['bits']}")

