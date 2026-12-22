"""Reads a file rational_partition_certificate.json of https://github.com/AlecKriebel/Math/pull/1325 (commit b7e471a5) and
writes it in the format of partitions/. Only the vertices, the pieces and the centres of the circles are used; the radii
are computed here.   usage: python3 convert.py in.json out.json"""
import json,sys
from fractions import Fraction as F
from math import isqrt
d=json.load(open(sys.argv[1]));D=d['coordinate_denominator'];M=10**15
assert [int(x) for x in d['square']]==[-1,1,-1,1]
f=lambda n:(F(n,D)+1)/2
def dn(q):return F(isqrt(q.numerator*M*M//q.denominator),M)
V=[[f(a) for a in v] for v in d['vertices_numerator']];P=[]
for ids,w in zip(d['faces_counterclockwise'],d['disk_witnesses']):
    c=[f(a) for a in w['incenter_numerator']];o=[f(a) for a in w['enclosing_center_numerator']];q=[V[i] for i in ids];r2=[]
    for i in range(len(q)):
        a,b=q[i-1],q[i];s=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);assert s>0
        r2.append(s*s/((b[0]-a[0])**2+(b[1]-a[1])**2))
    P.append({'v':ids,'in':[str(c[0]),str(c[1]),str(dn(min(r2)))],'out':[str(o[0]),str(o[1]),str(dn(max((a[0]-o[0])**2+(a[1]-o[1])**2 for a in q))+F(1,M))]})
json.dump({'gamma':str(F(d['gamma_numerator'],d['gamma_denominator'])),'vertices':[[str(a) for a in v] for v in V],'pieces':P},open(sys.argv[2],'w'))
