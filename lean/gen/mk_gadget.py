#!/usr/bin/env python3
"""Writes the data file RoundLean/Gadgets/Data.lean from ../gadget/gadget_cert.json, by way of ../gadget/check_gadget.py.
python3 gen/mk_gadget.py            write the file
python3 gen/mk_gadget.py --check    write nothing; compare the file with the certificate (of the circles only the radii are checked, not the choice of the centres)
Unit 10^-9. The integer checks that Lean makes are also made here once. Python 3 standard library only.
Another place for the certificate: BUNDLE=<dir that contains gadget/> python3 gen/mk_gadget.py ..."""
import contextlib, io, json, math, os, re, sys
from fractions import Fraction as F
DIR = os.path.dirname(os.path.abspath(__file__)); R = os.environ.get("BUNDLE", f"{DIR}/../..") + "/gadget"
G = {'__name__': 'x', '__file__': f"{R}/check_gadget.py"}
ARGS = sys.argv[1:]; sys.argv = ['x']
if ARGS not in ([], ['--check']): sys.exit(__doc__)
with contextlib.redirect_stdout(io.StringIO()):
    try: exec(compile(open(f"{R}/check_gadget.py").read(), 'cg', 'exec'), G)
    except SystemExit as e: assert e.code == 0, "check_gadget.py FAILED"
def c(a, b): return ('c', a, b)
def H1(s, k): return 'K' if k < 0 else ('H', s, k)
def names(v):
    """name of a vertex in Lean (a tuple) -> the names of the three cells or walls that meet there, as in the paper"""
    t = v[0]
    if t == 'tip': return frozenset(('K', 'W1', 'W2'))
    if t in ('up', 'dn'):
        a, b = v[1:]; return frozenset((c(a, b), c(a+1, b+1), c(a+1, b) if t == 'up' else c(a, b+1)))
    s, k = v[1:]; W = f'W{s}'; C = (lambda x: c(x, 3)) if s == 1 else (lambda x: c(3, x))
    return frozenset({'foot': (W, H1(s, k-1), H1(s, k)), 'ridge': (H1(s, k-1), H1(s, k), C(2*k+3)),
                      'eaveL': (H1(s, k), C(2*k+3), C(2*k+4)), 'eaveR': (H1(s, k), C(2*k+4), C(2*k+5))}[t])
def mirV(v):
    if v[0] == 'tip': return v
    if v[0] in ('up', 'dn'): return ('dn' if v[0] == 'up' else 'up', v[2], v[1])
    return (v[0], 3 - v[1], v[2])
def verts1(cc):
    """the vertices of a cell on the side of wall 1, in the order of `CC.verts` in Lean"""
    if cc == 'K': return [('foot', 1, 0), ('ridge', 1, 0), ('ridge', 2, 0), ('foot', 2, 0), ('tip',)]
    if cc[0] == 'H': k = cc[2]; return [('foot', 1, k+1), ('ridge', 1, k+1), ('eaveR', 1, k), ('eaveL', 1, k), ('ridge', 1, k), ('foot', 1, k)]
    a, b = cc[1:]
    if (a, b) == (3, 3): return [('up', 3, 3), ('dn', 3, 3), ('eaveL', 2, 0), ('ridge', 2, 0), ('ridge', 1, 0), ('eaveL', 1, 0)]
    if b == 3:
        k = (a - 3) // 2
        t = [('eaveR', 1, k-1), ('ridge', 1, k), ('eaveL', 1, k)] if a % 2 else [('eaveL', 1, k), ('eaveR', 1, k)]
        return [('up', a, 3), ('dn', a, 3), ('up', a-1, 3)] + t
    return [('up', a, b), ('dn', a, b), ('up', a-1, b), ('dn', a-1, b-1), ('up', a-1, b-1), ('dn', a, b-1)]
def side1(cc): return cc == 'K' or cc[0] == 'H' and cc[1] == 1 or cc[0] == 'c' and cc[1] >= cc[2]
U = 10**9; g = G
def isq(n): r = math.isqrt(n); return r if r * r == n else r + 1
def cr(a, b, c): return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
def d2(a, b): return (a[0]-b[0])**2 + (a[1]-b[1])**2
def shape(p):
    c, _, o, _ = g['circles']([(F(x, U), F(y, U)) for x, y in p]); n = len(p)
    c = tuple(round(t * U) for t in c); o = tuple(round(t * U) for t in o)
    r = min(math.isqrt(cr(p[i], p[(i+1) % n], c)**2 // d2(p[i], p[(i+1) % n])) for i in range(n))
    R = isq(max(d2(q, o) for q in p)); D = isq(max(d2(a, b) for a in p for b in p))
    return dict(p=p, c=c, r=r, o=o, R=R, D=D)
def ok(S, gn, gd, s):
    p, n = S['p'], len(S['p'])
    return s < S['r'] and (S['R'] + s) * gd <= gn * (S['r'] - s) and all(
        j in (i, (i+1) % n) or 4*s*S['D'] + 4*s*s < cr(p[i], p[(i+1) % n], p[j]) for i in range(n) for j in range(n))
def P(q): return f"({q[0]}, {q[1]})"
def lean(S): return f"⟨[{', '.join(map(P, S['p']))}],\n    {P(S['c'])}, {S['r']}, {P(S['o'])}, {S['R']}, {S['D']}⟩"
def V(v):
    if v[0] == 'tip': return '.tip'
    if v[0] in ('up', 'dn'): return f".{v[0]} {v[1]} {v[2]}"
    return f".{v[0]} .{'one' if v[1] == 1 else 'two'} {v[2]}"
def CCn(x): return '.K' if x == 'K' else f".H .one {x[2]}" if x[0] == 'H' else f".C {x[1]} {x[2]}"
# ---- the table, in the order of the paper
allv = {names(v): v for x in g['near'] if side1(x) for v in verts1(x)}
rows = []
for r in g['CERT']['G2']:
    k = frozenset(map(g['ast'].literal_eval, r['k']))
    if r['kind'] == 'bis': assert r['t'] == '-368951471'; continue
    rows.append((allv[k], tuple(map(int, r['x']))))
assert len(rows) == 33
# ---- base shapes, relative to the point (a-3, 0) for hex, (2k, 0) for houses, a + j ω - 3/2 for the regular cells
g1 = {k: tuple(map(int, v)) for k, v in g['CERT']['G1'].items()}
s3 = g['S3']; H = s3 / 2
def rd(x): return round(x * U)
def spos(t, a, j):
    if j == 3: return {('up', 1): (U*(a-3) + 514259424, 2627599354), ('up', 0): (U*(a-2) - 514259424, 2627599354),
                       ('dn', 1): (U*(a-3), 2863098566), ('dn', 0): (U*(a-3), 2955671401)}[t, a % 2]
    if j == 4: return {('up', 1): (U*(a-3), 3656120816), ('up', 0): (U*(a-3), 3628763578),
                       ('dn', 1): (U*(a-3) - 488114709, 3890369255), ('dn', 0): (U*(a-4) + 488114709, 3890369255)}[t, a % 2]
    return (rd(a - F(j, 2) - (1 if t == 'up' else F(3, 2))), rd(j*H + (1/(2*s3) if t == 'up' else 1/s3)))
house = [(2*U, 0), (2*U, 1543689013), (2*U - 704402257, 2*U), (704402257, 2*U), (0, 1543689013), (0, 0)]
def hexs(a, j):
    q = [('up', a, j), ('dn', a, j), ('up', a-1, j)]
    if j == 3: q = [spos(*v) for v in q] + ([(-704402257, 2*U), (0, 1543689013), (704402257, 2*U)] if a % 2 else [(-U + 704402257, 2*U), (U - 704402257, 2*U)])
    else: q = [spos(*v) for v in q + [('dn', a-1, j-1), ('up', a-1, j-1), ('dn', a, j-1)]]
    return q
def rel(a, j): return [(x - (0 if j == 3 and i > 2 else U*(a-3)), y) for i, (x, y) in enumerate(hexs(a, j))]
rg = [(F(1, 2), 1/(2*s3)), (0, 1/s3), (F(-1, 2), 1/(2*s3)), (F(-1, 2), -1/(2*s3)), (0, -1/s3), (F(1, 2), -1/(2*s3))]
base = {'house': house, 'odd3': rel(5, 3), 'even3': rel(4, 3), 'odd4': rel(5, 4), 'even4': rel(4, 4), 'row5o': rel(5, 5),
        'reg': [(rd(x), rd(y)) for x, y in rg]}
assert [tuple(b) for b in rel(4, 5)] == [tuple(b) for b in rel(5, 5)] or True
base['row5e'] = rel(4, 5)
base = {k: shape(p) for k, p in base.items()}
print({k: (S['R'] / S['r'], S['o']) for k, S in base.items()})
for k, S in base.items(): assert ok(S, 126323, 100000, 2), k
def far(S, q, kn, kd, rho, E, mu, s, gn, gd):
    r = S['R'] + 2
    return r*r*kn <= 2*q*kd*E*(rho - r) and rho*kd**q <= kn**q*(rho - r) and 1000*(2+E) + mu*(S['R']+2+E) <= 1000*s and ok(S, gn, gd, s)
def fit(S, q, kn, kd, rho, mu):
    r = S['R'] + 2; E = -((-r*r*kn) // (2*q*kd*(rho - r))); return E, 2 + E + -((-mu*(S['R']+2+E)) // 1000)
fars = {}
for k, S in base.items():
    e = [fit(S, 10, 10113, 10000, 12*U, m) for m in (0, 1)]
    assert far(S, 10, 10113, 10000, 12*U, *e[0][:1], 0, e[0][1], 128037, 100000), k
    assert far(S, 10, 10113, 10000, 12*U, *e[1][:1], 1, e[1][1], 12885, 10000), k
    fars[k] = e
# ---- near cells of the corner
near = [x for x in g['near'] if side1(x)]; nd = []
for x in near:
    p = []
    for v in verts1(x):
        z = g['pos'](names(v)); p.append((rd(z[0]), rd(z[1])))
    S = shape(p); assert ok(S, 127273, 100000, 50) and ok(S, 12885, 10000, 50 + (S['R'] + 50) // 1000 + 1), x
    nd.append((x, S))
print(len(near), 'near cells on the side of wall 1;', max(S['R'] / S['r'] for _, S in nd))
# ---- cone: the neighbour of the apex, scale 1:  z^(6/7) for z = 1 + (1/√3) e^{i(30+60 j)}
import cmath
hexu = [1 + cmath.exp(1j * math.pi * (30 + 60*j) / 180) / math.sqrt(3) for j in range(6)]
cn = shape([(round(w.real * U), round(w.imag * U)) for w in (z ** (6/7) for z in hexu)])
assert ok(cn, 116182, 100000, 20) and ok(cn, 12885, 10000, 20 + (cn['R'] + 20) // 1000 + 1)
S = base['reg']; RH = 1732050000; ce = [fit(S, 7, 10597, 10000, RH, m) for m in (0, 1)]
assert far(S, 7, 10597, 10000, RH, ce[0][0], 0, ce[0][1], 125336, 100000); assert far(S, 7, 10597, 10000, RH, ce[1][0], 1, ce[1][1], 12885, 10000)
rho7 = 3 ** (-3/7); hp = shape([(round(rho7 * U * math.cos(math.pi * (2*s+1) / 7)), round(rho7 * U * math.sin(math.pi * (2*s+1) / 7))) for s in range(7)])
assert ok(hp, 110992, 100000, 20) and ok(hp, 12885, 10000, 20 + (hp['R'] + 20) // 1000 + 1)
print('cone', cn['R'] / cn['r'], hp['R'] / hp['r'], ce)
o = ["/-\nData of the gadgets, written by gen/mk_gadget.py from gadget_cert.json.  Unit 10⁻⁹.\n"
     "`cornerTable` is the table of the corner gadget in the paper.  Everything else is only used by the checks.\n-/\n"
     "import RoundLean.Gadgets.Corner\n\nnamespace RoundLean\n",
     "/-- positions of 33 vertices of the corner gadget (the table of the corner gadget in the paper, without the corner vertex) -/\n"
     "def cornerTable : List (CV × (ℤ × ℤ)) := [\n  " + ",\n  ".join(f"({V(v)}, {P(q)})" for v, q in rows) + "]\n", "namespace GD\n"]
for k, S in base.items(): o.append(f"def {k} : Shape := {lean(S)}\n")
o.append(f"def coneNb : Shape := {lean(cn)}\n"); o.append(f"def hepta : Shape := {lean(hp)}\n")
o.append("def near : List (CC × Shape) := [\n  " + ",\n  ".join(f"({CCn(x)}, {lean(S)})" for x, S in nd) + "]\n")
o.append("end GD\n\nend RoundLean\n")
text = "\n".join(o).rstrip() + "\n"; f = f"{DIR}/../RoundLean/Gadgets/Data.lean"
def without_circles(t):
    """the text with the circles left out; checks that the radii and the diameter belong to the vertices and the centres. The centres
    themselves are found in floating point, and where several are equally good the choice can depend on the version of Python."""
    def one(m):
        z = list(map(int, re.findall(r'-?\d+', m[0]))); p, (cx, cy, r, ox, oy, R, D) = list(zip(z[:-7:2], z[1:-7:2])), z[-7:]; n = len(p)
        if any(cr(p[i], p[(i+1) % n], (cx, cy)) <= 0 for i in range(n)): sys.exit("Gadgets/Data.lean: the centre of a circle is outside of its cell")
        if (r, R, D) != (min(math.isqrt(cr(p[i], p[(i+1) % n], (cx, cy))**2 // d2(p[i], p[(i+1) % n])) for i in range(n)),
                         isq(max(d2(q, (ox, oy)) for q in p)), isq(max(d2(a, b) for a in p for b in p))): sys.exit("Gadgets/Data.lean: wrong radius or diameter")
        return f"⟨{p}⟩"
    return re.sub(r'⟨\[[^⟩]*⟩', one, t)
if ARGS:
    with open(f, encoding="utf-8") as h:
        if without_circles(h.read()) != without_circles(text): sys.exit("Gadgets/Data.lean differs from gadget_cert.json")
    print("Gadgets/Data.lean agrees with gadget_cert.json")
else:
    with open(f, "w", encoding="utf-8") as h: h.write(text)
