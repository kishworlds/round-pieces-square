"""Exact check of the gadgets of Section 4 (strip G1, corner G2, cone point G3 and the distortion lemma).

    python3 check_gadget.py [certificate.json] [--dump cells.json]

Python 3 standard library only. Every accept/reject decision is made with exact fractions. Floating point is used to
propose the centres of circles, their points of contact and approximate roots, which are then verified, and to print. The
combinatorics (which cell has which vertices) is rebuilt here from the neighbour table of the paper; the certificate only
holds vertex coordinates, in units of 10^-9.
"""
import ast, cmath, itertools, json, math, os, sys
from fractions import Fraction as Q

BAD = []
def need(cond, msg):
    if not cond:
        BAD.append(msg)
        print('FAIL', msg)
def up(x, d):
    """x rounded up to d decimals, as a string"""
    n = -((-x.numerator * 10**d) // x.denominator)
    return f'{n // 10**d}.{n % 10**d:0{d}d}'

# ---- numbers and points (pairs of fractions, read as complex numbers)
def sqrt_down(x, dig=40):
    """sqrt(x) from below, error < 10^-dig"""
    return Q(math.isqrt(x.numerator * 10**(2 * dig) // x.denominator), 10**dig)
S3 = sqrt_down(Q(3)); S5 = sqrt_down(Q(5)); H = S3 / 2
E108 = ((1 - S5) / 4, sqrt_down(Q(5, 8) + S5 / 8))      # e^{i 108 deg}
E54 = (sqrt_down(Q(5, 8) - S5 / 8), (1 + S5) / 4)       # e^{i 54 deg}
OMEGA = (Q(-1, 2), H)                                   # e^{i 120 deg}
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def conj(a): return (a[0], -a[1])
def scale(a, k): return (a[0] * k, a[1] * k)
def norm2(a): return a[0] * a[0] + a[1] * a[1]
def cross(a, b): return a[0] * b[1] - a[1] * b[0]
def rnd(p, d=10**12): return (Q(round(p[0] * d), d), Q(round(p[1] * d), d))

# All vertices below are known up to an error < 1.2e-9 (10/9 times 1e-9 for the roots, rounding to 1e-12, square roots 1e-39).
# EPS is added to R, subtracted from r, and used in the convexity test, so the results hold for the exact vertices.
EPS = Q(2, 10**9)

def circles(P):
    """floating-point proposal: (centre, radius) of a large inscribed and of a small enclosing circle, slightly relaxed"""
    p = [(float(a), float(b)) for a, b in P]; n = len(p); N = []; b = []
    for i in range(n):
        d = (p[(i + 1) % n][0] - p[i][0], p[(i + 1) % n][1] - p[i][1]); L = math.hypot(*d); m = (-d[1] / L, d[0] / L)
        N.append(m); b.append(m[0] * p[i][0] + m[1] * p[i][1])
    best = (-1, None); out = (1e9, None)
    for i, j, k in itertools.combinations(range(n), 3):
        u = (N[j][0] - N[i][0], N[j][1] - N[i][1]); v = (N[k][0] - N[i][0], N[k][1] - N[i][1])
        e = b[j] - b[i]; g = b[k] - b[i]; D = u[0] * v[1] - u[1] * v[0]
        if abs(D) > 1e-12:
            x = ((e * v[1] - g * u[1]) / D, (u[0] * g - v[0] * e) / D)
            r = min(N[t][0] * x[0] + N[t][1] * x[1] - b[t] for t in range(n))
            if r > best[0]: best = (r, x)
    cand = [((p[i][0] + p[j][0]) / 2, (p[i][1] + p[j][1]) / 2) for i, j in itertools.combinations(range(n), 2)]
    for i, j, k in itertools.combinations(range(n), 3):
        B = (p[j][0] - p[i][0], p[j][1] - p[i][1]); C = (p[k][0] - p[i][0], p[k][1] - p[i][1])
        w = 2 * (B[0] * C[1] - B[1] * C[0])
        if abs(w) > 1e-12:
            b2 = B[0]**2 + B[1]**2; c2 = C[0]**2 + C[1]**2
            cand.append((p[i][0] + (C[1] * b2 - B[1] * c2) / w, p[i][1] + (B[0] * c2 - C[0] * b2) / w))
    for c in cand:
        R = max(math.hypot(q[0] - c[0], q[1] - c[1]) for q in p)
        if R < out[0]: out = (R, c)
    f = lambda x: Q(round(x * 10**12), 10**12)
    return (f(best[1][0]), f(best[1][1])), f(best[0]) - Q(1, 10**10), (f(out[1][0]), f(out[1][1])), f(out[0]) + Q(1, 10**10)

def poly(P, name):
    """Verifies that P (counterclockwise) is strictly convex, that the inscribed circle fits and the enclosing circle
    encloses, all with room for vertex errors EPS. Returns r, R, centre of the enclosing circle, smallest cross product
    of consecutive edges, longest edge (rounded up). All turns are to the left and less than 180 deg, so the number of
    full turns is the number of times the edge direction passes from the lower half plane [180, 360) to the upper one."""
    P = [rnd(p) for p in P]; n = len(P); c, r, o, R = circles(P)
    L = sqrt_down(max(norm2(sub(P[i - 1], P[i])) for i in range(n))) + Q(1, 10**9); smallest = None; turns = 0
    low = lambda v: v[1] < 0 or v[1] == 0 and v[0] < 0
    for i in range(n):
        a, b, d = P[i], P[(i + 1) % n], P[(i + 2) % n]; e = sub(b, a); k = cross(e, sub(d, b))
        need(k > 4 * EPS * L + 4 * EPS * EPS, f'strict convexity: {name}')
        smallest = k if smallest is None else min(smallest, k)
        h = cross(e, sub(c, a)); need(h > 0 and h * h >= r * r * norm2(e), f'inscribed circle: {name}')
        need(norm2(sub(a, o)) <= R * R, f'enclosing circle: {name}')
        turns += low(e) and not low(sub(d, b))
    need(turns == 1, f'one turn: {name}')
    return r - EPS, R + EPS, o, smallest, L
def ratio(info): return info[1] / info[0]

ROOT = Q(1, 10**9)
def power(z, p, q):
    """w with |w - z^(p/q)| < ROOT = 10^-9 (principal branch).
    Error. For |x - w| = e the binomial formula gives |x^q - w^q| >= m(e) = q e |w|^(q-1) - sum_{k>=2} C(q,k) e^k |w|^(q-k).
    m is concave with m(0) = 0, so if m(ROOT) > 0, then m > 0 on (0, ROOT], and w is the only zero of x^q - w^q in the disk
    |x - w| <= ROOT, and a simple one. If moreover |w^q - z^p| < m(ROOT), then by Rouche's theorem x^q - z^p also has exactly
    one zero in the open disk. The residual w^q - z^p is computed exactly.
    Branch. With a = arg z in (-180, 180) deg and p = q - 1, z / x has the argument a/q for the principal value x and
    a/q - 360k/q, 0 < k < q, for the other zeros x; modulo 360 deg the absolute value of the former is less than 180/q and that
    of the latter greater than 180/q >= 18 deg. Here |arg(z / w)| < arctan 0.3 < 17 deg, and since |w| >= 1/2 the zero in the
    disk has an argument that differs from that of w by less than 10^-6 deg."""
    zz = complex(float(z[0]), float(z[1])); w = cmath.exp(p / q * cmath.log(zz))
    u = (Q(round(w.real * 10**14), 10**14), Q(round(w.imag * 10**14), 10**14))
    A = (Q(1), Q(0)); B = (Q(1), Q(0))
    for _ in range(q): A = mul(A, u)
    for _ in range(p): B = mul(B, z)
    lo = sqrt_down(norm2(u)); hi = lo + Q(1, 10**40)                          # lo <= |w| <= hi
    m = q * ROOT * lo**(q - 1) - sum(math.comb(q, k) * ROOT**k * hi**(q - k) for k in range(2, q + 1))
    need(lo >= Q(1, 2) and m > 0 and norm2(sub(A, B)) < m * m, f'power {p}/{q}: error of the root')
    v = mul(z, conj(u)); need(p == q - 1 and q <= 10 and abs(v[1]) < Q(3, 10) * v[0], f'branch of the power {p}/{q}')
    return u

args = [a for a in sys.argv[1:] if a != '--dump']; dump = None
if '--dump' in sys.argv: dump = sys.argv[sys.argv.index('--dump') + 1]; args.remove(dump)
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = json.load(open(args[0] if args else os.path.join(HERE, 'gadget_cert.json')))
def nano(v): return tuple(Q(int(a), 10**9) for a in v)

# ======================================================================================================= G1, the strip
# Feet at x = 0, 2, 4, ... ; houses between them; then rows j = 3, 4, 5, ... of cells. Between row j and row j+1 there is
# a zigzag of vertices s (below: two cells of row j, above: one cell of row j+1) and t (below: one, above: two).
g1 = {k: nano(v) for k, v in CERT['G1'].items()}; p, a = g1['p'], g1['a']; a2 = (2 - a[0], a[1])
def strip(kind, j, x2):
    """the vertex s or t above row j at (nominal) abscissa x2/2"""
    if j >= 5: return (Q(x2, 2), j * H + (1 / S3 if kind == 't' else 1 / (2 * S3)))     # vertex of a regular hexagon
    base = Q(2 * (x2 // 4)); m = x2 % 4
    if j == 3 and kind == 't': return {0: (base, g1['t_3_0'][1]), 2: (base + 1, g1['t_3_1'][1])}[m]
    if j == 3: q = g1['s_3_0']; return {1: (base + q[0], q[1]), 3: (base + 2 - q[0], q[1])}[m]
    if kind == 't': q = g1['t_4_0']; return {1: (base + q[0], q[1]), 3: (base + 2 - q[0], q[1])}[m]
    return {2: (base + 1, g1['s_4_0'][1]), 0: (base, g1['s_4_1'][1])}[m]
def hexagon(j, x2):
    return [strip('s', j - 1, x2), strip('t', j - 1, x2 + 1), strip('s', j, x2 + 1), strip('t', j, x2),
            strip('s', j, x2 - 1), strip('t', j - 1, x2 - 1)]
G1 = {'house': [(Q(0), Q(0)), (Q(2), Q(0)), (Q(2), p[1]), a2, a, (Q(0), p[1])],
      'row 3, x=0': [(Q(0), p[1]), a, strip('s', 3, 1), strip('t', 3, 0), strip('s', 3, -1), (-a[0], a[1])],
      'row 3, x=1': [a, a2, strip('s', 3, 3), strip('t', 3, 2), strip('s', 3, 1)]}
for j in (4, 5, 6):
    for x2 in range(4):
        if (x2 - (j - 3)) % 2 == 0: G1[f'row {j}, x={Q(x2, 2)}'] = hexagon(j, x2)
print('G1, the strip'); info = {}
for k, P in G1.items():
    info[k] = poly(P, k); print(f'  {k}: {len(P)} sides, ratio <= {up(ratio(info[k]), 6)}')
CG1 = max(map(ratio, info.values())); print('G1: every ratio <=', up(CG1, 5))
# Edges match in the periodic arrangement. An edge is recorded as (starting point modulo the period, full displacement), which
# determines it up to translations by multiples of (2, 0). Its reverse starts where it ends and has the opposite displacement.
def modx(q): return (q[0] % 2, q[1])
def unmatched(cells):
    """the edges of the periodic arrangement whose reverse is not an edge of a cell; no edge may occur twice"""
    E = {}
    for name, P in cells.items():
        for i in range(len(P)):
            u, v = P[i], P[(i + 1) % len(P)]; e = (modx(u), sub(v, u)); need(e not in E, f'G1: edge of {name} used twice'); E[e] = name
    return {(u, d) for u, d in E if (modx(add(u, d)), scale(d, -1)) not in E}
FLOOR = ((Q(0), Q(0)), (Q(2), Q(0)))        # the only boundary edge, from (0, 0) to (2, 0)
top5, top6 = (unmatched({k: P for k, P in G1.items() if not k.startswith(skip)}) for skip in ('row 6', '-'))
need(FLOOR in top5 and FLOOR in top6, 'G1: the boundary edge'); top5 -= {FLOOR}; top6 -= {FLOOR}
need(len(top5) == 4 and all(min(u[1], u[1] + d[1]) == 5 * H + 1 / (2 * S3) for u, d in top5), 'G1: unmatched edges below the top of row 5')
# rows 5 and 6 match; the rows from 6 on are translates of row 6 by multiples of (1/2, H), and so are the zigzags between them
need({(modx(add(u, (Q(1, 2), H))), d) for u, d in top5} == top6, 'G1: the regular rows from row 6 on')
for k, v in (('p', 0), ('t_3_0', 0), ('t_3_1', 1), ('s_4_0', 1), ('s_4_1', 2)): need(g1[k][0] == v, f'G1: abscissa of {k}')
# mirror symmetry in x = 0 and in x = 1: a cell is recorded as the set of its vertices, translated so that 0 <= min x < 2
def cellset(f):
    out = set()
    for P in G1.values(): S = [f(q) for q in P]; s = 2 * (min(q[0] for q in S) // 2); out.add(frozenset((q[0] - s, q[1]) for q in S))
    return out
need(cellset(lambda q: q) == cellset(lambda q: (-q[0], q[1])), 'G1: mirror symmetry')
# the cell of the lattice point (x, j H) lies within REACH of it; the house lies above its base
REACH = Q(11, 10); CENTRE = {k: (Q(k.split('=')[1]), int(k[4]) * H) for k in G1 if k != 'house'}
for k, o in CENTRE.items(): need(all(norm2(sub(q, o)) < REACH**2 for q in G1[k]), f'G1: {k} is too far from its lattice point')
need(all(0 <= q[0] <= 2 for q in G1['house']), 'G1: the house lies above its base')
print('G1: edges match; symmetric under x -> -x and x -> 2-x')
print('G1: compared as (start modulo 2, displacement); boundary edge (0,0)-(2,0); the regular rows continue from row 6 on')

# ================================================================================= the distortion lemma, for z^e with e<1
def powbound(x, p, q, upper):
    v = Q(round((float(x)**(p / q)) * 10**15), 10**15) + (Q(1, 10**13) if upper else -Q(1, 10**13))
    need(v**q >= x**p if upper else v**q <= x**p, 'power bound'); return v
def far(inf, num, den, rho):
    """bound for the ratio of the image of a cell whose enclosing circle has centre at distance >= rho, e = num/den"""
    r, R, o, m, L = inf; k = den - num
    eta = Q(k, 2 * den) * R * R * powbound(Q(rho), k, den, True) / powbound(Q(rho) - R, den + k, den, False) + EPS
    need(m - 4 * EPS * L - 4 * EPS * EPS > 4 * eta * L + 4 * eta * eta, 'distortion lemma: convexity')
    return (R + eta) / (r - eta), eta
RHO = 12; CF = Q(0); print(f'distortion lemma, e = 9/10, rho >= {RHO}')
for k, v in info.items():
    q, eta = far(v, 9, 10, RHO); CF = max(CF, q); print(f'  {k}: eta <= {up(eta, 5)}, ratio <= {up(q, 5)}')
print('G2, far cells: every ratio <=', up(CF, 5))

# ====================================================================================================== G2, the corner
# Cells: 'K'; ('H',s,k), the k-th house on wall s = 1, 2; ('c',a,b), a,b >= 3, the cell of the lattice point a + b omega.
def mirror(c):
    if c == 'K': return c
    if c[0] == 'W': return {'W1': 'W2', 'W2': 'W1'}[c]
    return ('H', 3 - c[1], c[2]) if c[0] == 'H' else ('c', c[2], c[1])
def neighbours(c):
    """neighbours in counterclockwise order; W1, W2 are the two walls"""
    if c == 'K': return ['W1', ('H', 1, 0), ('c', 3, 3), ('H', 2, 0), 'W2']
    if c[0] == 'H':
        s, k = c[1], c[2]
        if s == 2: return [mirror(x) for x in neighbours(('H', 1, k))][::-1]
        return ['W1', ('H', 1, k + 1), ('c', 5 + 2 * k, 3), ('c', 4 + 2 * k, 3), ('c', 3 + 2 * k, 3), ('H', 1, k - 1) if k else 'K']
    _, i, j = c
    if (i, j) == (3, 3): return [('c', 4, 3), ('c', 4, 4), ('c', 3, 4), ('H', 2, 0), 'K', ('H', 1, 0)]
    if j == 3:
        return [('c', i + 1, 3), ('c', i + 1, 4), ('c', i, 4), ('c', i - 1, 3)] + \
               ([('H', 1, (i - 5) // 2), ('H', 1, (i - 3) // 2)] if i % 2 else [('H', 1, (i - 4) // 2)])
    if i == 3: return [mirror(x) for x in neighbours(('c', j, 3))][::-1]
    return [('c', i + 1, j), ('c', i + 1, j + 1), ('c', i, j + 1), ('c', i - 1, j), ('c', i - 1, j - 1), ('c', i, j - 1)]
def labels(c):
    """the vertices of c in counterclockwise order; a vertex is the set of the three cells (or walls) that meet there"""
    N = neighbours(c); return [frozenset((c, N[i], N[(i + 1) % len(N)])) for i in range(len(N))]
def touches(k, s): return any(x == f'W{s}' or x[0] == 'H' and x[1] == s for x in k)
def flat(k):
    """position of a vertex in the flat wedge of angle 120 deg (strip coordinates of wall 1 shifted by 3/2)"""
    cs = [x for x in k if x[0] == 'c']
    if touches(k, 2) or len(cs) == 3 and min(x[1] for x in cs) < min(x[2] for x in cs):
        need(not touches(k, 1), 'flat position of a vertex on both walls'); return mul(conj(flat(frozenset(map(mirror, k)))), OMEGA)
    houses = sorted(x[2] for x in k if x[0] == 'H'); sh = lambda q, u: (q[0] + u, q[1])
    if 'W1' in k: return (Q(3, 2) + 2 * houses[-1], Q(0))
    if len(houses) == 2: return (Q(3, 2) + 2 * houses[1], p[1])
    if len(houses) == 1:
        odd = [x[1] for x in cs if x[1] % 2][0]; return sh(a if odd == 3 + 2 * houses[0] else a2, Q(3, 2) + 2 * houses[0])
    j = min(x[2] for x in cs); low = [x for x in cs if x[2] == j]
    if len(low) == 1: return sh(strip('t', j, 2 * low[0][1] - j - 3), Q(3, 2))
    return sh(strip('s', j, sum(2 * x[1] - j for x in low) // 2 - 3), Q(3, 2))
key = lambda k: tuple(sorted(map(repr, k)))
free = {tuple(v['k']): (scale(E54, Q(int(v['t']), 10**9)) if v['kind'] == 'bis' else nano(v['x'])) for v in CERT['G2']}
# The certificate gives one vertex of each pair of mirror images, the one on the side of wall 1, and gives it once. So the positions on
# the side of wall 2 are mirror images, and what is checked below for wall 1 holds for wall 2. Only the corner is its own mirror image.
def side1(c): return c in ('K', 'W1') or c[0] == 'H' and c[1] == 1 or c[0] == 'c' and c[1] >= c[2]
need(len({frozenset(v['k']) for v in CERT['G2']}) == len(CERT['G2']), 'a vertex is given twice')
for v in CERT['G2']:
    k = set(map(ast.literal_eval, v['k'])); is_corner = k == {'K', 'W1', 'W2'}
    need((v['kind'] == 'bis') == is_corner and (is_corner or all(map(side1, k))), f'a vertex not on the side of wall 1: {v["k"]}')
def isfree(k): return key(k) in free or key(map(mirror, k)) in free
used = set(); memo = {}
def pos(k):
    """position of a vertex in the wedge of angle 108 deg"""
    if k not in memo:
        if key(k) in free: used.add(key(k)); memo[k] = free[key(k)]
        elif isfree(k): memo[k] = mul(conj(free[key(map(mirror, k))]), E108)
        else:
            q = flat(k); need(norm2(q) >= 48, 'a vertex near the corner has no position'); memo[k] = scale(power(q, 9, 10), Q(10, 9))
    return memo[k]
# The list of cells below contains all near cells. The centre of the smallest enclosing circle of a polygon lies in the polygon.
# The house k on wall 1 lies in the half plane x >= 3/2 + 2k. The cell (a, b) lies within REACH of a + b omega (checked for the
# strip above and for each cell of the list below; regular cells have circumradius 1/sqrt(3)), and
# |a + b omega|^2 = a^2 - ab + b^2 = (3/4) max^2 + (min - max/2)^2 >= (3/4) max(a, b)^2. So beyond the list all centres are at
# distance greater than RHO. The cells with a tabulated vertex are among those that name it.
M, HOUSES = 22, 12
need(Q(3, 4) * M * M > (RHO + REACH)**2 and Q(3, 2) + 2 * HOUSES > RHO, 'the list of cells is too short')
need(all(c == 'K' or c[0] == 'W' or (c[2] < HOUSES if c[0] == 'H' else max(c[1:]) < M) for k in free for c in map(ast.literal_eval, k)), 'a tabulated vertex outside the list')
cells = ['K'] + [('H', s, k) for s in (1, 2) for k in range(HOUSES)] + [('c', i, j) for i in range(3, M) for j in range(3, M)]
def centred(P):
    n = len(P); m = (sum(q[0] for q in P) / n, sum(q[1] for q in P) / n); return [sub(q, m) for q in P]
def same_shape(P, S):
    """P is a translate of S, up to 10^-30 (the square roots carry errors below 10^-38)"""
    return len(P) == len(S) and all(sum(norm2(sub(q, s)) < Q(1, 10**60) for s in S) == 1 for q in P)
def cyclic(A, B): return any(A[i:] + A[:i] == B for i in range(len(A)))
def centre(P):
    """centre o of the smallest enclosing circle of P, with an error below 10^-14: o is the midpoint of two vertices or the
    circumcentre of a triangle of vertices without obtuse angle, and the circle through them contains P up to 10^-30.
    (The smallest circle has a radius r0 between that of this circle, rho, and sqrt(rho^2 + 10^-30), and some vertex has
    distance^2 at least r0^2 + |o - o0|^2 from o.) The points of contact are proposed in floating point."""
    c = circles(P)[2]; D = [norm2(sub(v, c)) for v in P]; T = [v for v, d in zip(P, D) if d > max(D) - Q(1, 10**6)]
    for k in (2, 3):
        for t in itertools.combinations(T, k):
            if k == 2: o = scale(add(*t), Q(1, 2))
            else:
                B, C = sub(t[1], t[0]), sub(t[2], t[0]); w = 2 * cross(B, C); b2, c2 = norm2(B), norm2(C)
                if w == 0 or min(B[0] * C[0] + B[1] * C[1], b2 - B[0] * C[0] - B[1] * C[1], c2 - B[0] * C[0] - B[1] * C[1]) < 0: continue
                o = add(t[0], ((C[1] * b2 - B[1] * c2) / w, (B[0] * c2 - C[0] * b2) / w))
            if all(norm2(sub(v, o)) <= norm2(sub(t[0], o)) + Q(1, 10**30) for v in P): return o
    need(False, 'smallest enclosing circle not found'); return c
near = []; CN = Q(0); nfree = 0; nflat = 0; gap = Q(10**9); on = []
shapes = [centred([f(q) for q in P]) for P in G1.values() for f in (lambda q: q, lambda q: (-q[0], q[1]))]
for c in cells:
    ks = labels(c); N = neighbours(c)
    need(cyclic([mirror(x) for x in N][::-1], neighbours(mirror(c))), f'neighbour table symmetric at {c}')
    if any(map(isfree, ks)): nfree += 1
    else:
        P0 = [flat(k) for k in ks]
        if c[0] == 'c': o = add((Q(c[1]), Q(0)), scale(OMEGA, c[2])); need(all(norm2(sub(q, o)) < REACH**2 for q in P0), f'{c} is too far from its lattice point')
        else: need(all((q if c[1] == 1 else mul(conj(q), OMEGA))[0] >= Q(3, 2) + 2 * c[2] - Q(1, 10**30) for q in P0), f'{c} is not above its base')
        if c[0] == 'c' and c[1] >= c[2] or c[0] == 'H' and c[1] == 1:       # the other cells are mirror images
            nflat += 1; S = centred(P0); need(any(same_shape(S, T) for T in shapes), f'flat shape of {c}')
        d = norm2(centre(P0)) - RHO * RHO                                   # centre at distance > 12: distortion lemma
        n = None
        if c[0] == 'c' and min(c[1:]) >= 6:                                 # a regular cell, the centre is a + b omega
            i, j = c[1:]; n = i * i - i * j + j * j - RHO * RHO; need(abs(d - n) < Q(1, 10**9), f'centre of {c}'); d = n
        if d == 0: on.append(c)
        else: need(abs(d) > Q(1, 10**8), f'{c} is too close to the threshold'); gap = min(gap, abs(d) if d == n else abs(d) - Q(1, 10**9))
        if d > 0: continue
    near.append(c); CN = max(CN, ratio(poly([pos(k) for k in ks], str(c))))
print(f'G2, near cells: {len(near)} cells ({nfree} with a tabulated vertex), {len(CERT["G2"])} table rows, '
      f'{2 * len(free) - 1} tabulated vertices, every ratio <= {up(CN, 5)}')
need(on == [('c', 12, 12)], 'cells on the threshold')
print(f'G2: centre at distance exactly {RHO} (a near cell): {on[0][1:]}, 12^2 - 12*12 + 12^2 = 144; every other cell without '
      f'a tabulated vertex has | |centre|^2 - 144 | >= {math.floor(gap * 10**4) / 10**4:.4f}')
print(f'G2: {nflat} cells without a tabulated vertex compared with the cells of G1 (translates and mirror images)')
print(f'G2: a cell outside the list has its centre at distance > {RHO}: 3/4 * {M}^2 = {3 * M * M // 4} > ({RHO} + {float(REACH)})^2 and 3/2 + 2 * {HOUSES} > {RHO}; '
      f'the near cells have a, b <= {max(max(c[1:]) for c in near if c[0] == "c")} and k <= {max(c[2] for c in near if c[0] == "H")}')
need(len(used) == len(free), 'unused certificate vertex')
for i in (3, 4):        # vertices whose position would depend on both strips are tabulated
    for j in (3, 4):
        for k in ((('c', i, j), ('c', i + 1, j), ('c', i + 1, j + 1)), (('c', i, j), ('c', i, j + 1), ('c', i + 1, j + 1))):
            need(isfree(frozenset(k)), f'vertex on both strips {k}')
for k in labels('K'): need(isfree(k), 'vertices of K')
# incidences: a vertex of c is a vertex of every cell in its label; an edge of c occurs reversed in the neighbour, once
def edges(c): N = neighbours(c); L = labels(c); return {(L[i - 1], L[i]): N[i] for i in range(len(N))}
for c in near:
    for k in labels(c):
        need(len(k) == 3 and all(x[0] == 'W' or k in labels(x) for x in k), f'incidence {c}')
    for (k1, k2), x in edges(c).items():
        if x[0] != 'W': need(edges(x).get((k2, k1)) == c, f'edge between {c} and {x}')
        else: need(c == 'K' or c[0] == 'H', f'wall edge of {c}')
# the walls: every tabulated vertex on wall 1 except the corner lies on the line y = 0; order of the feet; the fold
F = frozenset; corner = pos(F(('W1', 'W2', 'K'))); feet = [pos(F(('W1', 'K', ('H', 1, 0))))]
onwall = [v for v in CERT['G2'] if "'W1'" in v['k'] and v['kind'] != 'bis']
for v in onwall: need(nano(v['x'])[1] == 0, f'on the line of wall 1: {v["k"]}')
for i in range(1, 6): feet.append(pos(F(('W1', ('H', 1, i - 1), ('H', 1, i)))))
need(all(feet[i][0] < feet[i + 1][0] for i in range(5)) and feet[0][0] > 0, 'order of the feet')
need(all(q[1] == 0 for q in feet), 'feet on the wall')
d = sub(feet[0], corner); need(d[0] > 0 and 0 < d[1] < Q(17, 100) * d[0], 'fold at the first foot below arctan 0.17 < 10 deg')
print(f'corner vertex ({float(corner[0]):.6f}, {float(corner[1]):.6f}); {len(onwall)} tabulated feet on the line of wall 1; '
      f'first feet at {", ".join("%.6f" % float(q[0]) for q in feet[:4])}; fold {math.degrees(math.atan2(d[1], d[0])):.4f} deg')
if dump:
    json.dump([[c if isinstance(c, str) else list(c), [[float(x) for x in pos(k)] for k in labels(c)], float(ratio(poly([pos(k) for k in labels(c)], '')))] for c in near], open(dump, 'w'))

# ================================================================================================== G3, the cone point
x = Q(9009688679, 10**10); g = lambda x: 8 * x**3 - 4 * x**2 - 4 * x + 1     # g(cos(pi/7)) = 0, the largest root
need(g(x) < 0 < g(x + Q(1, 10**9)), 'cos(pi/7)'); C7 = 1 / x; print('G3, regular heptagon: ratio <=', up(C7, 5))
hx = [(Q(0), 1 / S3)]
for _ in range(5): hx.append(mul(hx[-1], (Q(1, 2), H)))
r1 = poly([power(add((Q(1), Q(0)), q), 6, 7) for q in hx], 'neighbour of the heptagon')
q3, eta = far(poly(hx, 'regular hexagon'), 6, 7, Q(173, 100))
print('G3, its neighbours: ratio <=', up(ratio(r1), 5)); print(f'G3, cells at distance >= sqrt(3): eta <= {up(eta, 5)}, ratio <= {up(q3, 5)}')
C0 = max(CG1, CF, CN, C7, ratio(r1), q3)
print('all gadgets: every ratio <=', up(C0, 5)); need(C0 < Q(12886, 10000), 'below 1.2886')
print('ALL OK' if not BAD else f'{len(BAD)} FAILURES'); sys.exit(1 if BAD else 0)
