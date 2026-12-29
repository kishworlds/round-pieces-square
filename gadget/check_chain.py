"""The inequalities between explicit numbers in Sections 2, 3 and 7 of the paper.   python3 check_chain.py [certificate.json]

Part 1 (Sections 2 and 3: lower bound, chain of boundary pieces): exact fractions. Square roots, sines, cosines and tangents
are replaced by rational bounds on the correct side; angles are in degrees.
Part 2 (Section 7: the patterns of the mesh): the positions in the strip and the names of the vertices of the corner gadget are
read from gadget_cert.json; the inequalities are checked with exact fractions, the names by going through the finite lists.
Part 3 builds chains of Section 3 in double precision, as a test that is not used in the proof. It is scale-free: every
condition is checked with the piece scaled to inradius 1, because the pieces get smaller than the smallest double.
Python 3 standard library only."""
from fractions import Fraction as Q
import ast, json, math, os, sys
bad = []
def need(c, m):
    print('ok  ' if c else 'FAIL', m)
    if not c: bad.append(m)
def dec(x, up, d=5):
    """decimal with d places, rounded up or down"""
    n = x.numerator * 10**d; n = -(-n // x.denominator) if up else n // x.denominator
    return f'{"-" if n < 0 else ""}{abs(n) // 10**d}.{abs(n) % 10**d:0{d}d}'
def less(lhs, rhs, m): need(lhs < rhs, f'{m}: {dec(lhs, True)} < {dec(rhs, False)}')      # an upper and a lower bound
def root(x, upper, d=10**20):
    v = Q(math.isqrt(int(x * d * d)), d); return v + Q(1, d) if upper else v
def series(x, k, terms):
    """partial sum of x^k/k! - x^(k+2)/(k+2)! + ...; for 0 < x < 1 the sum of the series lies between two consecutive ones"""
    return sum(((-1)**i * x**(k + 2 * i) / math.factorial(k + 2 * i) for i in range(terms)), Q(0))
def arctan(n, terms): return sum(Q((-1)**i, (2 * i + 1) * n**(2 * i + 1)) for i in range(terms))
PI = (16 * arctan(5, 20) - 4 * arctan(239, 7), 16 * arctan(5, 21) - 4 * arctan(239, 6))    # Machin: a lower and an upper bound
def rad(deg, upper): return Q(deg) * PI[upper] / 180
# bounds for angles 0 < deg < 57, where the sine increases and the cosine decreases
def sin(deg, upper): return series(rad(deg, upper), 1, 11 if upper else 10)
def cos(deg, upper): return series(rad(deg, not upper), 0, 11 if upper else 10)
def tan(deg, upper): return sin(deg, upper) / cos(deg, not upper)

# ------------------------------------------------------------------------------------------------ part 1
print('Section 2')
csc = lambda t: (1 + t * t) / (2 * t)            # t = tan(theta/2)
G = lambda t: Q(1, 4) + csc(t)**2                # the function F of the paper in terms of t
lo, hi = Q(82, 100), Q(83, 100)
need((1 + lo)**2 / 2 < G(lo)**2 and (1 + hi)**2 / 2 > G(hi)**2, '0.82 < t* < 0.83')
for _ in range(70):
    m = (lo + hi) / 2
    if (1 + m)**2 / 2 < G(m)**2: lo = m
    else: hi = m
gl, gu = G(hi), G(lo)                            # lo < t* < hi and gl < gamma* < gu
need(Q('0.822475043') < lo and hi < Q('0.822475044'), 't* = 0.822475043...')
need(Q('1.2886844618') < gl and gu < Q('1.2886844619'), 'gamma* = 1.2886844618...')
need(gl > Q('1.2886') and gu < Q('1.2887'), '1.2886 < gamma* < 1.2887')
a, b = Q('0.8224'), Q('0.82248')
need((1 + a)**2 / 2 < G(a)**2 and (1 + b)**2 / 2 > G(b)**2, '0.8224 < t* < 0.82248')
need((1 + a)**2 / 2 > Q('1.2886')**2 and (1 + b)**2 / 2 < Q('1.2887')**2, '(1 + t)/sqrt(2) > 1.2886 at t = 0.8224 and < 1.2887 at t = 0.82248')
need(tan(Q('39.4364'), True) < lo and hi < tan(Q('39.43645'), False), 'theta* = 78.8728... deg')
need(Q(1, 2) > (1 - 2 / Q('2.6')**2)**2, '(1 + csc(22.5 deg))/2 > 1.8')       # csc^2 = 2/(1 - sqrt(1/2)) > 2.6^2
t1 = Q('0.8196')
need((2 * Q('1.2887') - 1)**2 < 1 + 1 / t1**2, 'one-angle bound > 1.2887 when tan(theta/2) <= 0.8196')
Ymax, Ymin = csc(t1)**2 - Q(1, 4), csc(hi)**2 - Q(1, 4); cmax = (1 - t1**2) / (1 + t1**2)
need(Q(1, 2) < Ymin <= Ymax < 1, '1/2 < Y < 1 for 0.8196 <= tan(theta/2) <= t*')
need(1 - Ymax * (2 * Ymax - 1) > Ymax * (2 * Ymax + 1) * cmax > 0, 'lambda_2 > 0 on the same interval')

print('Section 3')
R = Q('1.2892'); less(gu + Q(1, 2000), R, 'R')
ul, uu = root(gl**2 / csc(lo)**2 - 1, False), root(gu**2 / csc(hi)**2 - 1, True)      # u at theta*
u90 = root(gu**2 - 1, True)                                                           # u at 90 deg, upper bound
less(2 * u90, Q('1.626'), '2 u(90 deg)')
need(2 * ul - 1 / lo > 0, 'at theta*: 2u - 1/t > 0')
less(2 * u90 - lo, Q('0.81'), 'tan betabar'); less(Q('0.81'), tan(40, False), 'tan 40 deg > 0.81')
sl, su = 2 * csc(hi), 2 * csc(lo)                                                     # sigma = 2/sin(theta*)
fl, fu = (4 * ul - su) / (2 * uu * (su - 2 * ul)), (4 * uu - sl) / (2 * ul * (sl - 2 * uu))
less(tan(54, True), Q('1.3764'), 'tan 54 deg'); less(Q('1.3764'), fl, 'tan(alphabar + betabar) at theta* > 1.3764')
need(tan(Q('54.31'), True) < fl and fu < tan(Q('54.315'), False), 'largest valley angle at theta*: 108.62... deg')
# Lemma "one step"
less(1 + 1 / lo**2, Q('2.479'), '1 + 1/t*^2'); less(2 * (1 - lo**2) / (1 + lo**2)**2, Q('0.2303'), 'derivative of the sine')
less(Q('0.7738'), ul, 'u(theta*) > 0.7738'); less(2 * gu**2 * Q('0.2303') / Q('0.7738'), Q('0.989'), 'difference of 2u, divided by h')
less(Q('1.626') * 2 / (1 + lo**2), Q('1.941'), 'difference of the directions, divided by h')
less(1 + Q('2.479') + Q('0.989') + Q('1.941'), Q('6.5'), 'sum of the four terms')
less(1 - lo, Q('0.1776'), '1 - t*'); less(Q('6.5') * Q('0.1776') / Q('2.4'), Q(1, 2), '6.5 h/eps for n >= 2.4/eps')
# Lemma "one piece"
need(hi < tan(Q('39.4365'), False), 'theta* < 78.873 deg')
less(Q(54 + 80 - 90), Q('78.8728'), 'the head of a piece i >= 1 turns by a positive angle'); less(2 * Q('78.873'), Q(162), 'the head of the corner piece turns by a positive angle')
less((1 + root(Q(2), True)) / 2, gl, '(1 + sqrt 2)/2 < gamma*')
f = lambda t: (1 + t) * (t * t + 2 * t - 1) / (1 + t * t)                             # (1 + t)(sin - cos), increasing in t
need(Q('1.436') < f(lo) and f(hi) < Q('1.437'), '(1 + t_0)(sin theta_0 - cos theta_0) = 1.436...'); less(hi + tan(27, True), Q('1.333'), 't_0 + tan 27 deg')
# Lemma "sizes": tan(alpha_0) = tan(54 deg - beta_0) with tan(beta_0) = 2u - t*
Bl, Bu = 2 * ul - hi, 2 * uu - lo
Al, Au = (tan(54, False) - Bu) / (1 + tan(54, False) * Bu), (tan(54, True) - Bl) / (1 + tan(54, True) * Bl)
rl, ru = (lo + Al) / (1 / lo + Bu), (hi + Au) / (1 / hi + Bl)
need(Q('0.591') < rl and ru < Q('0.592'), 'r_1 = 0.591...'); less(Q('1.822'), 1 + lo, 'b_1 > 1.822'); less(Q(3), Q('1.822') + 2 * Q('0.59'), 'L > 3')
less(u90, Q('0.82'), 'height of the centre'); less(Q('0.82') + R, Q('2.11'), '0.82 + R'); less(Q('2.11') * Q('0.60'), Q('1.27'), '2.11 r_1')
less((1 + hi) / 2 + R, Q('2.21'), 'coordinates of the corner piece')
# Lemma "the region Q"
less(Q('16.8'), Q('78.8728') - 90 + 28, 'smallest normal direction > 16.8 deg'); less(Q('0.289'), sin(Q('16.8'), False), 'sin 16.8 deg > 0.289')
less(Q('0.69'), Q('0.289') * (3 - Q('0.60')), '0.289 (3 - 0.60) > 0.69'); less(Q('0.8'), sin(54, False), 'sin 54 deg > 0.8')
need(sin(54, False) > cos(54, True), 'sin 54 deg > cos 54 deg'); less(Q('0.60'), Q('0.8') * Q('1.82'), '0.8 * 1.82 > 0.60')

# ------------------------------------------------------------------------------------------------ part 2
print('Section 7')
cert = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gadget_cert.json')))
N = {1: 'p', 2: 'a', 3: 's_3_0', 4: 't_3_0', 5: 't_3_1', 6: 't_4_0', 7: 's_4_0', 8: 's_4_1'}
v = {k: tuple(Q(int(x), 10**9) for x in cert['G1'][n]) for k, n in N.items()}; v[8] = (v[8][0] - 2, v[8][1])
hl, hu = root(Q(3), False) / 2, root(Q(3), True) / 2; dl, du = root(Q(1, 3), False), root(Q(1, 3), True)     # h = sqrt(3)/2, 1/sqrt(3)
bar, circ = (lambda p: (-p[0], p[1])), (lambda p: (2 - p[0], p[1]))
def w(x2, up): return (Q(x2, 2), 5 * (hu if up else hl) + (du if up else dl) / (1 + x2 % 2))   # the point w_x, x = x2/2
CELLS = {'house': [(0, 0), (2, 0), circ(v[1]), circ(v[2]), v[2], v[1]], (0, 3): [v[1], v[2], v[3], v[4], bar(v[3]), bar(v[2])],
         (1, 3): [v[2], circ(v[2]), circ(v[3]), v[5], v[3]], (Q(1, 2), 4): [v[3], v[5], v[7], v[6], v[8], v[4]],
         (0, 5): [v[8], v[6], 1, 0, -1, bar(v[6])], (1, 5): [v[7], circ(v[6]), 3, 2, 1, v[6]]}      # an integer x2 stands for w_{x2/2}
def points(c, up): return [w(p, up) if isinstance(p, int) else (Q(p[0]), Q(p[1])) for p in c]
def far2(p, q, p_, q_): return (p[0] - q[0])**2 + max(abs(p_[1] - q[1]), abs(q_[1] - p[1]), abs(p[1] - q[1]))**2   # upper bound for the squared distance
diam2 = max(far2(P[i], P[j], P_[i], P_[j]) for c in CELLS.values() for P, P_ in [(points(c, False), points(c, True))] for i in range(len(P)) for j in range(len(P)))
less(root(diam2, True), Q(3), 'cells of the strip: diameter')
near = max((p[0] - k[0])**2 + max(abs(p_[1] - k[1] * hl), abs(p[1] - k[1] * hu))**2 for k, c in CELLS.items() if k != 'house' for p, p_ in zip(points(c, False), points(c, True)))
less(root(near, True), Q('1.1'), 'distance of a vertex of the cell of a + b omega from this point')
less(max((Q(3, 2) + 4 + p[0])**2 + p[1]**2 for p in points(CELLS['house'], True)), Q(64), 'houses H_0, H_1, H_2: squared absolute value')
less(Q(8) + Q('1.1'), Q(10), 'flat vertices of the cells with a tabulated vertex'); less(5 * hu + du, Q('4.91'), '5h + 1/sqrt(3)')
less(Q('4.6'), 5 * hl + dl / 2, '5h + 1/(2 sqrt(3)) > 4.6'); less(Q(5), (5 - du) / hu, '(5 - 1/sqrt(3))/h > 5'); less(Q(4), (5 - Q('1.1')) / hu, '(5 - 1.1)/h > 4')
less(Q('4.9'), 7 * hl - Q('1.1'), '7h - 1.1 > 4.9'); less(Q(6), Q('7.5') * hl, '7.5 h > 6'); less(5 + Q('1.1'), Q(10), 'flat vertices of the cells a, b <= 5')
hs = [Q(0)] + [v[i][1] for i in range(1, 9)]
need(len(set(hs)) == 9 and max(hs) < Q('3.8904'), 'the heights of the feet and of v_1, ..., v_8 are different and less than 3.8904')
need(all(v[i][0] == 0 for i in (1, 4, 8)) and all(v[i][0] == 1 for i in (5, 7)) and all(0 < v[i][0] < 1 for i in (2, 3, 6)), 'v_1, v_4, v_8 on x = 0; v_5, v_7 on x = 1; v_2, v_3, v_6 between')
# names of vertices: the neighbours of the cells, equation (13); K, ('H', s, k), ('c', a, b), W1, W2 as in the certificate
c = lambda a, b: ('c', a, b)
def mirror(x): return {'W1': 'W2', 'W2': 'W1', 'K': 'K'}[x] if isinstance(x, str) else ('H', 3 - x[1], x[2]) if x[0] == 'H' else c(x[2], x[1])
def neighbours(x):
    if x == 'K': return ['W1', ('H', 1, 0), c(3, 3), ('H', 2, 0), 'W2']
    if x[0] == 'H':
        k = x[2]
        if x[1] == 2: return [mirror(y) for y in neighbours(mirror(x))][::-1]
        return ['W1', ('H', 1, k + 1), c(2 * k + 5, 3), c(2 * k + 4, 3), c(2 * k + 3, 3), ('H', 1, k - 1) if k else 'K']
    a, b = x[1:]
    if a == b == 3: return [c(4, 3), c(4, 4), c(3, 4), ('H', 2, 0), 'K', ('H', 1, 0)]
    if b == 3: return [c(a + 1, 3), c(a + 1, 4), c(a, 4), c(a - 1, 3)] + ([('H', 1, (a - 5) // 2), ('H', 1, (a - 3) // 2)] if a % 2 else [('H', 1, (a - 4) // 2)])
    if a == 3: return [mirror(y) for y in neighbours(mirror(x))][::-1]
    return [c(a + 1, b), c(a + 1, b + 1), c(a, b + 1), c(a - 1, b), c(a - 1, b - 1), c(a, b - 1)]
def vertices(x): L = neighbours(x); return [frozenset((x, L[i], L[(i + 1) % len(L)])) for i in range(len(L))]
is_c = lambda x: not isinstance(x, str) and x[0] == 'c'
def side1(s):
    """the vertex has its flat position in the strip along wall 1"""
    H = {x[1] for x in s if x[0] == 'H'} | {int(x[1]) for x in s if x[0] == 'W'}
    return H == {1} or all(map(is_c, s)) and min(x[2] for x in s) <= 4 and min(x[1] for x in s) >= 5
def inner(s): return all(map(is_c, s)) and min(min(x[1:]) for x in s) >= 5
rows = [frozenset(ast.literal_eval(x) for x in r['k']) for r in cert['G2']]; TAB = set(rows) | {frozenset(map(mirror, s)) for s in rows}
ALL = ['K'] + [('H', s, k) for s in (1, 2) for k in range(12)] + [c(a, b) for a in range(3, 26) for b in range(3, 26)]
VERT = {s for x in ALL for s in vertices(x)}
need(len(rows) == len(set(rows)) == 34 and len(TAB) == 67 and TAB <= VERT, '34 different names in Table 3; with the mirror images 67 tabulated vertices, all of them vertices of cells')
with_tab = [x for x in ALL if any(s in TAB for s in vertices(x))]
need(len(with_tab) == 40 and all(x == 'K' or (x[2] <= 2 if x[0] == 'H' else max(x[1:]) <= 8) for x in with_tab), '40 cells have a tabulated vertex: K, houses with k <= 2, and cells (a,b) with a, b <= 8')
need(all(c(a, b) in with_tab for a in range(3, 6) for b in range(3, 6)) and all(s in TAB for s in vertices('K')), 'the cells (a,b) with a, b <= 5 are among them; all vertices of K are tabulated')
flat = VERT - TAB
need(all(side1(s) + side1(frozenset(map(mirror, s))) + inner(s) == 1 for s in flat), 'every other vertex is of exactly one of the three kinds')
need(all(any(is_c(x) and x[1] >= 7 or x[0] == 'H' and x[2] >= 3 for x in s) for s in flat if side1(s)), 'those of the first kind belong to a cell (a,b) with a >= 7 or to a house with k >= 3')
# Lemma 30 and Proposition 31, lengths in units of delta
need(Q(200, 2) + 10 <= 200 - 50, 'r/2 + 10 <= r - 50 for r >= 200'); less(Q(43), 50 * hl, '50 sin 60 deg > 43'); less(Q(90), 2 * root(Q(50**2 - 10**2), False), 'chord at distance 10 in a disk of radius 50 > 90')

# ------------------------------------------------------------------------------------------------ part 3 (numerical)
def chain(eps):
    """returns n, half side, log10 of the smallest inradius, largest excess of a distance over the radius gamma* + eps/2"""
    t0, g = float(lo), float(gu); n = math.ceil(2.4 / eps - 1e-9); h = (1 - t0) / n; t = [t0 + i * h for i in range(n)] + [1.0]
    T, T27 = math.tan(math.radians(54)), math.tan(math.radians(27)); e = lambda x: complex(1 - x * x, 2 * x) / (1 + x * x)
    B = [2 * math.sqrt(g * g * (2 * x / (1 + x * x))**2 - 1) - x for x in t[:-1]] + [T27]; A = [(T - b) / (1 + T * b) for b in B[:-1]] + [T27]
    log, r, L, worst = 0.0, 1.0, 1 + t0, -9.0
    for i in range(1, n + 1):
        q = (t[i-1] + A[i-1]) / (1 / t[i-1] + B[i-1]); assert q <= 1; r *= q; log += math.log10(q); width = 1 / t[i-1] + t[i]; L += r * width
        s = (1 + t[i-1]**2) / (2 * t[i-1]); z = complex(s, math.sqrt(g * g - s * s))        # the centre of the circle, in the scale of the piece
        corners = (0, width, (1 / t[i-1] + B[i-1]) * e(t[i-1]), width + (t[i] + A[i]) * e(t[i]))
        worst = max([worst, abs(complex(1 / t[i-1], 1) - z) + 1 - g - eps / 2] + [abs(p - z) - g - eps / 2 for p in corners])
    return n, L, log, worst
print('numerical test (not part of the proof): chains')
for eps in (1e-2, 1e-3, 1e-4):
    n, L, log, worst = chain(eps)
    if worst >= 0: bad.append('chain')
    print(f'     eps = {eps}: n = {n}, half side {L:.4f}, valley points m = {4 * (2 * n + 1)}, smallest inradius about 10^{log:.1f}, all points inside the circles: {worst < 0}')
print('ALL OK' if not bad else f'{len(bad)} FAILURES'); sys.exit(1 if bad else 0)
