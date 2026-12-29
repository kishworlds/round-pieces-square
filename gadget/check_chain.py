"""The numbers of Sections 2 and 3 (lower bound, chain of boundary pieces).   python3 check_chain.py

Part 1 checks the inequalities used in the proofs, all with exact fractions: square roots and tangents are replaced by
rational bounds on the correct side. Part 2 builds chains numerically as a test; it is not used in the proof. Part 2 is
scale-free: every condition is checked with the piece scaled to inradius 1, because the pieces get smaller than the
smallest double (10^-1065 for eps = 0.0001). Python 3 standard library only."""
from fractions import Fraction as Q
import math, sys
bad = []
def need(c, m):
    print('ok  ' if c else 'FAIL', m)
    if not c: bad.append(m)
def dec(x, up, d=4):
    """decimal with d places, rounded up or down"""
    n = x.numerator * 10**d; n = -(-n // x.denominator) if up else n // x.denominator; return f'{n // 10**d}.{n % 10**d:0{d}d}'
def less(lhs, rhs, m): need(lhs < rhs, f'{m}: {dec(lhs, True)} < {dec(rhs, False)}')      # an upper and a lower bound
def root(x, upper, d=10**20):
    v = Q(math.isqrt(int(x * d * d)), d); return v + Q(1, d) if upper else v
def series(x, k, terms):
    """partial sum of x^k/k! - x^(k+2)/(k+2)! + ...; for 0 < x < 1 the sum of the series lies between two consecutive ones"""
    s = Q(0)
    for i in range(terms): s += (-1)**i * x**(k + 2 * i) / math.factorial(k + 2 * i)
    return s
def arctan(n, terms): return sum(Q((-1)**i, (2 * i + 1) * n**(2 * i + 1)) for i in range(terms))
PI = (16 * arctan(5, 20) - 4 * arctan(239, 7), 16 * arctan(5, 21) - 4 * arctan(239, 6))    # Machin: a lower and an upper bound
def tan(deg, upper):
    """rational bound for the tangent of an angle in degrees, 0 < deg < 57"""
    x = Q(deg) * PI[upper] / 180
    return series(x, 1, 9) / series(x, 0, 10) if upper else series(x, 1, 10) / series(x, 0, 9)

# ------------------------------------------------------------------------------------------------ part 1
csc = lambda t: (1 + t * t) / (2 * t)            # t = tan(theta/2)
G = lambda t: Q(1, 4) + csc(t)**2                # the function F of the paper in terms of t
lo, hi = Q(82, 100), Q(83, 100)
need((1 + lo)**2 / 2 < G(lo)**2 and (1 + hi)**2 / 2 > G(hi)**2, '0.82 < t* < 0.83')
for _ in range(70):
    m = (lo + hi) / 2
    if (1 + m)**2 / 2 < G(m)**2: lo = m
    else: hi = m
gl, gu = G(hi), G(lo)
need(Q(822475043, 10**9) < lo and hi < Q(822475044, 10**9), 't* = 0.822475043...')
need(Q(12886844618, 10**10) < gl and gu < Q(12886844619, 10**10), 'gamma* = 1.2886844618...')
need(gl > Q(12886, 10**4) and gu < Q(12887, 10**4), '1.2886 < gamma* < 1.2887')
a, b = Q('0.8224'), Q('0.82248')                 # the two points used in Section 2
need((1 + a)**2 / 2 < G(a)**2 and (1 + b)**2 / 2 > G(b)**2, '0.8224 < t* < 0.82248')
need((1 + a)**2 / 2 > Q(12886, 10**4)**2 and (1 + b)**2 / 2 < Q(12887, 10**4)**2, '(1 + t)/sqrt(2) > 1.2886 at t = 0.8224 and < 1.2887 at t = 0.82248')
need(tan(Q('39.4364'), True) < lo and hi < tan(Q('39.43645'), False), 'theta* = 78.8728... deg')
need(Q(1, 2) > (1 - 2 / Q(26, 10)**2)**2, '(1 + csc(22.5 deg))/2 > 1.8')      # csc^2 = 2/(1 - sqrt(1/2)) > 2.6^2
t1 = Q(8196, 10000)
need((2 * Q(12887, 10**4) - 1)**2 < 1 + 1 / t1**2, 'one-angle bound > 1.2887 when tan(theta/2) <= 0.8196')
Ymax, Ymin = csc(t1)**2 - Q(1, 4), csc(hi)**2 - Q(1, 4); cmax = (1 - t1**2) / (1 + t1**2)
need(Q(1, 2) < Ymin <= Ymax < 1, '1/2 < Y < 1 for 0.8196 <= tan(theta/2) <= t*')
need(1 - Ymax * (2 * Ymax - 1) > Ymax * (2 * Ymax + 1) * cmax > 0, 'lambda_2 > 0 on the same interval')
# valley angle: u^2 = gamma*^2 sin^2 - 1, sigma = 2/sin; tan of the largest half angle is (4u-sigma)/(2u(sigma-2u))
ul, uu = root(gl**2 / csc(lo)**2 - 1, False), root(gu**2 / csc(hi)**2 - 1, True); sl, su = 2 * csc(hi), 2 * csc(lo)
fl, fu = (4 * ul - su) / (2 * uu * (su - 2 * ul)), (4 * uu - sl) / (2 * ul * (sl - 2 * uu)); T = Q(13764, 10000)
need(tan(54, True) < T, 'tan 54 deg < 1.3764'); need(fl > T, 'at theta*: tan(alpha + beta) > 1.3764')
need(tan(Q('54.31'), True) < fl and fu < tan(Q('54.315'), False), 'largest valley angle at theta*: 108.62... deg')
u90 = root(gu**2 - 1, True)
need(2 * u90 < Q(1626, 1000), '2 u(90 deg) < 1.626'); need(2 * ul - 1 / lo > 0, 'at theta*: 2u - 1/t > 0')
less(2 * u90 - 1, Q(63, 100), 'tan alpha < 0.63'); less(Q(63, 100), tan(33, False), '0.63 < tan 33 deg')
less(2 * u90 - lo, Q(81, 100), 'tan beta < 0.81'); less(Q(81, 100), tan(40, False), '0.81 < tan 40 deg')
# corner piece and first side piece, at theta_0 = theta* (s - c is increasing in t)
R = Q(12892, 10000); s, c = 2 * lo / (1 + lo**2), (1 - lo**2) / (1 + lo**2)
need(gu + Q(1, 2000) < R, 'R < 1.2892')
less(hi + tan(20, True), (1 + lo) * (s - c), 'first valley point inside the circle of the corner piece')
less(tan(34, True), 2 * ul - hi, 'first valley point inside the circle of the first side piece')
less(1 / (2 * lo**2), Q(1), 'unit disk inside the circle of the corner piece, 1/(2 t^2) < 1')
less(tan(27, True), 2 * root(gl**2 - 1, False) - 1, 'last valley: tan 27 deg')
r1l, r1u = (lo + tan(20, False)) / (1 / lo + tan(34, True)), (hi + tan(20, True)) / (1 / hi + tan(34, False))
less(Q(62, 100), r1l, '0.62 < r_1'); less(r1u, Q(64, 100), 'r_1 < 0.64')
less(Q(1626, 1000) / (1 + tan(21, False)), Q(118, 100), 'r_{i+1}/r_i for 1 <= i < n, upper bound')
less(Q(40, 100), (lo + tan(14, False)) / (1 / lo + Q(81, 100)), 'r_{i+1}/r_i, lower bound')
less(root(R**2 - 1, True), Q(82, 100), 'k'); less(Q(82, 100) + R, Q(211, 100), 'k + R')
less(root(2 * R**2, True), Q(183, 100), 'sqrt(2) R'); less(Q(211, 100) * (1 / lo - lo) / 2, Q(43, 100), '2.11 cot theta*')
less((1 + hi) * (Q(1, 2) + root(Q(1, 2), True)), Q(221, 100), 'largest abscissa of the corner piece'); less(Q(305, 100), 1 + lo + 2 * Q(62, 100), 'b_2')
less(Q(165, 100) * Q(64, 100), Q(182, 100), 'below the diagonal, i = 1'); less(Q(165, 100) * Q(118, 100), Q(2), 'below the diagonal, i >= 2')
less(Q(43, 100) * Q(118, 100), Q(2), 'pieces that are not consecutive')

# ------------------------------------------------------------------------------------------------ part 2 (numerical)
t = float(lo); ftan = lambda x: math.tan(math.radians(x))
def chain(eps, step):
    """returns n, b_{n+1}, log10 of the smallest piece; asserts all conditions, scale-free"""
    g = float(gu); R = g + eps / 2; t0 = t + eps / 4; th = 2 * math.atan(t0); n = math.ceil((math.pi / 2 - th) / step)
    e = (math.pi / 2 - th) / n; assert (1 + t0) / 2**.5 < R
    b, r, log = 1 + t0, 1.0, 0.0; B = 34.; tt = t0; ratio = (t0 + ftan(20)) / (1 / t0 + ftan(B)); gap = 1 + t0; biggest = ratio
    for i in range(1, n + 1):
        # `gap` = (b_i - b_{i-1}) / r_{i-1};  the piece lies below the diagonal if (k - w/2 + sqrt2 R) r_i < b_i
        r *= ratio; log += math.log10(ratio); t1 = math.tan((th + e) / 2); w = 1 / tt + t1; y = math.sqrt(R * R - w * w / 4)
        assert math.hypot(1 / tt - w / 2, 1 - y) + 1 < R, 'disk inside the circle'
        ll = 1 / tt + ftan(B); assert math.hypot(ll * math.cos(th) - w / 2, ll * math.sin(th) - y) < R, 'left valley point'
        assert (y - w / 2 + 2**.5 * R) * ratio < gap, 'below the diagonal'
        th2 = th + e; sn, cs = math.sin(th2), math.cos(th2); u = math.sqrt(g * g * sn * sn - 1)
        A0, B0 = math.degrees(math.atan(2 * u - 1 / t1)), math.degrees(math.atan(2 * u - t1))
        if i == n: A = B1 = 27.
        else: assert A0 + B0 > 54; A = A0 - (A0 + B0 - 54) / 2; B1 = 54 - A
        lr = t1 + ftan(A); assert math.hypot(w / 2 + lr * cs, lr * sn - y) < R, 'right valley point'
        assert 180 - math.degrees(e) - 2 * A - 2 * B > 0, 'turning of the head'
        b += w * r; gap = w; ratio = lr / (1 / t1 + ftan(B1)); th, tt, B = th2, t1, B1
        assert i == n or 0.4 < ratio < 1.18
    return n, b, log
print('numerical test (not part of the proof): chains')
for eps, step in ((1e-2, 2e-3), (1e-3, 2e-4), (1e-4, 2e-5)):
    n, b, log = chain(eps, step)
    print(f'     eps = {eps}: n = {n}, half side {b:.4f}, valleys m = {4 * (2 * n + 1)}, smallest inradius about 10^{log:.1f}')
print('ALL OK' if not bad else f'{len(bad)} FAILURES'); sys.exit(1 if bad else 0)
