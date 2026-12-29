"""Test of the two checkers: damaged gadget certificates and damaged copies of the programs must be rejected, undamaged ones accepted.
python3 test_broken.py"""
import copy, json, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
cert = os.path.join(HERE, 'gadget_cert.json'); CHECKERS = ('check_gadget.py', 'check_gadget_second.py')
D0 = json.load(open(cert))
def find(D, *k): return next(v for v in D['G2'] if set(v['k']) == set(k))
def move(v, i, d): v['x'][i] = str(int(v['x'][i]) + d)
W, H0, H1, H2 = "'W1'", "('H', 1, 0)", "('H', 1, 1)", "('H', 1, 2)"
c = lambda a, b: f"('c', {a}, {b})"
def swap(D):
    u, v = find(D, c(3, 3), c(4, 3), c(4, 4)), find(D, c(4, 3), c(4, 4), c(5, 4)); u['x'], v['x'] = v['x'], u['x']
def rename(D): D['G2'][-1]['k'][2] = c(9, 6)
def drop(D): D['G2'].remove(find(D, c(5, 5), c(6, 5), c(6, 6)))
def g1(k, d): return lambda D: D['G1'].__setitem__(k, [D['G1'][k][0], str(int(D['G1'][k][1]) + d)])
def row(k, x, y): return lambda D: D['G2'].append({'k': list(k), 'kind': 'half', 'x': [str(x), str(y)]})
def twice(D):
    v = copy.deepcopy(find(D, c(5, 5), c(6, 5), c(6, 6))); move(v, 0, 10**6); D['G2'].append(v)
def tip(t): return lambda D: find(D, "'K'", W, "'W2'").__setitem__('t', t)
FOOT7 = ("'W1'", "('H', 1, 5)", "('H', 1, 6)"), 11562663376       # the seventh foot of wall 1, which the certificate does not list
TESTS = [('unchanged', lambda D: None), ('seventh foot given too, on the wall', row(*FOOT7, 0)),
    ('third foot 0.01 above the wall', lambda D: move(find(D, W, H1, H2), 1, 10**7)),
    ('third foot 0.03 below the wall', lambda D: move(find(D, W, H1, H2), 1, -3 * 10**7)),
    ('third foot 1e-9 off the wall', lambda D: move(find(D, W, H1, H2), 1, 1)),
    ('first foot 0.005 below the wall', lambda D: move(find(D, "'K'", W, H0), 1, -5 * 10**6)),
    ('first foot 1e-9 off the wall', lambda D: move(find(D, "'K'", W, H0), 1, 1)),
    ('second foot beyond the third', lambda D: move(find(D, W, H0, H1), 0, 18 * 10**8)),
    ('an inner vertex moved by 0.15', lambda D: move(find(D, c(5, 4), c(6, 4), c(6, 5)), 0, 15 * 10**7)),
    ('two inner vertices exchanged', swap), ('a vertex missing', drop), ('a vertex with a wrong name', rename),
    ('corner vertex inside the wedge', tip('200000000')), ('corner vertex too far outside', tip('-600000000')),
    ('strip: vertex p moved up by 0.1', g1('p', 10**8)), ('strip: vertex s_4_0 moved down by 0.12', g1('s_4_0', -12 * 10**7)),
    ('strip: abscissa of p 1e-9 off', lambda D: D['G1']['p'].__setitem__(0, '1')),
    ('strip: abscissa of s_4_1 1e-9 off', lambda D: D['G1']['s_4_1'].__setitem__(0, '2000000001')),
    ('a vertex given twice, 0.001 apart', twice),
    ('a mirror image given too, 0.001 off', row((c(5, 5), c(5, 6), c(6, 6)), 2707350720, 4150514364)),
    ('first foot of wall 2 given too, 0.005 off the wall', row(("'K'", "'W2'", "('H', 2, 0)"), -492583944, 1532197834)),
    ('seventh foot given too, 0.005 off wall 1', row(*FOOT7, 5 * 10**6)),
    ('seventh foot of wall 2 given, 0.005 off the wall', row(("'W2'", "('H', 2, 5)", "('H', 2, 6)"), -3568304201, 10998291434))]
# (description, checker, text of the program, replacement, accepted?): each new check of the programs is shown to be effective
A, B = CHECKERS
PROGRAMS = [
    ('one vertex of a cell moved by a period in the matching', A, 'unmatched({k: P for k, P', "unmatched({k: P if k != 'row 3, x=1' else [add(P[0], (Q(2), Q(0)))] + P[1:] for k, P", False),
    ('one vertex of a cell moved by a period in the matching', B, '    free=unmatched(rows);', "    p=rows['row 3 x=1']; rows['row 3 x=1']=[(p[0][0]+2*S,p[0][1])]+p[1:]\n    free=unmatched(rows);", False),
    ('list of cells up to a, b < 15', A, 'M, HOUSES = 22, 12', 'M, HOUSES = 15, 12', False),
    ('list of cells up to a, b < 16', A, 'M, HOUSES = 22, 12', 'M, HOUSES = 16, 12', True),
    ('list of 5 houses', A, 'M, HOUSES = 22, 12', 'M, HOUSES = 22, 5', False),
    ('list of cells up to a, b < 14', B, '    N=24\n', '    N=7\n', False),
    ('list of cells up to a, b < 16', B, '    N=24\n', '    N=8\n', True),
    ('roots moved by 0.9e-9', A, "    A = (Q(1), Q(0)); B =", "    u = (u[0] + Q(9, 10**10), u[1])\n    A = (Q(1), Q(0)); B =", True),
    ('roots moved by 1.1e-9', A, "    A = (Q(1), Q(0)); B =", "    u = (u[0] + Q(11, 10**10), u[1])\n    A = (Q(1), Q(0)); B =", False),
    ('roots moved by 1e-30', B, '    A=cpow(W,q); D2=', '    W=(W[0]+E,W[1])\n    A=cpow(W,q); D2=', False),
    ('a neighbouring root', A, 'cmath.exp(p / q * cmath.log(zz))', 'cmath.exp(p / q * cmath.log(zz) + 2j * cmath.pi / q)', False),
    ('a neighbouring root', B, 'return power_arg(z,p,q,math.atan2(y,x))', 'return power_arg(z,p,q,math.atan2(y,x)+2*math.pi)', False)]
bad = 0
def report(name, checker, path, want):
    global bad
    r = subprocess.run([sys.executable, checker, path], capture_output=True, text=True); ok = (r.returncode == 0) == want; bad += not ok
    out = r.stdout.splitlines(); err = r.stderr.splitlines(); why = next((l for l in out if l.startswith('FAIL')), '')
    if r.returncode and not why: why = ('assert ' + err[-2 - ('^' in err[-2])].strip().split('assert ', 1)[-1]) if err[-1].startswith('AssertionError') else err[-1]
    print(f'{os.path.basename(checker)}: {name}: {"accepted" if r.returncode == 0 else "rejected"}{" [" + why[:90] + "]" if why else ""}{"" if ok else "   <-- WRONG"}')
with tempfile.TemporaryDirectory() as T:
    path = os.path.join(T, 'cert.json')
    for i, (name, f) in enumerate(TESTS):
        D = copy.deepcopy(D0); f(D); json.dump(D, open(path, 'w'))
        for k in CHECKERS: report(name, os.path.join(HERE, k), path, i < 2)
    print('damaged programs, undamaged certificate')
    for name, k, a, b, want in PROGRAMS:
        t = open(os.path.join(HERE, k), encoding='utf-8').read(); assert a in t, (name, k); copy_ = os.path.join(T, k)
        open(copy_, 'w', encoding='utf-8').write(t.replace(a, b)); report(name, copy_, cert, want)
print('ALL AS EXPECTED' if not bad else f'{bad} WRONG'); sys.exit(1 if bad else 0)
