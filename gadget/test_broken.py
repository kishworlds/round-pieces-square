"""Test of the checker: damaged gadget certificates must be rejected.   python3 test_broken.py [checker.py certificate.json]"""
import copy, json, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
checker, cert = sys.argv[1:3] if len(sys.argv) > 2 else (os.path.join(HERE, 'check_gadget.py'), os.path.join(HERE, 'gadget_cert.json'))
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
def tip(t): return lambda D: find(D, "'K'", W, "'W2'").__setitem__('t', t)
TESTS = [('unchanged', lambda D: None),
    ('third foot 0.01 above the wall', lambda D: move(find(D, W, H1, H2), 1, 10**7)),
    ('third foot 0.03 below the wall', lambda D: move(find(D, W, H1, H2), 1, -3 * 10**7)),
    ('third foot 1e-9 off the wall', lambda D: move(find(D, W, H1, H2), 1, 1)),
    ('first foot 0.005 below the wall', lambda D: move(find(D, "'K'", W, H0), 1, -5 * 10**6)),
    ('first foot 1e-9 off the wall', lambda D: move(find(D, "'K'", W, H0), 1, 1)),
    ('second foot beyond the third', lambda D: move(find(D, W, H0, H1), 0, 18 * 10**8)),
    ('an inner vertex moved by 0.15', lambda D: move(find(D, c(5, 4), c(6, 4), c(6, 5)), 0, 15 * 10**7)),
    ('two inner vertices exchanged', swap), ('a vertex missing', drop), ('a vertex with a wrong name', rename),
    ('corner vertex inside the wedge', tip('200000000')), ('corner vertex too far outside', tip('-600000000')),
    ('strip: vertex p moved up by 0.1', g1('p', 10**8)), ('strip: vertex s_4_0 moved down by 0.12', g1('s_4_0', -12 * 10**7))]
bad = 0
with tempfile.TemporaryDirectory() as T:
    for i, (name, f) in enumerate(TESTS):
        D = copy.deepcopy(D0); f(D); path = os.path.join(T, 'cert.json'); json.dump(D, open(path, 'w'))
        r = subprocess.run([sys.executable, checker, path], capture_output=True, text=True); ok = (r.returncode == 0) == (i == 0); bad += not ok
        print(f'{name}: {"accepted" if r.returncode == 0 else "rejected"}{"" if ok else "   <-- WRONG"}')
print('ALL AS EXPECTED' if not bad else f'{bad} WRONG'); sys.exit(1 if bad else 0)
