# Compares the numbers of the paper with the saved outputs and the certificates (numbers.md gives the commands).
# Run from anywhere:  python3 numbers_check.py   (standard library only, about a second)
import json, os, re, sys
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.abspath(__file__))
def read(f): return open(os.path.join(ROOT, f), encoding='utf-8').read()
TEX = read('paper/optimal-aspect-ratio-square.tex')
G1, G2, BR, CH = ('gadget/results/' + n + '.txt' for n in ('check_gadget', 'check_gadget_second', 'test_broken', 'check_chain'))
bad = 0
def fail(*a):
    global bad
    print('NOT FOUND', *a); bad += 1

# (row of numbers.md, strings in the paper, saved output, strings in that output)
ROWS = [
    ('gamma', [r'\gs=1.2886844618\ldots', r'\tan(\ts/2)=0.822475043\ldots', r'\ts=78.8728\ldots^\circ', r'1.2886<\gs<1.2887'], CH,
     ['ok   gamma* = 1.2886844618...', 'ok   t* = 0.822475043...', 'ok   theta* = 78.8728... deg', 'ok   1.2886 < gamma* < 1.2887']),
    ('two-points', [r'At $\tan(\theta/2)=0.8224$ one has', r'at $\tan(\theta/2)=0.82248$ the opposite', r'$0.8224<\tan(\ts/2)<0.82248$'], CH,
     ['ok   0.8224 < t* < 0.82248', 'ok   (1 + t)/sqrt(2) > 1.2886 at t = 0.8224 and < 1.2887 at t = 0.82248']),
    ('one-angle', [r'If $\tan(\theta_{i+1}/2)<0.8196$', r'greater than $1.2887>\gs$'], CH, ['ok   one-angle bound > 1.2887 when tan(theta/2) <= 0.8196']),
    ('weights', [r'\frac12<Y<1$ and $\lambda_2>0$'], CH, ['ok   1/2 < Y < 1 for 0.8196 <= tan(theta/2) <= t*', 'ok   lambda_2 > 0 on the same interval']),
    ('valley', [r'f>1.3764>\tan54^\circ', r'108.62\ldots^\circ', r'<1.626$', r'<0.63<\tan33^\circ', r'<0.81<\tan40^\circ'], CH,
     ['ok   tan 54 deg < 1.3764', 'ok   at theta*: tan(alpha + beta) > 1.3764', 'ok   largest valley angle at theta*: 108.62... deg',
      'ok   2 u(90 deg) < 1.626', 'ok   tan alpha < 0.63', 'ok   0.63 < tan 33 deg', 'ok   tan beta < 0.81', 'ok   0.81 < tan 40 deg']),
    ('first-pieces', [r'$1.436\ldots$', r'$1.186\ldots$', r'$0.627\ldots$', '$0.62<r_1<0.64$', '<2.21$', '>3.05$'], CH,
     ['ok   first valley point inside the circle of the corner piece: 1.1865 < 1.4365', 'ok   0.62 < r_1: 0.6200 < 0.6276', 'ok   r_1 < 0.64: 0.6277 < 0.6400',
      'ok   largest abscissa of the corner piece: 2.2000 < 2.2100', 'ok   b_2: 3.0500 < 3.0624']),
    ('sizes', [r'0.40<\frac{r_{i+1}}{r_i}', '<1.18', '<0.82$', '=2.11r_i$', r'$2.11\cot\theta_0<0.43$'], CH,
     ['ok   k: 0.8137 < 0.8200', 'ok   k + R: 2.1092 < 2.1100', 'ok   sqrt(2) R: 1.8233 < 1.8300', 'ok   2.11 cot theta*: 0.4151 < 0.4300',
      'ok   r_{i+1}/r_i, lower bound: 0.4000 < 0.5290', 'upper bound: 1.1750 < 1.1800']),
    ('strip', ['Their ratios are at most $1.26323$'], G1, ['G1: every ratio <= 1.26323', 'house: 6 sides, ratio <= 1.263228', 'G1: edges match; symmetric']),
    ('near', ['The $127$ near cells have ratio at most $1.27273$', '($40$ cells)', '$34$ vertices', r'$67$ \emph{tabulated vertices}', r'at most $12$ ($87$ cells)', r'12^2-12\cdot12+12^2=144'], G1,
     ['centre at distance exactly 12 (a near cell): (12, 12)', '127 cells (40 with a tabulated vertex), 34 table rows, 67 tabulated vertices, every ratio <= 1.27273']),
    ('far', ['the far cells at most $1.28037$', r'$\eta\le0.00752$'], G1, ['house: eta <= 0.00752, ratio <= 1.28037', 'G2, far cells: every ratio <= 1.28037']),
    ('feet', [r'$9.2823\ldots^\circ<10^\circ$', r'P(7.5)=6.812\ldots', r'\approx(-0.21686,-0.29849)'], G1,
     ['corner vertex (-0.216864, -0.298488); 3 tabulated feet on the line of wall 1; first feet at 1.609424, 3.445516, 5.142722, 6.812596; fold 9.2823 deg']),
    ('cone', ['<1.10992$', 'at most $1.16182$', 'at most $1.25336$'], G1,
     ['regular heptagon: ratio <= 1.10992', 'its neighbours: ratio <= 1.16182', 'ratio <= 1.25336']),
    ('all', [r'$1.28037<1.2886<\gs$'], G1, ['all gadgets: every ratio <= 1.28037', 'ALL OK']),
    ('second', ['The largest value belongs to the cell $(7,4)$', '$59$ edges'], G2,
     ['G1 maximum ≤ 1.263228', 'G2 far cells, maximum ≤ 1.280364', 'G3 far cells ≤ 1.25328', '|a+b*omega|^2: [((12, 12), 144)]', 'G2 near cells 127 (with a tabulated vertex: 40 ) maximum ≤ 1.272721 (7, 4)',
      'outer boundary: 59 points, possible crossings 0 difference of areas 0.0', 'bend (degrees) 9.2823', 'ALL OK']),
    ('broken', ['both checkers reject damaged certificates'], BR, ['unchanged: accepted', 'ALL AS EXPECTED']),
    ('chain-test', ['$n=96$, $970$ and $9709$', '$10^{-10.4}$, $10^{-106.3}$ and $10^{-1064.7}$'], CH,
     ['n = 96,', 'about 10^-10.4', 'n = 970,', 'about 10^-106.3', 'n = 9709,', 'about 10^-1064.7', 'ALL OK']),
    ('prior', ['$1.298322$, $1.296046$,', '$1.295864$ and $1.295516$'], 'prior/output.txt',
     ['OK pieces=92 vertices=185 gamma=649161/500000=1.298322', 'OK pieces=100 vertices=201 gamma=648023/500000=1.296046',
      'OK pieces=121 vertices=240 gamma=161983/125000=1.295864', 'OK pieces=121 vertices=240 gamma=323879/250000=1.295516']),
]
AX = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
ROWS.append(('lean', ['are formalized in Lean~4', 'is not formalized'], 'lean/results/axioms.txt',
    ["'RoundLean." + t + AX for t in ('exists_partition_1169', 'exists_partition_92', 'exists_partition_68', 'lower_bound', 'gammaStar_mem', 'existsUnique_thetaStar')]))
for n, v, g in ((1169, 2324, 1289093509), (92, 185, 1295724179), (68, 137, 1299329217)):
    s = f'OK pieces={n} vertices={v} gamma={g}/1000000000'
    ROWS.append((f'lean-{n}', [], f'lean/RoundLean/Main{n}.lean', [f'theorem exists_partition_{n} : ∃ P : Fin {n} → Set ℂ,', f'aspect (P i) ≤ {g} / 10 ^ 9 :=']))
    for k in ('first', 'second'): ROWS.append((f'partition-{n}', [f'{g / 10**9:.9f}', f'${n}$', f'${v}$'], f'partitions/results/{k}_{n}.txt', [s]))
for row, inpaper, f, inoutput in ROWS:
    text = read(f)
    for s in inpaper:
        if s not in TEX: fail(row, 'in the paper:', repr(s))
    for s in inoutput:
        if s not in text: fail(row, f, repr(s))
if read(BR).count(': rejected') != 51: fail('broken', '51 rejections')
if '4.1\\cdot10^{-4}' not in TEX or not 0 < F(1289093509, 10**9) - F(12886844618, 10**10) < F(41, 10**5): fail('distance to gamma*')

# Table 1 and Table 2 of the paper against the certificate
cert = json.loads(read('gadget/gadget_cert.json')); NUM = r'\$(-?[\d.]+)\$'
def nano(s): return int(F(s) * 10**9)
t1 = {int(k): (nano(x), nano(y)) for k, x, y in re.findall(r'\$v_(\d)\$ & ' + NUM + ' & ' + NUM, TEX)}
names = {1: 'p', 2: 'a', 3: 's_3_0', 4: 't_3_0', 5: 't_3_1', 6: 't_4_0', 7: 's_4_0', 8: 's_4_1'}
want = {k: tuple(map(int, cert['G1'][n])) for k, n in names.items()}
want[8] = (want[8][0] - 2 * 10**9, want[8][1])          # given in the certificate one period (2) further to the right
if t1 != want: fail('Table 1')
def name(s):
    s = s.strip()
    m = re.fullmatch(r'\((\d+),(\d+)\)', s)
    if m: return f"('c', {m[1]}, {m[2]})"
    m = re.fullmatch(r'H\^\{(\d+)\}_\{(\d+)\}', s)
    return f"('H', {m[1]}, {m[2]})" if m else "'" + s.replace('_', '') + "'"
def key(label): return frozenset(name(x) for x in re.split(r', (?![^(]*\))', label))
t2 = {key(l): (nano(x), nano(y)) for l, x, y in re.findall(r'\$([^$&]+)\$ & ' + NUM + ' & ' + NUM, TEX) if not l.startswith('v_')}
b = re.search(r'\$(W_1, W_2, K)\$ & \\multicolumn\{2\}\{c\}\{\$(-[\d.]+)\\,e\^\{54', TEX); t2[key(b[1])] = nano(b[2])
want = {frozenset(v['k']): int(v['t']) if v['kind'] == 'bis' else tuple(map(int, v['x'])) for v in cert['G2']}
if len(t2) != 34 or t2 != want: fail('Table 2')

print('ALL NUMBERS FOUND' if not bad else f'{bad} PROBLEMS'); sys.exit(1 if bad else 0)
