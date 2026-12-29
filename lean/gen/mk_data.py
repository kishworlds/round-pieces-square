#!/usr/bin/env python3
"""Writes the data files RoundLean/Explicit/Data<N>.lean from the certificates ../partitions/cert_<N>.json (N = 68, 92, 1169).
python3 gen/mk_data.py N          write RoundLean/Explicit/Data<N>.lean
python3 gen/mk_data.py --check    write nothing; compare the three files with the certificates
A point (x, y) becomes the single number X*2^47 + Y, where X = 10^14 x and Y = 10^14 y are integers. The pieces are
split into lists of 100. Python 3 standard library only.
The certificates are looked for in ../partitions (next to lean/); another place: BUNDLE=<dir> python3 gen/mk_data.py ..."""
import json, os, sys
from fractions import Fraction as F
H = os.path.dirname(os.path.abspath(__file__)); BUNDLE = os.environ.get("BUNDLE", f"{H}/../..")
CH = 100; U = 10**14; K = 2**47
def data(N):
    """the text of RoundLean/Explicit/Data<N>.lean"""
    d = json.load(open(f"{BUNDLE}/partitions/cert_{N}.json"))
    def I(t):
        z = F(t) * U; assert z.denominator == 1 and 0 <= z < K; return int(z)
    def P(x, y): return I(x) * K + I(y)
    V = [P(*v) for v in d["vertices"]]
    g = F(d["gamma"]); D = 10**9; G = g * D; assert G.denominator == 1; G = int(G)
    ps = d["pieces"]; assert len(ps) == int(N)
    rows = [f"⟨[{', '.join(str(V[i]) for i in p['v'])}],\n    {P(*p['in'][:2])}, {I(p['in'][2])}, {P(*p['out'][:2])}, {I(p['out'][2])}⟩" for p in ps]
    E = [(p["v"][i], p["v"][(i+1) % len(p["v"])]) for p in ps for i in range(len(p["v"]))]
    S = set(E); assert len(S) == len(E)
    B = [e for e in E if (e[1], e[0]) not in S]
    X = lambda i: V[i] // K
    Y = lambda i: V[i] % K
    def chain(side, start):
        nx = {a: b for a, b in side}; c = [start]
        while c[-1] in nx: c.append(nx[c[-1]])
        assert len(c) == len(side) + 1; return [V[i] for i in c]
    right = [e for e in B if X(e[0]) == X(e[1]) == U]; left = [e for e in B if X(e[0]) == X(e[1]) == 0]
    hor = [e for e in B if Y(e[0]) == Y(e[1])]; assert len(right) + len(left) + len(hor) == len(B)
    R = chain(right, [e[0] for e in right if Y(e[0]) == 0][0]); L = chain(left, [e[0] for e in left if Y(e[0]) == U][0])
    ns = f"C{N}"; o = []
    o.append(f"/-\nThe certificate of the partition into {N} pieces, written by gen/mk_data.py from cert_{N}.json, and its evaluation by the kernel.\n-/\nimport RoundLean.Explicit.Checker\n\nnamespace RoundLean.{ns}\n")
    chunks = [rows[i:i+CH] for i in range(0, len(rows), CH)]
    for k, c in enumerate(chunks):
        o.append(f"def ps{k} : List Piece := [\n  " + ",\n  ".join(c) + "]\n")
    o.append("def bd : Bdry :=\n  ⟨" + f"{R[0]}, [{', '.join(map(str, R[1:]))}],\n   {L[0]}, [{', '.join(map(str, L[1:]))}],\n   [" + ",\n    ".join(f"({V[a]}, {V[b]})" for a, b in hor) + "]⟩\n")
    o.append("def ps : List Piece := " + " ++ (".join(f"ps{k}" for k in range(len(chunks))) + ")" * (len(chunks) - 1) + "\n")
    for k in range(len(chunks)):
        o.append(f"theorem ok{k} : ps{k}.all (checkPiece {G} {D}) = true := by decide +kernel\n")
    st = f"theorem ok : ps.all (checkPiece {G} {D}) = true := "
    if len(chunks) == 1: o.append(st + "ok0\n")
    else: o.append(st + "by\n  unfold ps\n  simp only [List.all_append, Bool.and_eq_true]\n  exact ⟨" + ", ".join(f"ok{k}" for k in range(len(chunks))) + "⟩\n")
    o.append("theorem okB : checkBd bd = true := by decide +kernel\n")
    o.append("theorem okE : checkEdges (allEdges ps) bd = true := by decide +kernel\n")
    o.append(f"theorem len : ps.length = {N} := by decide +kernel\n")
    o.append(f"end RoundLean.{ns}\n")
    return "\n".join(o).rstrip() + "\n"

def path(N): return f"{H}/../RoundLean/Explicit/Data{N}.lean"
if len(sys.argv) != 2 or sys.argv[1] not in ("--check", "68", "92", "1169"): sys.exit(__doc__)
if sys.argv[1] != "--check":
    with open(path(sys.argv[1]), "w", encoding="utf-8") as f: f.write(data(sys.argv[1]))
else:
    for N in ("68", "92", "1169"):
        with open(path(N), encoding="utf-8") as f:
            if f.read() != data(N): sys.exit(f"Data{N}.lean differs from cert_{N}.json")
        print(f"Data{N}.lean agrees with cert_{N}.json")
