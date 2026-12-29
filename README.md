# The optimal aspect ratio of convex partitions of a square

This repository contains the programs, the certificates, their outputs and the paper for the following result.

> The aspect ratio of a convex polygon is the radius of its smallest enclosing circle divided by the radius of its largest
> inscribed circle. Over all partitions of a square into finitely many convex polygons, **the infimum of the largest
> aspect ratio of a piece is γ\* = 1.2886844618…, and it is not attained.**

Here γ\* is the common value of (1 + tan(θ/2))/√2 and 1/4 + 1/sin²θ at the angle θ\* = 78.8728…° where they are equal.
That every partition has a ratio greater than γ\* is a theorem of M. Damian and J. O'Rourke
([arXiv:cs/0304023v2](https://arxiv.org/abs/cs/0304023v2)). They conjectured that γ\* can be approached as closely as
desired (Conjecture 2 of their paper); this is what the paper proves. It also gives explicit partitions:

| pieces | largest ratio at most | certificate |
|---|---|---|
| 1169 | 1.289093509 | `partitions/cert_1169.json` |
| 92 | 1.295724179 | `partitions/cert_92.json` |
| 68 | 1.299329217 | `partitions/cert_68.json` |

- Author: Kish.
- Hexagon record: [hexagon:2612.06099v1](https://hexagonmath.org/2612.06099v1)
- Paper: [`paper/optimal-aspect-ratio-square.pdf`](paper/optimal-aspect-ratio-square.pdf) (TeX source:
  [`paper/optimal-aspect-ratio-square.tex`](paper/optimal-aspect-ratio-square.tex))
- Which program gives which number of the paper: [`numbers.md`](numbers.md)

## Earlier work

- The question is [Problem 59 of The Open Problems Project](https://topp.openproblem.net/p59), listed as open on
  December 23, 2026 and as solved, with reference to the first version of this paper, on December 29, 2026.
- Damian and O'Rourke (2003): the lower bound γ\*, and a partition into 92 pieces with ratio 1.29950. In Section 5.3
  (Figures 20 and 21) they also show pieces with ratio 1.28898 that cover the boundary of the square, with base angles
  that increase slowly to 90°, and explain that in this way γ\* can be approached for the boundary alone.
- A. Kriebel, [AlecKriebel/Math, draft pull request 1325](https://github.com/AlecKriebel/Math/pull/1325), October 13, 2026
  (AI-assisted, not reviewed by human referees, problem marked as unresolved). Among other things: partitions into 92, 100, 121 and 121 pieces
  with ratios below 1.298322, 1.296046, 1.295864 and 1.295516; a proof of the lower bound without assumptions on tangency,
  with a quantitative form for at most N pieces; a proof that finitely many convex polygons with ratios at most
  γ\* + ε can cover the boundary of the square, with the interior left open; and an explicit cover of the boundary by 56
  polygons with ratios below 1.28878, extended inwards to 136 polygons that cover about 32% of the area. Our two checkers accept the four partition
  certificates (`prior/output.txt`). We have read the proofs of the other statements but have not verified them.

The lower-bound proof and the chain of boundary pieces in our paper overlap with that draft. We learned of the draft after
our proof was complete, but these parts are not the first of their kind, and the idea of the chain is already in the paper
of Damian and O'Rourke. New here are the
filling of the interior, which proves the conjecture, and the partition into 1169 pieces. Our 92 pieces have a smaller ratio than
the 92 and the 100 pieces above, and a larger one than the 121 pieces with 1.295516. 68 is the smallest number of pieces
for which our search found a ratio below 1.29950; we do not claim that it is the smallest possible.

## How this was made

The construction, the proofs, the programs and most of the paper text were produced by the AI system Claude (Anthropic),
working under the author's direction. A draft of the proof was checked by two separate AI review passes, one of which
wrote its own program for the gadgets (`gadget/check_gadget_second.py`) before reading the first one. A third AI
review pass checked the first version of the paper, a fourth one the changes made since the version of December 23, 2026,
and a fifth one the corrections that answer the fourth; after it only a few words were changed. All programs
in this repository were written by the same AI system, so the agreement of two of them is not an independent confirmation.
The proofs have not been checked by a human expert.

## What the result rests on

- The proof in the paper is an ordinary written proof. There is no formalization in a proof assistant.
- It uses a finite computation: the 127 cells of the corner gadget near the corner and a few other polygons are strictly
  convex and have ratio at most 1.28037 < γ\*. Two programs check this, one with exact fractions and one with integers and
  explicit error bounds. The inequalities between explicit numbers in Sections 2 and 3 are checked with exact fractions.
  Floating point only proposes circles and approximate roots, which are then verified, and is used for printing and for a
  numerical test that is not part of the proof.
- It uses known theorems on conformal and quasiconformal maps, cited in the paper.
- The explicit partitions do not depend on the proof. Each is a list of rational coordinates, checked by two programs.
- The search programs that found the gadget coordinates and the partitions are not included. Nothing depends on them.

## How to check

Requirements: `make`, Python 3 (standard library only) and Node.js. All commands run from the root of the repository.

```sh
make check
```

It ends with `ALL CHECKS PASSED`, or stops at the first output that differs from the saved one. New outputs go to `out/`;
the saved ones are never changed. On December 29, 2026 it took about 30 seconds with Python 3.15.2 and about 50 seconds with Python 3.9.6 on an
Apple M1 Pro with macOS 14.4.1 and Node.js 25.8.0.

The single checks:

```sh
python3 gadget/check_gadget.py             # the gadgets, first program
python3 gadget/check_gadget_second.py      # the gadgets, second program
python3 gadget/test_broken.py              # both programs reject damaged certificates
python3 gadget/check_chain.py              # the inequalities of Sections 2 and 3, and a numerical test of the chains
python3 partitions/check_first.py partitions/cert_1169.json     # a partition, first program
node partitions/check_second.js partitions/cert_1169.json       # a partition, second program
python3 numbers_check.py                   # the numbers and tables of the paper
```

To repeat the comparison with the four partitions of the draft mentioned above, download its files
`rational_partition_certificate.json`, convert each with `python3 prior/convert.py in.json out.json` and run the two
partition checkers on the result.

## Changes since the version of December 23, 2026

At least one of the two gadget checkers of that version accepted some damaged input, for example a shifted vertex on the side of wall 2 or a vertex
listed twice; the new ones, which were revised together, reject it, and `gadget/test_broken.py` tests this. The certificates are unchanged, and the new
checkers accept all of them. In the paper some arguments are given in more detail; the theorems and the numbers are the same.

## The certificate formats

`gadget/gadget_cert.json` holds coordinates in units of 10⁻⁹. `G1` are the eight points of Table 1 (in the order p = v₁,
a = v₂, …; the last one is given one period further to the right). `G2` are the 34 rows of Table 2: `k` names the three
cells or walls that meet at the vertex (`('H', s, k)` is H^s_k and `('c', a, b)` is (a,b)); `kind` `half` gives a point in the
coordinates of the wedge of angle 108°, and `bis` the coordinate t of the corner vertex t·e^{54°i} on the bisector.

`partitions/cert_*.json`: `gamma` is the claimed bound, `vertices` the rational coordinates in the unit square, and each
piece has the indices `v` of its vertices in counterclockwise order, a circle `in` inside it and a circle `out` around it, each
as [centre x, centre y, radius].

## Layout

```
paper/                    the paper (amsart; compiles on its own with tectonic)
numbers.md                paper number -> program -> saved output
numbers_check.py          compares the numbers and tables of the paper with the saved outputs and the certificates
Makefile                  runs the checks
gadget/                   the gadget certificate, its two checkers, the test of both, the inequalities; results/
partitions/               the three certificates and the two checkers; results/
prior/                    converter for the certificates of the earlier draft, and the output of our checkers on them
```

## License

- Programs, certificates and outputs: Apache License 2.0 ([`LICENSE`](LICENSE)).
- Paper (`paper/optimal-aspect-ratio-square.tex`, `paper/optimal-aspect-ratio-square.pdf`): Creative Commons Attribution
  4.0 International (CC BY 4.0, [`paper/LICENSE`](paper/LICENSE)).

## Citation

```
Kish., The optimal aspect ratio of convex partitions of a square, 2026.
https://github.com/kishworlds/round-pieces-square
```
