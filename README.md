# The optimal aspect ratio of convex partitions of a square

This repository contains the programs, the certificates, their outputs, a Lean formalization and the paper for the
following result.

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

**Both results, the theorem on γ\* (Theorem 1 of the paper) and the three explicit partitions (Theorem 2), are formalized in Lean 4**
with Mathlib. The proofs use no axioms besides the three standard ones. The final statement is `RoundLean.main`; it and all
definitions that it needs are in one short file, [`lean/RoundLean/Statement.lean`](lean/RoundLean/Statement.lean). Lean checks the proofs of this statement;
that its definitions say what the paper says has to be checked by reading them. No human expert has checked the written proof.

- Author: Kish.
- Hexagon record of this version: [hexagon:2612.06099v2](https://hexagonmath.org/2612.06099v2); first version:
  [hexagon:2612.06099v1](https://hexagonmath.org/2612.06099v1)
- Paper: [`paper/optimal-aspect-ratio-square.pdf`](paper/optimal-aspect-ratio-square.pdf) (TeX source:
  [`paper/optimal-aspect-ratio-square.tex`](paper/optimal-aspect-ratio-square.tex))
- Which program gives which number of the paper: [`numbers.md`](numbers.md)

## Where to start reading

| question | file |
|---|---|
| What exactly is proved in Lean? | [`lean/RoundLean/Statement.lean`](lean/RoundLean/Statement.lean): the definitions and `MainStatement` |
| What do I have to believe, and how was it checked? | [`lean/README.md`](lean/README.md): axioms, a second kernel, controls, what is not claimed |
| How does the proof go? | the paper: outline in Section 1, details in Sections 2-8 |
| Which Lean theorem belongs to which lemma? | Table 2 of the paper, or the table in [`lean/README.md`](lean/README.md) |
| The three explicit partitions | `partitions/cert_*.json`, with two checkers in `partitions/` |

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

The lower-bound proof and the idea of the chain of boundary pieces in our paper overlap with that draft. We learned of the draft after
our proof was complete, but these parts are not the first of their kind, and the idea of the chain is already in the paper
of Damian and O'Rourke. New here are the
filling of the interior, which proves the conjecture, and the partition into 1169 pieces. Our 92 pieces have a smaller ratio than
the 92 and the 100 pieces above, and a larger one than the 121 pieces with 1.295516. 68 is the smallest number of pieces
for which our search found a ratio below 1.29950; we do not claim that it is the smallest possible.

## How this was made

The construction, the proofs, the programs, the Lean code and most of the paper text were produced by the AI system Claude (Anthropic),
working under the author's direction. All programs in this repository were written by the same AI system, so the agreement of two
of them is not an independent confirmation. The Lean proofs were checked by the kernel of Lean, and the main theorem
also by `nanoda`, a kernel for Lean by another author.

The first version of the paper (December 23, 2026) and the changes to it were read by several review passes of the same AI system. For
the present version Sections 3 and 5-8 were rewritten. Two separate AI passes read the new text, each one half of it, and read the
corrections that answer them; after that a few sentences and the description of the formalization in Section 10 were changed. Another AI pass
compared the final Lean statement and its definitions with the problem as Damian and O'Rourke and The Open Problems Project state it.

Erik Demaine independently checked the three partition certificates of Theorem 2, which are unchanged, and shared the notes of a review, by
another AI system (GPT-6.3 Astra), of Theorem 1 and of the checkers of the gadgets and the chain in the first version. That review does not cover
the rewritten sections or the Lean code. The stricter gadget checkers follow these notes.

The proofs have not been checked by a human expert, and no human mathematician has reviewed the Lean code.

## What the result rests on

- **In Lean.** Theorem 1 (`RoundLean.main`) and Theorem 2 are proved for the unit square, without hypotheses and with no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`. Theorem 1 is also proved for squares of any size, position and direction (`main_every_square`). What remains for the reader is to
  trust Lean and Mathlib, and to check that the definitions in `Statement.lean` say what the paper says; Lean cannot check this. The finite computations (gadgets, certificates) are
  part of the Lean proof and are evaluated by the Lean kernel, so for these statements the programs in `gadget/` and `partitions/` are not needed.
- **On paper.** The written proof has the same structure, but differs from the Lean proof in some places, which Section 10 of the paper lists.
  It uses known theorems, among them the Riemann mapping theorem, and a finite computation: the 127 cells of the corner gadget near the corner and a few other polygons are strictly
  convex and have ratio at most 1.27273, and with a distortion estimate (Lemma 14) all cells of the gadgets have ratio at most 1.28037 < γ\*. Two programs check this, one with exact fractions and one with integers and
  explicit error bounds. The inequalities between explicit numbers in Sections 2, 3 and 7 are checked with exact fractions by a third program.
  Floating point only proposes circles and approximate roots, which are then verified, and is used for printing and for a
  numerical test that is not part of the proof.
- The explicit partitions do not depend on the proof of Theorem 1. Each is a list of rational coordinates, checked by two programs and in Lean.
- The statement is about partitions into finitely many pieces. The proof gives no useful bound for the number of pieces that a given ratio needs.
- The search programs that found the gadget coordinates and the partitions are not included. Nothing depends on them.

## How to check

Requirements: `make`, Python 3 (standard library only) and Node.js. All commands run from the root of the repository.

```sh
make check
```

It ends with `ALL CHECKS PASSED`, or stops at the first output that differs from the saved one. New outputs go to `out/`;
the saved ones are never changed. It does not run Lean; it only compares the data in the Lean files with the certificates. On December 30, 2026 it took about 32 seconds with Python 3.15.2 and about 50 seconds with Python 3.9.6 on an
Apple M1 Pro with macOS 14.4.1 and Node.js 25.8.0.

The single checks:

```sh
python3 gadget/check_gadget.py             # the gadgets, first program
python3 gadget/check_gadget_second.py      # the gadgets, second program
python3 gadget/test_broken.py              # both programs reject damaged certificates
python3 gadget/check_chain.py              # the inequalities of Sections 2, 3 and 7, and a numerical test of the chains
python3 partitions/check_first.py partitions/cert_1169.json     # a partition, first program
node partitions/check_second.js partitions/cert_1169.json       # a partition, second program
python3 numbers_check.py                   # the numbers and tables of the paper, and the names of the Lean theorems in it
python3 lean/gen/mk_data.py --check        # the data in the Lean files against the certificates of the partitions
python3 lean/gen/mk_gadget.py --check      # the same for the gadgets
```

To repeat the comparison with the four partitions of the draft mentioned above, download its files
`rational_partition_certificate.json`, convert each with `python3 prior/convert.py in.json out.json` and run the two
partition checkers on the result.

## The Lean formalization

The directory [`lean/`](lean/) is a Lean 4 project with Mathlib. [`lean/README.md`](lean/README.md) gives the statements, the
definitions that a reader has to check, the axioms, and the time and memory needed. It is not part of `make check`. With
[elan](https://github.com/leanprover/elan) installed,

```sh
make lean
```

downloads the compiled Mathlib (several GB), builds the project, compares the axioms used with the saved list and searches the sources for `sorry`. The build itself
took 10.5 minutes with two threads on an Apple M5 Pro and needed 7 GB of memory; on a computer with 8 GB use `LEAN_NUM_THREADS=1 make lean`.

In the check with `nanoda`, for `RoundLean.main` alone, with everything on which it depends, there were
62019 declarations ([`lean/results/nanoda_main.txt`](lean/results/nanoda_main.txt)); for the main theorem, Theorem 2 and the complements together, 62056
([`lean/results/nanoda.txt`](lean/results/nanoda.txt)). The file `lean/Challenge.lean` contains the statement alone with an intended `sorry`; it is the input for `lake
comparator`, which checks that the project proves exactly this statement, and it is not used by any other file. We ran the comparator without its sandbox; see [`lean/README.md`](lean/README.md).

## Changes since the version of December 29, 2026

- **Theorem 1(ii), that γ\* can be approached, is now formalized in Lean**, and with it the whole of Theorem 1. The earlier version had only Theorem 1(i) and
  Theorem 2. The files in `lean/` have new names, and `lean/README.md` is new.
- In the paper the proof of Theorem 1(ii) is rewritten along the lines of the Lean proof. The boundary pieces now have polygonal inner sides (Section 3),
  so the region in the interior is a polygon. The Riemann mapping theorem and reflection are sufficient for it (Section 6), and the theorems on quasiconformal
  maps that the earlier version cited are no longer used. The flat surface is found with the inverse function theorem (Section 5), and the mesh is
  described by local charts (Section 7). Section 10 on the formalization is new.
- The gadgets, the certificates, the two gadget checkers and the theorems are the same. The constants of the chain in Section 3 are new.
- `gadget/check_chain.py` checks the inequalities of the new Sections 3 and 7. `numbers_check.py` also looks up the Lean names given in the paper.

Changes in the version of December 29, 2026 against the first one of December 23:

- Theorem 1(i) and Theorem 2 were formalized in Lean.
- In Section 2 the bounds 1.2886 < γ\* < 1.2887 were said to follow from the values at tan(θ/2) = 0.8224 and 0.8225. The second point
  gives only γ\* < 1.28871; it was replaced by 0.82248. The bounds themselves were right. This was found during the formalization.
- The checkers of the gadgets became stricter.
  At least one of the two gadget checkers of the first version accepted some damaged input, for example a shifted vertex on the side of wall 2 or a vertex
  listed twice; the new ones, which were revised together, reject it, and `gadget/test_broken.py` tests this. The certificates are unchanged.

## The certificate formats

`gadget/gadget_cert.json` holds coordinates in units of 10⁻⁹. `G1` are the eight points of Table 1 (in the order p = v₁,
a = v₂, …; the last one is given one period further to the right). `G2` are the 34 rows of Table 3: `k` names the three
cells or walls that meet at the vertex (`('H', s, k)` is H^s_k and `('c', a, b)` is (a,b)); `kind` `half` gives a point in the
coordinates of the wedge of angle 108°, and `bis` the coordinate t of the corner vertex t·e^{54°i} on the bisector.

`partitions/cert_*.json`: `gamma` is the claimed bound, `vertices` the rational coordinates in the unit square, and each
piece has the indices `v` of its vertices in counterclockwise order, a circle `in` inside it and a circle `out` around it, each
as [centre x, centre y, radius].

## Layout

```
paper/                    the paper (amsart; compiles on its own with tectonic)
numbers.md                paper number -> program -> saved output
numbers_check.py          compares the numbers and tables of the paper with the saved outputs, the certificates and the Lean files
Makefile                  runs the checks
gadget/                   the gadget certificate, its two checkers, the test of both, the inequalities; results/
partitions/               the three certificates and the two checkers; results/
lean/                     the Lean formalization of Theorem 1 and Theorem 2; gen/ (makes the data files), results/
prior/                    converter for the certificates of the earlier draft, and the output of our checkers on them
```

## License

- Programs, certificates, outputs and Lean code: Apache License 2.0 ([`LICENSE`](LICENSE)).
- Paper (`paper/optimal-aspect-ratio-square.tex`, `paper/optimal-aspect-ratio-square.pdf`): Creative Commons Attribution
  4.0 International (CC BY 4.0, [`paper/LICENSE`](paper/LICENSE)).

## Citation

```
Kish., The optimal aspect ratio of convex partitions of a square, 2026.
https://github.com/kishworlds/round-pieces-square
```
