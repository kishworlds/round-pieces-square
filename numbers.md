# Which program gives which number of the paper

`python3 numbers_check.py` (standard library only) looks up every number below both in the TeX source of the paper and in
the saved output, compares Table 1 and Table 3 with the certificate entry by entry, looks up the Lean names of Table 2 and Section 10 in the files of `lean/`, and prints `ALL NUMBERS FOUND`. The
row names are those in `numbers_check.py`. `make check` runs every command below except the row `prior` and compares the
outputs with the saved ones.

## Theorem 1

| row | number in the paper | program (command) | saved output | target |
|---|---|---|---|---|
| gamma | γ\* = 1.2886844618…, tan(θ\*/2) = 0.822475043…, θ\* = 78.8728…°; 1.2886 < γ\* < 1.2887 (Sections 1, 2) | `python3 gadget/check_chain.py` | `gadget/results/check_chain.txt` | `chain` |
| two-points | 0.8224 < tan(θ\*/2) < 0.82248, and the bounds for γ\* that follow from the values of (1 + tan(θ/2))/√2 at these two points (Section 2) | same | same | `chain` |
| one-angle | ratio > 1.2887 if tan(θ/2) < 0.8196 (proof of Theorem 1(i)) | same | same | `chain` |
| weights | ½ < Y < 1 and λ₂ > 0 (Lemma 5) | same | same | `chain` |
| valley | 1.626, 0.81 < tan 40°, 1.3764 > tan 54°, 108.62…° (beginning of Section 3, Lemma 7) | same | same | `chain` |
| one-step | R < 1.2892; 2.479, 0.2303, 0.7738, 0.989, 1.941, 6.5 (Lemma 8); 0.1776 and n ≥ 2.4/ε (Construction) | same | same | `chain` |
| one-piece | (1 + √2)/2 < γ\*, 1.436…, 1.333 (Lemma 10) | same | same | `chain` |
| sizes | 1.82, 0.591…, 0.82, 2.11, 1.27, 2.21, L > 3 (Lemma 11) | same | same | `chain` |
| region | 16.8°, 0.289, 0.69, 0.8 (Lemma 12) | same | same | `chain` |
| patterns | 3, 1.1, 9.1, 4.91, 3.8904, 4.6, 4.9, 6, and the names of the vertices (Lemma 29); positions from `gadget/gadget_cert.json` | same | same | `chain` |
| mesh | 200, 43, 90 (Lemma 30, Proposition 31) | same | same | `chain` |
| strip | 1.26323 (Lemma 13) | `python3 gadget/check_gadget.py` | `gadget/results/check_gadget.txt` | `gadget1` |
| near | 127 near cells, the cell (12,12) with centre at distance exactly 12, 40 with a tabulated vertex, 34 rows, 67 tabulated vertices, 1.27273 (Lemma 15) | same | same | `gadget1` |
| far | 1.28037, η ≤ 0.00752 (Lemma 15) | same | same | `gadget1` |
| feet | the feet, the corner vertex, the bend 9.2823…° (Lemma 15) | same | same | `gadget1` |
| cone | 1.10992, 1.16182, 1.25336 (Lemma 16) | same | same | `gadget1` |
| all | every gadget cell has ratio at most 1.28037 < 1.2886 | same | same | `gadget1` |
| second | the same bounds from the second program; the cell (7,4); 59 outer edges, no overlap of the near cells | `python3 gadget/check_gadget_second.py` | `gadget/results/check_gadget_second.txt` | `gadget2` |
| broken | both programs reject damaged certificates (21 each), and copies of the programs with one step damaged fail (9); 51 rejections in all | `python3 gadget/test_broken.py` | `gadget/results/test_broken.txt` | `broken` |
| Table 1, Table 3 | coordinates of the gadgets | compared by `numbers_check.py` | `gadget/gadget_cert.json` | `numbers` |
| chain-test | n = 240, 2400, 24000 and the inradii 10^−36.4, 10^−363.5, 10^−3634.3 (Remark 40; a numerical test, not used in the proof) | `python3 gadget/check_chain.py` | `gadget/results/check_chain.txt` | `chain` |

In `check_chain.txt`, `ok` marks an inequality checked with exact fractions; square roots and tangents are replaced by
rational bounds on the correct side, and the decimals printed are rounded in the unfavourable direction. The lines after
`numerical test` are computed in double precision and are not used in the proof. In the two gadget programs floating point
only proposes circles and approximate roots, which are then verified, and is used for printing. All programs were written
by the same AI system.

## Theorem 2

| row | number in the paper | program (command) | saved output | target |
|---|---|---|---|---|
| partition-1169 | 1169 pieces, 2324 vertices, 1.289093509 | `python3 partitions/check_first.py partitions/cert_1169.json`, `node partitions/check_second.js partitions/cert_1169.json` | `partitions/results/first_1169.txt`, `second_1169.txt` | `part1169` |
| partition-92 | 92 pieces, 185 vertices, 1.295724179 | the same with `cert_92.json` | `first_92.txt`, `second_92.txt` | `part92` |
| partition-68 | 68 pieces, 137 vertices, 1.299329217 | the same with `cert_68.json` | `first_68.txt`, `second_68.txt` | `part68` |

## Lean

| row | number or name in the paper | saved output |
|---|---|---|
| lean | Theorem 1 and Theorem 2 are proved in Lean with the three standard axioms (Section 10) | `lean/results/axioms.txt`, made by `make lean` |
| nanoda | 62019 declarations for `main` (Section 10) | `lean/results/nanoda_main.txt`, made by `lean/nanoda.sh` |
| comparator | six kernels accept the proof of the statement in `lean/Challenge.lean` (Section 10) | `lean/results/comparator.txt` |
| Table 2 | the names of the theorems and their files | looked up in `lean/RoundLean/` by `numbers_check.py` |

The bounds of the three partitions, 1.2886 < γ\* < 1.2887 and 1.28868 < γ\* < 1.28869 are proved in Lean, too. `make lean-data`
compares the data in the Lean files with the certificates of the partitions and of the gadgets. `numbers_check.py` reads the saved outputs; it does not run Lean.

## Numbers of other authors

| number | source |
|---|---|
| 1.28868; 1.29950 with 92 pieces; 1.28898 and 78.9° for the boundary alone | M. Damian, J. O'Rourke, [arXiv:cs/0304023v2](https://arxiv.org/abs/cs/0304023v2), Theorem 12, Figure 16, and Section 5.3 with Figures 20 and 21. Not recomputed here. |
| (row `prior`) 1.298322 with 92 pieces, 1.296046 with 100, 1.295864 and 1.295516 with 121 | A. Kriebel, [AlecKriebel/Math, draft pull request 1325](https://github.com/AlecKriebel/Math/pull/1325), October 13, 2026, commit `b7e471a5`. The four certificates were converted with `prior/convert.py` and accepted by both checkers of `partitions/`; the output is `prior/output.txt`. The certificates themselves are not copied here. |
| γ\* + 1/(192·25^(N+2)); the cover of the boundary with ratio at most γ\* + ε; 56 and 136 polygons with ratio below 1.28878, 32% of the area, at least 446 pieces | the same pull request. The proofs were read but not verified. |

Our 92 pieces have a smaller ratio than the 92 and the 100 pieces of that pull request and a larger one than its best 121
pieces (1.295516). 68 is the smallest number of pieces for which our search found a ratio below 1.29950; it is not
claimed to be the smallest possible.
