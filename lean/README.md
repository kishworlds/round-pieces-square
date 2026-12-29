# Lean formalization of Theorem 1 and Theorem 2

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) with Mathlib (tag `v4.37.0-rc1`, commit `31ce06e`, fixed in `lake-manifest.json`).

## What is proved

**Theorem 1** (Problem 59 of The Open Problems Project). Divide a square into finitely many convex polygons. The aspect ratio of a
polygon is the radius of its smallest enclosing circle divided by the radius of its largest inscribed circle. Then the largest
aspect ratio of the pieces is always greater than γ\* = 1.28868…, and it can be made as close to γ\* as one likes.

```lean
theorem RoundLean.main : MainStatement                                                     -- RoundLean/Main.lean

def MainStatement : Prop :=                                                                -- RoundLean/Statement.lean
  (∀ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare → gammaStar < ⨆ i, aspect (P i)) ∧
  (∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ ⨆ i, aspect (P i) < gammaStar + ε) ∧
  bestRatio = gammaStar
```

**Theorem 2** (`RoundLean/Explicit/`). There are explicit partitions of the unit square into 68, 92 and 1169 pieces:

```lean
theorem exists_partition_68 : ∃ P : Fin 68 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1299329217 / 10 ^ 9
theorem exists_partition_92 : ∃ P : Fin 92 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1295724179 / 10 ^ 9
theorem exists_partition_1169 : ∃ P : Fin 1169 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1289093509 / 10 ^ 9
```

None of these theorems has a hypothesis. They use no axioms besides the three standard ones ([below](#axioms)).

## What a reader has to check

Lean checks the proofs. It does not check that the definitions say what the paper says. **All definitions that the main statement needs
are in the one file [`RoundLean/Statement.lean`](RoundLean/Statement.lean), which imports only Mathlib.** They are `IsConvexPiece`,
`outRadius`, `inRadius`, `aspect`, `IsConvexPartition`, `unitSquare`, `bestRatio`, `F`, `thetaStar`, `gammaStar` and `MainStatement`,
together about 25 lines. The rest of that file is the proof that the angle θ\* in the definition of γ\* exists and is unique. The definitions
in the other files are used only inside the proofs. (The theorems of `Complements.lean` listed below also need the two short definitions
`ratios` and `square` there.)

[`RoundLean/Complements.lean`](RoundLean/Complements.lean) proves some facts that help to judge the definitions:

| theorem | content |
|---|---|
| `radii` | for a convex piece, `outRadius` is a true minimum, `inRadius` is a true maximum, and it is positive; so `aspect` is not a division by zero |
| `no_zero` | there is no partition into 0 pieces, so the value of `⨆` over an empty family plays no role |
| `gammaStar_unique` | γ\* is the only number with γ = (1 + tan(θ/2))/√2 = 1/4 + 1/sin²θ for some θ in (0, π/2] |
| `gammaStar_digits` | 1.28868 < γ\* < 1.28869 |
| `damian_orourke_radius` | 1/4 + 1/sin²θ is the radius R_B in Lemma 14 of Damian and O'Rourke |
| `main_every_square` | Theorem 1 for every square, of any size, position and direction, stated with `IsGreatest` and `IsGLB`, without `⨆` and `sInf` |
| `every_square_iff` | this form is equivalent to `MainStatement` |

Some remarks:

- **Finitely many pieces.** `IsConvexPartition` does not say that the number of pieces is finite. The theorems do, by `Fin n`.
- A piece is the convex hull of finitely many points and has an interior point; that is a convex polygon with its interior.
- Pieces are sets, so a vertex of one piece may lie inside a side of another, as in the paper.

### The statement alone, checked by machine

[`Challenge.lean`](Challenge.lean) contains nothing but the statement of `main`, with `sorry` in place of the proof. It imports only
`Statement.lean`. It is the "challenge" for `lake comparator`, a tool that comes with Lean: it checks that the project really proves
this statement, with these definitions and only the permitted axioms (`comparator.json`). This is the only `sorry` in this directory, and no
other file imports `Challenge.lean`.

```sh
lake comparator                               # Linux, with bubblewrap installed; the project is built in a sandbox
lake comparator --inadvisably-no-sandbox      # other systems; enough if you trust that the code does not attack your computer
```

With the option `--paranoid` the proof is also given to all other kernels that come with this version of Lean. We ran it with this option on
macOS, therefore without the sandbox, and with the project already built. The six kernels (the one of Lean, `leanchecker-paranoid`, `lean4lean`,
`nanoda`, `con-leche`, `con-ron`) accepted the proof, and the run ended with "Your solution is okay!"
([`results/comparator.txt`](results/comparator.txt); 6 minutes, 7 GB of memory). Without the sandbox the tool prints the warning "this run is not trustworthy",
because code that is built outside the sandbox could interfere with the check; a reader who does not want to trust our code should repeat the run on Linux with the sandbox. As a control we gave the tool
a challenge with a different statement of the same name (part (i) alone, with γ\* + 1/1000 in place of γ\*); it reported that the statements do
not match ([`results/comparator_control.txt`](results/comparator_control.txt)).

## Axioms

`RoundLean/Axioms.lean` prints the main results and the axioms that they use; `lake build` shows them. The expected output is saved in
[`results/axioms.txt`](results/axioms.txt) (the axioms) and [`results/messages.txt`](results/messages.txt) (also the statements). Every
theorem there uses only

- `propext` (equivalent propositions are equal),
- `Classical.choice` (the axiom of choice),
- `Quot.sound` (for quotients),

the standard axioms of Lean, which Mathlib uses everywhere. There is no `sorry` (except in `Challenge.lean`, see above), no added axiom and
no `native_decide`: the finite computations (`decide +kernel`) are evaluated by the kernel of Lean, not by compiled code.

## How to build

Install [elan](https://github.com/leanprover/elan), which fetches the right version of Lean. Then, in this directory:

```sh
lake exe cache get    # downloads the compiled Mathlib, several GB
lake build            # builds and checks everything
./check.sh            # optional: builds, compares the axioms with results/axioms.txt, and searches for sorry, axiom, native_decide
```

Do not run `lake update`; it would change the versions.

Time and memory: on December 30, 2026 a build of all files, with the compiled Mathlib already in place, took 10.5 minutes with
`LEAN_NUM_THREADS=2` on an Apple M5 Pro. Other programs were running at the same time. All processes together used at most 7.2 GB of
memory; `lake` itself used 0.6 GB, and the largest single file, `Explicit/Data1169.lean`, 4.9 GB. Without
`LEAN_NUM_THREADS`, Lake compiles as many files at the same time as the computer has processors; this is faster, and needs about 2 GB for each of
them. On a computer with 8 GB of memory use `LEAN_NUM_THREADS=1 lake build`.

`lakefile.toml` has the line `allowNonModules = true`. Do not remove it. The files here do not use the module system of Lean, and without
this line Lake warns about every import of Mathlib and repeats the warnings of a file in all files that import it. With about 30 levels of
imports that log needs more than 16 GB of memory. The line turns the warning off and changes nothing else.

## Check with a second kernel

Lean can export a proof with everything on which it depends, and other programs can check it.
[nanoda](https://github.com/ammkrn/nanoda_lib) is a kernel for Lean written in Rust by another author; it comes with this version of Lean.

```sh
./nanoda.sh           # after lake build; about a minute, 6 GB of memory
```

Result on December 30, 2026: `Checked 62019 declarations with no errors` for `RoundLean.main` alone
([`results/nanoda_main.txt`](results/nanoda_main.txt)). This number includes the declarations of
Mathlib that are used. nanoda was told to stop with an error at any axiom other than the three above.
[`results/nanoda.txt`](results/nanoda.txt) is the output of a second run for all theorems of `Axioms.lean` except `lower_bound`, `upper_bound` and
`bestRatio_mem`, together 62056 declarations; it also shows the main statements and the definitions as nanoda reads them (without the three fields of `IsConvexPartition`).

## Controls

A checker that accepts everything would also accept these data. `RoundLean/Controls/` contains theorems that say that it does not:

| file | content |
|---|---|
| `DamagedPartitions` | the checker of the explicit partitions returns `false` if a vertex is moved by 10⁻¹⁴, an edge is deleted or reversed, a piece is missing or used twice, a piece of the boundary is missing, the pieces are clockwise, the circles are too small or too large, or the bound for the ratio is lowered in its last digit |
| `DamagedGadgets` | the checks of the gadgets return `false` for moved vertices, exchanged vertices, a clockwise cell, a margin that is too large, a wrong root; and the definition of a convex cell excludes polygons that run around twice, pentagrams and straight angles |
| `Examples` | the definitions of the objects in the proof are not empty: a square is a star-shaped polygon (run through twice it is not), there are parameters of a flat surface, each kind of pattern has cells |

They test the checkers. They are not used in the proof of the main theorem.

We also damaged the data files themselves. If one coordinate of one vertex in `Explicit/Data68.lean` is changed by 10⁻¹⁴, that file no longer
compiles. If one coordinate in the table of `Gadgets/Data.lean` is changed by 0.1, `Gadgets/CornerMargin.lean` no longer compiles
([`results/damaged_data.txt`](results/damaged_data.txt)).

## How the proof is organized

`Main.lean` puts the steps together. The definitions of the objects of the proof, and the statements of its steps, are in
`Assembly/Steps.lean`. The numbers in the first column are those of the paper in `../paper/`. All names
are in the namespace `RoundLean`. The statements are not always literally the same as in the paper; Section 10 of the paper lists the
differences.

<!-- table of the paper: begin -->
| paper | Lean | file in `RoundLean/` |
|---|---|---|
| Theorem 1 | `main` | `Main` |
| Theorem 1(i) | `lower_bound` | `LowerBound/LowerBound` |
| Theorem 2 | `exists_partition_1169`, `exists_partition_92`, `exists_partition_68` | `Explicit/Partition1169`, `Explicit/Partition92`, `Explicit/Partition68` |
| (1), 1.2886 < γ\* < 1.2887 | `existsUnique_thetaStar`, `gammaStar_mem` | `Statement`, `LowerBound/Constant` |
| Lemmas 3, 4, 5 | `angle_core`, `corner_piece`, `side_piece` | `LowerBound/Inequalities`, `LowerBound/Sides` |
| Lemmas 6, 7, 8 | `Chain.betaT_spec`, `Chain.tubeStmt` | `BoundaryPieces/Inequalities`, `BoundaryPieces/Ring` |
| Lemma 9 | `Turning.weakPoly` | `Polygon/Turning` |
| Lemmas 10, 11, 12(i) | `Chain.headRing` | `BoundaryPieces/Ring` |
| Lemma 12(ii), (iii) | `Assembly.regionStmt` | `Polygon/StarShaped` |
| Lemma 13 | `strip_ratio`, `strip_matched`, `strip_symmetric` | `Gadgets/StripMargin`, `Gadgets/Strip` |
| Lemma 14 | `distortion`, `robust`, `distortion_antitone` | `Gadgets/Distortion`, `Polygon/Cells`, `Gadgets/Margin` |
| Lemma 15(i), (ii) | `near_ratio`, `corner_ratio`, `CC.corner_matched` | `Gadgets/CornerFar`, `Gadgets/Corner` |
| Lemma 15(iii), (iv) | `corner_feet`, `corner_bend`, `corner_bend_two` | `Gadgets/CornerFeet`, `Gadgets/CornerBendWallTwo` |
| Lemma 16 | `cone_ratio`, `NC.cone_matched` | `Gadgets/Cone` |
| Corollary 17 | `gadget_margin_similar` | `Gadgets/Margin` |
| Lemmas 18, 19 | `Surface.exists_prim`, `Surface.differentiableOn_of_off_line` | `FlatSurface/StripPrimitive`, `FlatSurface/StripGluing` |
| Proposition 20 | `Surface.closing` | `FlatSurface/ClosingRelation` |
| Lemma 21 | `Surface.stepJ0_deriv`, `Surface.stepJ_deriv`, `Surface.wallLen_deriv` | `FlatSurface/Kernel` |
| Proposition 22 | `Surface.kernel` | `FlatSurface/Kernel` |
| Theorem 24 | `Surface.exists_lattice_param` | `FlatSurface/LatticePoint` |
| Riemann mapping theorem for Q | `riemann_starConvex` | `ConformalMap/RiemannMapping` |
| Lemma 25, Proposition 26 | `boundary_reflection`, `Assembly.bdryMapStmt`, `power_form` | `ConformalMap/BoundaryReflection`, `Polygon/StarShaped`, `ConformalMap/BoundaryForm` |
| Lemmas 27, 28 | `Assembly.chartStmt`, `Assembly.alignStmt` | `FlatSurface/ChartExists`, `FlatSurface/Alignment` |
| Lemma 29 | `Assembly.patFacts`, `Assembly.patMatched` | `Mesh/PatternFacts` |
| Lemma 30 | `Assembly.meshView` | `Mesh/CommonCells` |
| Proposition 31, the sum of the edges | `Assembly.mesh_finite`, `Assembly.mesh_matched`, `Assembly.Walls.meshStmt` | `Mesh/Finite`, `Mesh/EdgeMatching`, `Mesh/MeshExists` |
| Lemmas 33, 34 | `K1`, `K2`, `K3`, `bend_gadget_exists` | `Gadgets/BendInequalities`, `Gadgets/Bend` |
| Lemmas 32, 35, Proposition 36 | `Assembly.cellGood` | `CellImages/GoodCells` |
| Lemmas 37, 38 | `Assembly.headsStmt` | `BoundaryPieces/NewHeads` |
| Lemma 39 | `tiling_of_edges_cancel'` | `Polygon/TilingWeak` |
| Theorem 1(ii) from the above | `Assembly.upper_of` | `Assembly/UpperBound` |
<!-- table of the paper: end -->

The directories:

| directory | content |
|---|---|
| `LowerBound` | the constant γ\*; Theorem 1(i): every finite partition has a piece with ratio greater than γ\* |
| `Polygon` | plane geometry: crossing numbers, tilings from cancelling edges, convexity from the directions of the edges, star-shaped polygons |
| `Explicit` | Theorem 2: the checker of the certificates, the data, the three partitions |
| `BoundaryPieces` | the ring of pieces along the boundary of the square, and the small change of the sides that face the interior |
| `Gadgets` | the cells of the mesh in the half plane, at a corner of 120° and at a cone point: finite computations and the distortion lemma |
| `ConformalMap` | the Riemann mapping theorem for the interior region, its boundary values, reflection |
| `FlatSurface` | flat surfaces with a triangular lattice: integrals, their derivatives, lattice points of the parameters, charts |
| `Mesh` | the mesh of the flat surface: patterns, transitions between charts, finiteness, the sum of the edges |
| `CellImages` | the images of the cells of the mesh in the interior region are convex and have ratio less than 1.2886 |
| `Assembly` | definitions and statements of the steps; from them follows Theorem 1(ii) |
| `Controls` | see above |

The main differences from the proof in the paper: slopes and tangents of half angles are used in place of angles; the flat surface is
the closed unit disk, so that ∞ is not a special point; edges are counted along a ray in place of winding numbers.

The data files are written by the programs in `gen/` from the certificates of the repository: `gen/mk_data.py` (`Explicit/Data*.lean`, from
`../partitions/`) and `gen/mk_gadget.py` (`Gadgets/Data.lean`, from `../gadget/`). With `--check` they write nothing and compare the files with
the certificates; this needs only Python. The proof does not depend on these programs: Lean checks the data themselves.

## What is not claimed

- The statement is about partitions into **finitely many** pieces. Nothing is said about infinitely many.
- It is about the square. Damian and O'Rourke solved the problem for the other regular polygons; that is not formalized here.
- The proof of (ii) gives partitions, but no useful bound for the number of pieces that a given ε needs. That the number of pieces has to go to
  infinity as ε → 0 is not stated in Lean.
- The pieces are convex polygons by definition. That a partition into finitely many closed convex sets with interior points automatically
  consists of polygons is easy to see, but not proved here.
- That 68, 92 or 1169 pieces are the least possible numbers for their ratios is not claimed.
- That the definitions of `Statement.lean` say what the paper says can only be checked by reading them. No human mathematician has reviewed the
  Lean code so far.

The Lean code was written by the AI system Claude (Anthropic), like the rest of this repository. License: Apache 2.0.
