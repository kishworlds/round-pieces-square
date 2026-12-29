# Lean formalization of Theorem 2 and Theorem 1(i)

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) with Mathlib (tag `v4.37.0-rc1`, commit `31ce06e`, fixed in `lake-manifest.json`).

## What is proved

All statements are for the unit square [0,1] × [0,1] and have no hypotheses other than those shown.

**Theorem 2 of the paper** (`RoundLean/Main1169.lean`, `Main92.lean`, `Main68.lean`): the three explicit partitions exist.

```lean
theorem exists_partition_1169 : ∃ P : Fin 1169 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1289093509 / 10 ^ 9
theorem exists_partition_92 : ∃ P : Fin 92 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1295724179 / 10 ^ 9
theorem exists_partition_68 : ∃ P : Fin 68 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1299329217 / 10 ^ 9
```

**Theorem 1(i) of the paper** (`RoundLean/Lower.lean`): every partition into finitely many convex pieces has a piece with
aspect ratio greater than γ\*. The angle θ\* exists and is unique, and 1.2886 < γ\* < 1.2887 (`RoundLean/Gamma.lean`).

```lean
theorem lower_bound {ι : Type*} [Finite ι] {P : ι → Set ℂ} (h : IsConvexPartition P unitSquare) :
    ∃ i, gammaStar < aspect (P i)
theorem existsUnique_thetaStar : ∃! θ, θ ∈ Ioc 0 (π / 2) ∧ (1 + tan (θ / 2)) / √2 = F θ
theorem gammaStar_mem : gammaStar ∈ Ioo (1.2886 : ℝ) 1.2887
```

`RoundLean/Stage2.lean` puts the two together: the infimum over all finite convex partitions of the largest aspect ratio
lies between γ\* and 1.289093509 (`bestRatio_mem`).

## What is not proved

- **Theorem 1(ii), that γ\* can be approached as closely as desired, is not formalized.** This is the part of the paper that
  proves the conjecture of Damian and O'Rourke. It rests on the written proof and on the programs in `gadget/`.
- The Lean statements are for the unit square. A square of another size or position follows by a similarity, which is
  not written in Lean.

## Axioms

`lake build` prints the axioms of the main theorems (`#print axioms` in `Main.lean` and `Stage2.lean`). All of them use only
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, no added
axiom and no `native_decide`. The saved output is `results/axioms.txt`; `results/messages.txt` also has the statements as Lean
prints them.

## What a reader has to check

Lean checks the proofs. It does not check that the definitions say what the paper says. These are all the definitions that
the statements above use, besides those of Mathlib. The plane is `ℂ` with its usual distance.

```lean
-- RoundLean/Defs.lean
def IsConvexPiece (P : Set ℂ) : Prop :=
  (∃ s : Finset ℂ, convexHull ℝ (s : Set ℂ) = P) ∧ (interior P).Nonempty
noncomputable def outRadius (P : Set ℂ) : ℝ := sInf {R | 0 ≤ R ∧ ∃ o, P ⊆ closedBall o R}
noncomputable def inRadius (P : Set ℂ) : ℝ := sSup {r | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ P}
noncomputable def aspect (P : Set ℂ) : ℝ := outRadius P / inRadius P
structure IsConvexPartition {ι : Type*} (P : ι → Set ℂ) (S : Set ℂ) : Prop where
  piece : ∀ i, IsConvexPiece (P i)
  disj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))
  cover : ⋃ i, P i = S
def unitSquare : Set ℂ := {z | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1}

-- RoundLean/Gamma.lean
noncomputable def F (θ : ℝ) : ℝ := 1 / 4 + 1 / sin θ ^ 2
noncomputable def thetaStar : ℝ := existsUnique_thetaStar.choose
noncomputable def gammaStar : ℝ := F thetaStar

-- RoundLean/Stage2.lean (used only in `bestRatio_mem`)
noncomputable def bestRatio : ℝ :=
  sInf {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ γ = ⨆ i, aspect (P i)}
```

Some remarks on them:

- For a convex piece the two radii are really those of a smallest enclosing and a largest inscribed circle, and there is no
  division by zero: the infimum and the supremum are attained (`IsConvexPiece.exists_outer`, `IsConvexPiece.exists_inner`),
  the inner radius is positive (`IsConvexPiece.inRadius_pos`) and the ratio is at least 1 (`IsConvexPiece.one_le_aspect`).
- `IsConvexPartition` does not say that there are finitely many pieces. The theorems do, by `Fin n` or `[Finite ι]`.
- Pieces are sets, so a vertex of one piece may lie in the interior of a side of another, as in the paper.

## How it is proved

| files | content |
|---|---|
| `Defs` | the definitions |
| `Polygon`, `Tiling` | crossing numbers of convex polygons; if the oriented edges cancel, the polygons tile the square |
| `Aspect` | an upper bound for the aspect ratio from one inner and one outer circle |
| `Cert` | a checker for certificates in integer arithmetic, and the proof that it is sound (`cert_sound`) |
| `Data68`, `Data92`, `Data1169` | the certificates, and the evaluation of the checker by the Lean kernel (`decide +kernel`) |
| `Main68`, `Main92`, `Main1169`, `Main` | Theorem 2; the axioms used |
| `Control` | the checker returns `false` for eleven kinds of damaged data |
| `Gamma` | θ\* and γ\* |
| `LowerCore`, `Attain`, `Sides`, `Lower` | the lower bound; Section 2 of the paper with small changes, for example slopes in place of angles |
| `Stage2` | the lower bound and the partition into 1169 pieces together; the axioms used |

The data files are written by `gen/mk_data.py` from `../partitions/cert_*.json`. `python3 gen/mk_data.py --check` (or `make
lean-data` in the root of the repository) compares them with the certificates; this needs no Lean.

## How to build

Install [elan](https://github.com/leanprover/elan), which fetches the right version of Lean. Then, in this directory:

```sh
lake exe cache get    # downloads the compiled Mathlib, several GB
lake build
```

or `make lean` in the root of the repository, which also compares the axioms with `results/axioms.txt`. Do not run `lake
update`; it would change the versions. The warnings about the module system of Mathlib are harmless.

Time and memory: on December 29, 2026 `lake build` took 2 min 11 s on an Apple M5 Pro with 48 GB of memory, with the compiled Mathlib
already in place and nothing else built. The largest process, for `Data1169.lean`, used 5.3 GB of memory. `lakefile.toml` limits
each Lean process to 14 GB; this is only a safeguard against a process that runs out of control. After the build all files
were passed once more through the kernel with `leanchecker`, which comes with Lean; it reported no error.

The Lean code was written by the AI system Claude (Anthropic), like the rest of this repository. License: Apache 2.0.
