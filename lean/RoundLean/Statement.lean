/-
The statement of the main theorem, and all definitions that it needs.  This file imports only Mathlib.

Problem 59 of The Open Problems Project (Damian and O'Rourke): how round can the pieces be, if a square is divided into finitely many
convex polygons?  The aspect ratio of a piece is the radius of the smallest disk that contains it, divided by the radius of the largest
disk that it contains.  `MainStatement` says: the largest aspect ratio of the pieces of a finite partition is always greater
than `γ* = 1.28868…`, and it can be made as close to `γ*` as one likes.

To know what has been proved, read this file and check that `RoundLean.main : MainStatement` (in `Main.lean`) uses no axioms besides the
three standard ones.  The other files contain only proofs, and the definitions that the proofs need.
The plane is `ℂ`, with its usual distance; `z.re` and `z.im` are the coordinates of the point `z`.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace RoundLean

/-! ### 1. Pieces and partitions -/

section partitions
open Metric Set

/-- a convex piece: the convex hull of finitely many points, with non-empty interior; that is, a (closed, filled) convex polygon -/
def IsConvexPiece (P : Set ℂ) : Prop :=
  (∃ s : Finset ℂ, convexHull ℝ (s : Set ℂ) = P) ∧ (interior P).Nonempty

/-- the radius of the smallest disk that contains `P` (for a convex piece the infimum is attained, `radii` in `Complements.lean`) -/
noncomputable def outRadius (P : Set ℂ) : ℝ :=
  sInf {R | 0 ≤ R ∧ ∃ o, P ⊆ closedBall o R}

/-- the radius of the largest disk contained in `P` (for a convex piece the supremum is attained and positive, `radii` in
`Complements.lean`) -/
noncomputable def inRadius (P : Set ℂ) : ℝ :=
  sSup {r | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ P}

/-- the aspect ratio -/
noncomputable def aspect (P : Set ℂ) : ℝ := outRadius P / inRadius P

/-- `P` is a partition of `S` into convex pieces: the interiors of the pieces are pairwise disjoint, and the union of the pieces is `S`.
A vertex of one piece may lie inside a side of another.  The index type `ι` is not assumed to be finite here; in the main statement it
is `Fin n`, so there the number of pieces is finite. -/
structure IsConvexPartition {ι : Type*} (P : ι → Set ℂ) (S : Set ℂ) : Prop where
  piece : ∀ i, IsConvexPiece (P i)
  disj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))
  cover : ⋃ i, P i = S

/-- the unit square `[0,1] × [0,1]` -/
def unitSquare : Set ℂ := {z | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1}

/-- the best possible ratio: the infimum, over all finite convex partitions of the unit square, of the largest aspect ratio of the
pieces -/
noncomputable def bestRatio : ℝ :=
  sInf {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ γ = ⨆ i, aspect (P i)}

end partitions

/-! ### 2. The constant `γ*`

`γ* = F(θ*)`, where `F(θ) = 1/4 + 1/sin² θ` and `θ*` is the only angle in `(0, π/2]` with `(1 + tan (θ*/2)) / √2 = F(θ*)`.
The definition of `θ*` needs a proof that there is exactly one such angle.  This proof is the longest part of the file; Lean has checked it,
and a reader can pass over it.  In numbers `θ* = 78.87…°` and `1.28868 < γ* < 1.28869` (`gammaStar_digits` in `Complements.lean`). -/

section constant
open Set Real

/-- `F(θ) = 1/4 + csc² θ` -/
noncomputable def F (θ : ℝ) : ℝ := 1 / 4 + 1 / sin θ ^ 2

/-- (auxiliary) `F` is strictly decreasing on `(0, π/2]` -/
theorem F_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) : F b < F a := by
  have h1 : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have h2 : sin a < sin b := strictMonoOn_sin ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], hb⟩ hab
  unfold F
  have h3 : sin a ^ 2 < sin b ^ 2 := by nlinarith
  have := one_div_lt_one_div_of_lt (by positivity) h3
  linarith

/-- (auxiliary) the left side of the equation for `θ*` is strictly increasing on `(0, π/2]` -/
theorem lhs_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) :
    (1 + tan (a / 2)) / √2 < (1 + tan (b / 2)) / √2 := by
  have h : tan (a / 2) < tan (b / 2) :=
    tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  have h2 : (0:ℝ) < √2 := by positivity
  exact div_lt_div_of_pos_right (by linarith) h2

/-- **There is exactly one `θ` in `(0, π/2]` with `(1 + tan (θ/2)) / √2 = F θ`.** -/
theorem existsUnique_thetaStar : ∃! θ, θ ∈ Ioc 0 (π / 2) ∧ (1 + tan (θ / 2)) / √2 = F θ := by
  have hpi := pi_pos
  have hs2 : (0:ℝ) < √2 := by positivity
  have hs2' : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs3 : (0:ℝ) < √3 := by positivity
  have hs3' : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcont : ContinuousOn (fun θ => (1 + tan (θ / 2)) / √2 - F θ) (Icc (π / 3) (π / 2)) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.div_const
      apply continuousOn_const.add
      apply continuousOn_tan_Ioo.comp (continuousOn_id.div_const 2)
      intro x hx
      simp only [id_eq, mem_Ioo]
      constructor <;> linarith [hx.1, hx.2]
    · change ContinuousOn (fun θ => 1 / 4 + 1 / sin θ ^ 2) _
      apply continuousOn_const.add
      apply continuousOn_const.div (continuous_sin.continuousOn.pow 2)
      intro x hx
      have : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
      exact pow_ne_zero 2 this.ne'
  have h1 : (1 + tan (π / 3 / 2)) / √2 - F (π / 3) ≤ 0 := by
    have e : π / 3 / 2 = π / 6 := by ring
    unfold F
    rw [e, tan_pi_div_six, sin_pi_div_three, div_pow, hs3']
    have a1 : (1:ℝ) / √3 ≤ 3 / 5 := by rw [div_le_iff₀ hs3]; nlinarith
    have a2 : (1 + 1 / √3) / √2 ≤ 8 / 5 / √2 := div_le_div_of_nonneg_right (by linarith) hs2.le
    have a3 : 8 / 5 / √2 ≤ 1.5 := by rw [div_le_iff₀ hs2]; nlinarith
    norm_num at a2 a3 ⊢
    linarith
  have h2 : 0 ≤ (1 + tan (π / 2 / 2)) / √2 - F (π / 2) := by
    have e : π / 2 / 2 = π / 4 := by ring
    unfold F
    rw [e, tan_pi_div_four, sin_pi_div_two]
    have a1 : 5 / 4 ≤ (1 + 1) / √2 := by rw [le_div_iff₀ hs2]; nlinarith
    norm_num at a1 ⊢
    linarith
  obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc (by linarith : π / 3 ≤ π / 2) hcont ⟨h1, h2⟩
  have hθ0 : 0 < θ := by linarith [hθ.1]
  simp only at h3
  refine ⟨θ, ⟨⟨hθ0, hθ.2⟩, by linarith⟩, ?_⟩
  rintro φ ⟨⟨hφ0, hφ⟩, h4⟩
  rcases lt_trichotomy φ θ with h | h | h
  · linarith [F_strictAnti hφ0 h hθ.2, lhs_strictMono hφ0 h hθ.2]
  · exact h
  · linarith [F_strictAnti hθ0 h hφ, lhs_strictMono hθ0 h hφ]

/-- the angle `θ*` -/
noncomputable def thetaStar : ℝ := existsUnique_thetaStar.choose

/-- the constant `γ*` -/
noncomputable def gammaStar : ℝ := F thetaStar

end constant

/-! ### 3. The statement -/

/-- **The main statement** (Theorem 1 of the paper, for the unit square).
(i) For every partition of the unit square into finitely many convex pieces, the largest aspect ratio of the pieces is greater than `γ*`.
(ii) For every `ε > 0` there is such a partition for which the largest aspect ratio is less than `γ* + ε`.
(iii) So the best possible ratio is exactly `γ*`; by (i) no finite partition attains it.
It is proved in `Main.lean`.  `Complements.lean` has an equivalent form for every square, without `⨆` and without `sInf`. -/
def MainStatement : Prop :=
  (∀ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare → gammaStar < ⨆ i, aspect (P i)) ∧
  (∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ ⨆ i, aspect (P i) < gammaStar + ε) ∧
  bestRatio = gammaStar

end RoundLean
