/-
The lower bound, Theorem 1(i) of the paper, together with the explicit partition into 1169 pieces, with the axioms used.
Theorem 1(ii), that `bestRatio` is equal to `γ*`, is not formalized.
-/
import RoundLean.Lower
import RoundLean.Main1169

open Set

namespace RoundLean

/-- Every finite convex partition of the unit square has largest aspect ratio greater than `γ*`, and there is one (with
1169 pieces) whose largest aspect ratio is at most 1.289093509. -/
theorem lower_and_upper :
    (∀ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare → gammaStar < ⨆ i, aspect (P i)) ∧
    ∃ P : Fin 1169 → Set ℂ, IsConvexPartition P unitSquare ∧ ⨆ i, aspect (P i) ≤ 1289093509 / 10 ^ 9 := by
  refine ⟨fun n P h => gammaStar_lt_iSup h, ?_⟩
  obtain ⟨P, h1, h2⟩ := exists_partition_1169
  exact ⟨P, h1, ciSup_le h2⟩

/-- the best possible ratio of a finite convex partition of the unit square -/
noncomputable def bestRatio : ℝ :=
  sInf {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ γ = ⨆ i, aspect (P i)}

/-- `γ* ≤ inf ≤ 1.289093509`, where `1.2886 < γ* < 1.2887` -/
theorem bestRatio_mem : bestRatio ∈ Icc gammaStar (1289093509 / 10 ^ 9) := by
  obtain ⟨h1, P, h2, h3⟩ := lower_and_upper
  have hmem : (⨆ i, aspect (P i)) ∈
      {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ γ = ⨆ i, aspect (P i)} :=
    ⟨1169, P, h2, rfl⟩
  have hlow : ∀ γ ∈ {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ γ = ⨆ i, aspect (P i)},
      gammaStar ≤ γ := by
    rintro γ ⟨n, Q, hQ, rfl⟩
    exact (h1 n Q hQ).le
  exact ⟨le_csInf ⟨_, hmem⟩ hlow, (csInf_le ⟨gammaStar, hlow⟩ hmem).trans h3⟩

end RoundLean

#check @RoundLean.existsUnique_thetaStar
#check @RoundLean.gammaStar_mem
#check @RoundLean.lower_bound
#check @RoundLean.lower_and_upper
#check @RoundLean.bestRatio_mem
#print axioms RoundLean.existsUnique_thetaStar
#print axioms RoundLean.gammaStar_mem
#print axioms RoundLean.side_piece
#print axioms RoundLean.corner_piece
#print axioms RoundLean.lower_bound
#print axioms RoundLean.lower_and_upper
#print axioms RoundLean.bestRatio_mem
