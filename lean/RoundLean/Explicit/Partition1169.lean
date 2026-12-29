/-
Theorem 2 of the paper: the partition into 1169 pieces.
-/
import RoundLean.Explicit.Data1169

namespace RoundLean

/-- The unit square can be partitioned into 1169 convex pieces of aspect ratio at most 1.289093509. -/
theorem exists_partition_1169 : ∃ P : Fin 1169 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1289093509 / 10 ^ 9 := by
  obtain ⟨P, h1, h2⟩ := cert_sound (by norm_num) C1169.ok C1169.okB C1169.okE C1169.len
  exact ⟨P, h1, fun i => (h2 i).trans (by norm_num)⟩

end RoundLean
