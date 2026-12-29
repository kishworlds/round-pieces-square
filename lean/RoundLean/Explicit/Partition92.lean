/-
Theorem 2 of the paper: the partition into 92 pieces.
-/
import RoundLean.Explicit.Data92

namespace RoundLean

/-- The unit square can be partitioned into 92 convex pieces of aspect ratio at most 1.295724179. -/
theorem exists_partition_92 : ∃ P : Fin 92 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1295724179 / 10 ^ 9 := by
  obtain ⟨P, h1, h2⟩ := cert_sound (by norm_num) C92.ok C92.okB C92.okE C92.len
  exact ⟨P, h1, fun i => (h2 i).trans (by norm_num)⟩

end RoundLean
