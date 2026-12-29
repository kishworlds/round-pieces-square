/-
Theorem 2 of the paper: the partition into 68 pieces.
-/
import RoundLean.Explicit.Data68

namespace RoundLean

/-- The unit square can be partitioned into 68 convex pieces of aspect ratio at most 1.299329217. -/
theorem exists_partition_68 : ∃ P : Fin 68 → Set ℂ,
    IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ 1299329217 / 10 ^ 9 := by
  obtain ⟨P, h1, h2⟩ := cert_sound (by norm_num) C68.ok C68.okB C68.okE C68.len
  exact ⟨P, h1, fun i => (h2 i).trans (by norm_num)⟩

end RoundLean
