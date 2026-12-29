/-
The statement that the real axis of a chart at a wall is the wall, with its length.  It is proved in `FlatSurface/WallCoordinate.lean`.
-/
import RoundLean.Assembly.Steps

open Metric Set Filter Topology

namespace RoundLean.Assembly

/-- the real axis of a chart is the wall, with its length -/
def WallCoordStmt : Prop := ∀ (K : ℕ) (p : Par K), Surface.IsParam p → ∀ c : LocalChart p,
  (∀ i : Fin (K + 6 + 1), c.kind = .wedge i → ∀ x : ℝ, 0 < x → x < c.rad →
    OnWall p i (c.χ x) x ∧
    ∃ j < K + 7, (j + 1) % (K + 7) = i ∧
      OnWall p j (c.χ (omega * x)) ((if h : j < K + 6 then Surface.wallLen ⟨j, h⟩ p else wallInf p) - x)) ∧
  (c.kind = .half → ∃ j < K + 7, ∃ s₀ : ℝ, ∀ x : ℝ, |x| < c.rad → OnWall p j (c.χ x) (s₀ + x))

end RoundLean.Assembly
