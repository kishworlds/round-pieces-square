/-
Convex polygons as periodic sequences of vertices: the signed area `cross`, the structure `ConvPoly`, and the polygon `hull` as a
set.  These are tools for the proofs; the statement of the main theorem does not use them.  The plane is `ℂ`.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology
import RoundLean.Statement

open Metric Set

namespace RoundLean

/-- twice the signed area of the triangle `a b c`; positive iff `c` is to the left of `a → b` -/
def cross (a b c : ℂ) : ℝ := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- a closed strictly convex counterclockwise polygon, as an `n`-periodic sequence of vertices:
every vertex is on the left (or on the line) of every edge, and three consecutive vertices turn left -/
structure ConvPoly (n : ℕ) (v : ℕ → ℂ) : Prop where
  pos : 0 < n
  per : ∀ k, v (k + n) = v k
  nonneg : ∀ i j, 0 ≤ cross (v i) (v (i + 1)) (v j)
  strict : ∀ i, 0 < cross (v i) (v (i + 1)) (v (i + 2))

/-- the polygon as a set -/
noncomputable def hull (v : ℕ → ℂ) : Set ℂ := convexHull ℝ (range v)

end RoundLean
