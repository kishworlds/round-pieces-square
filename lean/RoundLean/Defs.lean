/-
Definitions: convex pieces, aspect ratio (outer radius / inner radius), convex partitions, the unit square.
A human reader has to check the six definitions from `IsConvexPiece` to `unitSquare`, and for the lower bound also
`F`, `thetaStar` and `gammaStar` in `Gamma.lean`.  The plane is `ℂ` with its Euclidean distance.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology

open Metric Set

namespace RoundLean

/-- a convex piece: the convex hull of finitely many points, with non-empty interior -/
def IsConvexPiece (P : Set ℂ) : Prop :=
  (∃ s : Finset ℂ, convexHull ℝ (s : Set ℂ) = P) ∧ (interior P).Nonempty

/-- radius of the smallest disk containing `P` (an infimum; for a convex piece it is attained, see `Attain.lean`).
For an unbounded `P` the value is the junk value `0`; a convex piece is bounded, see `IsConvexPiece.one_le_aspect`. -/
noncomputable def outRadius (P : Set ℂ) : ℝ :=
  sInf {R | 0 ≤ R ∧ ∃ o, P ⊆ closedBall o R}

/-- radius of the largest disk contained in `P` (a supremum; for a convex piece it is attained, see `Attain.lean`).
The junk value `0` occurs if `P` is empty or contains arbitrarily large disks; for a convex piece the radius is positive,
see `IsConvexPiece.inRadius_pos`. -/
noncomputable def inRadius (P : Set ℂ) : ℝ :=
  sSup {r | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ P}

/-- the aspect ratio -/
noncomputable def aspect (P : Set ℂ) : ℝ := outRadius P / inRadius P

/-- `P` is a partition of `S` into convex pieces with pairwise disjoint interiors.
The index type `ι` is not assumed to be finite here; the main theorems use `Fin n` or assume `[Finite ι]`.
Pieces are sets, so a vertex of one piece may lie in the interior of a side of another. -/
structure IsConvexPartition {ι : Type*} (P : ι → Set ℂ) (S : Set ℂ) : Prop where
  piece : ∀ i, IsConvexPiece (P i)
  disj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))
  cover : ⋃ i, P i = S

/-- the unit square `[0,1] × [0,1]` -/
def unitSquare : Set ℂ := {z | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1}

/-- twice the signed area of the triangle `a b c`; positive iff `c` is to the left of `a → b` -/
def cross (a b c : ℂ) : ℝ := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- a closed strictly convex counterclockwise polygon, as an `n`-periodic sequence of vertices:
every vertex is on the left (or on the line) of every edge, and three consecutive vertices turn left.
(The sequence may run around the polygon more than once.)  Used in the proofs only, not in the main statements. -/
structure ConvPoly (n : ℕ) (v : ℕ → ℂ) : Prop where
  pos : 0 < n
  per : ∀ k, v (k + n) = v k
  nonneg : ∀ i j, 0 ≤ cross (v i) (v (i + 1)) (v j)
  strict : ∀ i, 0 < cross (v i) (v (i + 1)) (v (i + 2))

/-- the polygon as a set -/
noncomputable def hull (v : ℕ → ℂ) : Set ℂ := convexHull ℝ (range v)

end RoundLean
