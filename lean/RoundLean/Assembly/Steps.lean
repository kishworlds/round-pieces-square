/-
The definitions of the objects of the upper bound (ring of boundary pieces, flat surface, charts, patterns, mesh, map to the square), and
the statements of the main steps as named propositions (`…Stmt`).  Nothing is assumed here: a proposition `XStmt` is only a name.
`Assembly/UpperBound.lean` proves that these statements together give the upper bound; each of them is proved in another file.

Indices.  The surface has `K + 7` corners and `K + 1` cone points (so `m = M + 6` and `m ≥ 7` hold by construction).
Corner `j`, valley `j`, head `j` (from valley `j` to valley `j+1`), wall `j` (from corner `j` to corner `j+1`): `0 ≤ j < K+7`.
The wall `K+6` goes from the last corner through `∞` to the corner 0.  The points of the surface are the points of the closed unit disk.
-/
import RoundLean.Gadgets.Margin
import RoundLean.Explicit.Bounds
import RoundLean.Polygon.TilingWeak
import RoundLean.FlatSurface.EdgeIntegrals
import RoundLean.Mesh.PlaneChart
import RoundLean.ConformalMap.BoundaryOrientation

open Metric Set Filter Topology

namespace RoundLean.Assembly

/-! ### 0. the chain of the boundary pieces, one step -/

/-- `√(γ*² sin²θ - 1)`, `t = tan (θ/2)` -/
noncomputable def uT (t : ℝ) : ℝ := √(gammaStar ^ 2 * (2 * t / (1 + t ^ 2)) ^ 2 - 1)
/-- the direction `e^{iθ}`, `t = tan (θ/2)` -/
noncomputable def dirT (t : ℝ) : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
/-- the centre of the outer circle, for the inner disk of radius 1 and the left line of direction `θ` through 0 -/
noncomputable def ctrT (t : ℝ) : ℂ := ⟨(1 + t ^ 2) / (2 * t), √(gammaStar ^ 2 - ((1 + t ^ 2) / (2 * t)) ^ 2)⟩

/-- A uniform bound for one boundary piece.  The inner disk has the radius 1 and the centre `1/t + i`, the left line has the
half angle tangent `t`, the right line `t'`.  If `13 (t' - t) ≤ ε`, everything is in the circle of radius `γ* + ε/2` around `ctrT t`. -/
def TubeStmt : Prop := ∀ ε t t' : ℝ, 0 < ε → sStar - kStar ≤ t → t ≤ t' → t' ≤ 1 → 13 * (t' - t) ≤ ε →
  ‖(⟨1 / t, 1⟩ : ℂ) - ctrT t‖ ≤ gammaStar + ε / 2 - 1 ∧ ‖ctrT t‖ ≤ gammaStar + ε / 2 ∧
  (∀ l : ℝ, 0 ≤ l → l ≤ 2 * uT t - t → ‖((1 / t + l : ℝ) : ℂ) * dirT t - ctrT t‖ ≤ gammaStar + ε / 2) ∧
  ‖((1 / t + t' : ℝ) : ℂ) - ctrT t‖ ≤ gammaStar + ε / 2 ∧
  ∀ l : ℝ, 0 ≤ l → l ≤ 2 * uT t' - 1 / t' → ‖((1 / t + t' : ℝ) : ℂ) + ((t' + l : ℝ) : ℂ) * dirT t' - ctrT t‖ ≤ gammaStar + ε / 2

/-! ### 1. star-shaped polygons -/

/-- a closed polygon with `n` vertices that runs once around 0, counterclockwise, and is star-shaped with respect to 0 -/
structure StarPoly (n : ℕ) (v : ℕ → ℂ) : Prop where
  three : 3 ≤ n
  per : ∀ k, v (k + n) = v k
  left : ∀ k, 0 < cross 0 (v k) (v (k + 1))
  once : ∑ k ∈ Finset.range n, (v (k + 1) / v k).arg = 2 * Real.pi

/-- the open region inside -/
def region (n : ℕ) (v : ℕ → ℂ) : Set ℂ :=
  {z | ∃ k < n, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t < 1 ∧ z = s * v k + t * v (k + 1)}

/-- the angle of the turn at the vertex `k` (positive: to the left) -/
noncomputable def turnAt (n : ℕ) (v : ℕ → ℂ) (k : ℕ) : ℝ := ((v (k + 1) - v k) / (v k - v (k + n - 1))).arg
/-- the interior angle at the vertex `k`, divided by `π` -/
noncomputable def expAt (n : ℕ) (v : ℕ → ℂ) (k : ℕ) : ℝ := 1 - turnAt n v k / Real.pi
/-- the edge that leaves the vertex `k` -/
def dirOut (v : ℕ → ℂ) (k : ℕ) : ℂ := v (k + 1) - v k
/-- the polygon as a curve: `pl v (k + s) = v k + s (v (k+1) - v k)` -/
noncomputable def pl (v : ℕ → ℂ) (t : ℝ) : ℂ := v ⌊t⌋₊ + ((t - ⌊t⌋₊ : ℝ) : ℂ) * dirOut v ⌊t⌋₊

/-- **step**: the region inside a star-shaped polygon -/
def RegionStmt : Prop := ∀ (n : ℕ) (v : ℕ → ℂ), StarPoly n v →
  IsOpen (region n v) ∧ Bornology.IsBounded (region n v) ∧ StarConvex ℝ 0 (region n v) ∧ 0 ∈ region n v ∧
  SectorDomain (region n v) ∧ frontier (region n v) = pl v '' Ico (0 : ℝ) n ∧ InjOn (pl v) (Ico (0 : ℝ) n) ∧
  (∀ k < n, ∃ ρ, SectorAt (region n v) (v k) (dirOut v k) (expAt n v k) ρ) ∧
  ∀ k < n, ∀ s : ℝ, 0 < s → s < 1 → ∃ ρ, SectorAt (region n v) (pl v (k + s)) (dirOut v k) 1 ρ

/-! ### 2. the map of the disk -/

/-- the angle of `cay x` on the circle, between 0 and `2π` -/
noncomputable def ang (x : ℝ) : ℝ := Real.pi + 2 * Real.arctan x
noncomputable def circ (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- `f` maps the region onto the disk; the vertex `k` goes to `cay (ξ k)`, `ξ 0 < … < ξ (n-1)`; the point 1 (`ξ = ∞`) is the image of a
point inside the last edge, from `v (n-1)` to `v n = v 0`.  The map that is used later is the inverse `binv (region n v) f`. -/
structure BdryMap (n : ℕ) (v : ℕ → ℂ) (f : ℂ → ℂ) (ξ : ℕ → ℝ) : Prop where
  disk : DiskBij (region n v) f
  dom : SectorDomain (region n v)
  mono : ∀ k, k + 1 < n → ξ k < ξ (k + 1)
  vertex : ∀ k < n, bext (region n v) f (v k) = cay (ξ k)
  infty : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ bext (region n v) f (pl v ((n - 1 : ℕ) + s)) = 1
  /-- once around the circle is once around the polygon -/
  param : ∃ σ : ℝ → ℝ, StrictMonoOn σ (Icc (ang (ξ 0)) (ang (ξ 0) + 2 * Real.pi)) ∧ (∀ k < n, σ (ang (ξ k)) = k) ∧
    σ (ang (ξ 0) + 2 * Real.pi) = n ∧
    ∀ θ ∈ Icc (ang (ξ 0)) (ang (ξ 0) + 2 * Real.pi), binv (region n v) f (circ θ) = pl v (σ θ)

/-- **step**: the Riemann map and its boundary values -/
def BdryMapStmt : Prop := ∀ (n : ℕ) (v : ℕ → ℂ), StarPoly n v → ∃ f ξ, BdryMap n v f ξ

/-! ### 3. the ring of boundary pieces -/

/-- the corners of the square `[-L,L]²`, counterclockwise -/
noncomputable def sq (L : ℝ) (k : ℕ) : ℂ := -(L : ℂ) * (1 + Complex.I) * Complex.I ^ k

/-- The pieces `j = 0, …, K+6` around the square `[-L,L]²`, counterclockwise.  Piece `j` has the base `b j → mid j → b (j+1)` (`mid j` is a
corner of the square, or a point inside a straight base) and the head from the valley `v (s j)` to the valley `v (s (j+1))`; the closed
polygon `v` of all heads has the region `Q` on its left.  `A, A', U, D` are the directions of `b j → mid j`, `mid j → b (j+1)`,
`b (j+1) → v (s (j+1))`, `v (s j) → b j`, and `ψ k` that of `v (k+1) → v k` (the head as it is run through by the piece). -/
structure HeadRing (ε τ : ℝ) (K : ℕ) where
  (L : ℝ) (n : ℕ) (v : ℕ → ℂ) (s : ℕ → ℕ)
  (b mid d c : ℕ → ℂ) (r A A' U D ψ : ℕ → ℝ)
  L_pos : 0 < L
  -- (a) the polygon of the heads
  star : StarPoly n v
  s_zero : s 0 = 0
  s_mono : StrictMono s
  s_per : ∀ j, s (j + (K + 7)) = s j + n
  -- (b) the valleys: 72° to the left (interior angle 108°)
  valley : ∀ j, turnAt n v (s j) = 2 * Real.pi / 5
  -- (c) the bends: to the right, at most τ
  bend : ∀ k, (∀ j, k ≠ s j) → turnAt n v k ∈ Ico (-τ) 0
  -- (d) the directions of the edges of a piece increase; at a valley by at least 28° on both sides
  b_per : ∀ j, b (j + (K + 7)) = b j
  base_ne : ∀ j, b j ≠ mid j
  stalk_ne : ∀ j, v (s j) ≠ b j
  dir_A : ∀ j, mid j - b j = ‖mid j - b j‖ * Complex.exp (A j * Complex.I)
  dir_A' : ∀ j, b (j + 1) - mid j = ‖b (j + 1) - mid j‖ * Complex.exp (A' j * Complex.I)
  dir_U : ∀ j, v (s (j + 1)) - b (j + 1) = ‖v (s (j + 1)) - b (j + 1)‖ * Complex.exp (U j * Complex.I)
  dir_D : ∀ j, b j - v (s j) = ‖b j - v (s j)‖ * Complex.exp (D j * Complex.I)
  dir_ψ : ∀ k, v k - v (k + 1) = ‖v k - v (k + 1)‖ * Complex.exp (ψ k * Complex.I)
  A_le : ∀ j, A j ≤ A' j
  A'_lt : ∀ j, A' j < U j
  U_lt : ∀ j, U j < A j + Real.pi
  right28 : ∀ j, U j + 7 * Real.pi / 45 ≤ ψ (s (j + 1) - 1)
  ψ_anti : ∀ j k, s j ≤ k → k + 1 < s (j + 1) → ψ (k + 1) ≤ ψ k
  left28 : ∀ j, ψ (s j) + 7 * Real.pi / 45 ≤ D j
  D_lt : ∀ j, D j < A j + 2 * Real.pi
  -- (e) the disks
  r_pos : ∀ j, 0 < r j
  outer : ∀ j, b j ∈ closedBall (c j) ((gammaStar + ε / 2) * r j) ∧ mid j ∈ closedBall (c j) ((gammaStar + ε / 2) * r j) ∧
    b (j + 1) ∈ closedBall (c j) ((gammaStar + ε / 2) * r j) ∧
    ∀ k, s j ≤ k → k ≤ s (j + 1) → v k ∈ closedBall (c j) ((gammaStar + ε / 2) * r j)
  inner : ∀ j, closedBall (d j) (r j) ⊆ convexHull ℝ ({b j, mid j, b (j + 1)} ∪ v '' Icc (s j) (s (j + 1)))
  -- (f) the bases together are the boundary of the square
  base_sum : ∑ j ∈ Finset.range (K + 7), (edge (b j) (mid j) + edge (mid j) (b (j + 1))) - bdry 4 (sq L) ∈ cutGroup

/-- **step**: the ring exists -/
def HeadRingStmt : Prop := ∀ ε τ : ℝ, 0 < ε → ε < 1 / 1000 → 0 < τ → ∃ K, Nonempty (HeadRing ε τ K)

/-! ### 4. parameters, development, lattice -/

/-- the parameters `(x, a, c)` with `K+7` corners and `K+1` cone points (see `FlatSurface/EdgeIntegrals.lean`) -/
abbrev Par (K : ℕ) : Type := Surface.Param (K + 6 + 1) (K + 1)

variable {K : ℕ}

/-- `f_k⁶`, a rational function -/
noncomputable def sextic (p : Par K) (ξ : ℂ) : ℂ :=
  (p.2.2 : ℂ) ^ 6 * (∏ j, ((ξ - p.1 j) ^ 2)⁻¹) * ∏ l, (ξ - p.2.1 l) * (ξ - (starRingEnd ℂ) (p.2.1 l))

/-- the base points of the bands: the last corner, then the cone points -/
noncomputable def nodeA (p : Par K) : ℕ → ℂ
  | 0 => p.1 (Fin.last (K + 6))
  | l + 1 => if h : l < K + 1 then p.2.1 ⟨l, h⟩ else 0

/-- the primitive of `f_k` that vanishes at `nodeA p k` -/
noncomputable def Gk (p : Par K) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Surface.fk p k (nodeA p k + t * (z - nodeA p k)) * (z - nodeA p k)

/-- the length of the wall through `∞` -/
noncomputable def wallInf (p : Par K) : ℝ :=
  (∫ r in Ioi (p.1 (Fin.last (K + 6))), ‖Surface.fk p 0 (r : ℂ)‖) + ∫ r in Iio (p.1 0), ‖Surface.fk p 0 (r : ℂ)‖

/-- the functions `f_k` form a development (`Devel` of `FlatSurface/FlatCharts.lean`) -/
def DevelStmt : Prop := ∀ (K : ℕ) (p : Par K), Surface.IsParam p → Devel (K + 1) (nodeA p) (sextic p) (Surface.fk p) (Gk p)

/-- the closing relation between the steps and the wall lengths -/
def ClosingStmt : Prop := ∀ (K : ℕ) (p : Par K), Surface.IsParam p →
  MeasureTheory.IntegrableOn (fun r : ℝ => ‖Surface.fk p 0 (r : ℂ)‖) (Ioi (p.1 (Fin.last (K + 6)))) MeasureTheory.volume ∧
  MeasureTheory.IntegrableOn (fun r : ℝ => ‖Surface.fk p 0 (r : ℂ)‖) (Iio (p.1 0)) MeasureTheory.volume ∧
  (wallInf p : ℂ) + ∑ j : Fin (K + 6), zeta ^ ((j : ℕ) + 1) * (Surface.wallLen j p : ℂ)
    = ∑ k ∈ Finset.range (K + 1), (1 - zeta ^ (K + 1 - k)) * Gk p k (nodeA p (k + 1))

/-- the lattice condition for the mesh size `δ`: the steps are lattice vectors, the walls are odd multiples of `δ` -/
structure IsLattice (δ : ℝ) (p : Par K) : Prop where
  pos : 0 < δ
  step : ∀ k < K + 1, Gk p k (nodeA p (k + 1)) ∈ latt δ
  wall : ∀ j : Fin (K + 6), ∃ i : ℕ, Surface.wallLen j p = δ * (2 * i + 1)
  wall_inf : ∃ i : ℕ, wallInf p = δ * (2 * i + 1)

/-- **step**: near every parameter there is a parameter on the lattice -/
def LatticeStmt : Prop := ∀ (K : ℕ) (p₀ : Par K), Surface.IsParam p₀ → ∀ κ > 0, ∃ (p : Par K) (δ : ℝ), Surface.IsParam p ∧ IsLattice δ p ∧
  (∀ j, |p.1 j - p₀.1 j| ≤ κ) ∧ ∀ l, ‖p.2.1 l - p₀.2.1 l‖ ≤ κ

/-! ### 5. charts, atlas and alignment -/

/-- the kinds of charts: inside, on a wall, at a corner, at a cone point -/
inductive Kind (K : ℕ) | plane | half | wedge (j : Fin (K + 6 + 1)) | cone (l : Fin (K + 1))

/-- the open wedge `0 < arg z < 120°` -/
def wedgeM : Set ℂ := {z | 0 < z.im ∧ 0 < (mir120 z).im}

/-- the open model (for a cone: the plane of the coordinate `w = z^{6/7}`) -/
def Kind.M : Kind K → Set ℂ
  | half => {z | 0 < z.im}
  | wedge _ => wedgeM
  | _ => univ

def Kind.IsTip : Kind K → Prop
  | wedge _ => True
  | cone _ => True
  | _ => False

/-- what a chart `χ` with centre `χ 0` is.  At a wall, `χ z = ± cay (x₀ + z j(z))`; the sign `-` with `x₀ = 0` is the coordinate `-1/ξ`
at infinity.  At the corner `j`, `χ z = cay (x_j + z^{3/2} j(z^{3/2}))`: the wall `j` has `arg z = 0`, the wall `j-1` has `arg z = 120°`.
At a cone point the flat coordinate is `w^{7/6}`. -/
def Kind.Spec (p : Par K) (rad : ℝ) (χ : ℂ → ℂ) : Kind K → Prop
  | plane => ModelChart (diskR (sextic p)) univ (ball 0 rad) χ
  | half => ModelChart (diskR (sextic p)) {z | 0 < z.im} (ball 0 rad) χ ∧
      ∃ (c : ℂ) (x₀ : ℝ) (j : ℂ → ℂ), (c = 1 ∨ c = -1 ∧ x₀ = 0) ∧ AxisCoord j ∧
        ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, χ z = c * cay (x₀ + z * j z)
  | wedge i => ModelChart (diskR (sextic p)) wedgeM (ball 0 rad) χ ∧
      ∃ j : ℂ → ℂ, AxisCoord j ∧ ∀ᶠ z in 𝓝[closure wedgeM] 0,
        χ z = cay (p.1 i + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)))
  | cone l => DifferentiableOn ℂ χ (ball 0 rad) ∧ MapsTo χ (ball 0 rad) (ball 0 1) ∧ χ 0 = cay (p.2.1 l) ∧ deriv χ 0 ≠ 0 ∧
      ∀ w ∈ ball (0 : ℂ) rad, deriv χ w ^ 6 * diskR (sextic p) (χ w) = (7 / 6) ^ 6 * w

/-- a chart around `χ 0`.  `near`: its image is a neighbourhood in the closed disk.  `corner`, `apex`: it reaches a corner or a cone point
only at its own centre. -/
structure LocalChart (p : Par K) where
  kind : Kind K
  χ : ℂ → ℂ
  rad : ℝ
  rad_pos : 0 < rad
  spec : kind.Spec p rad χ
  inj : InjOn χ (closure kind.M ∩ ball 0 rad)
  near : ∀ r, 0 < r → r ≤ rad → χ '' (closure kind.M ∩ ball 0 r) ∈ 𝓝[closedBall 0 1] (χ 0)
  corner : ∀ z ∈ closure kind.M ∩ ball 0 rad, ∀ j, χ z = cay (p.1 j) → z = 0 ∧ kind = .wedge j
  apex : ∀ z ∈ closure kind.M ∩ ball 0 rad, ∀ l, χ z = cay (p.2.1 l) → z = 0 ∧ kind = .cone l

/-- **step**: a chart around every point -/
def ChartStmt : Prop := ∀ (K : ℕ) (p : Par K), Surface.IsParam p → ∀ q ∈ closedBall (0 : ℂ) 1, ∃ c : LocalChart p, c.χ 0 = q

/-- finitely many charts; the images of the half balls cover the closed disk; the balls around different corners and cone points are
disjoint -/
structure Atlas (p : Par K) where
  num : ℕ
  ch : Fin num → LocalChart p
  rad : Fin num → ℝ
  rad_pos : ∀ i, 0 < rad i
  rad_le : ∀ i, rad i ≤ (ch i).rad
  cover : closedBall (0 : ℂ) 1 ⊆ ⋃ i, (ch i).χ '' (closure (ch i).kind.M ∩ ball 0 (rad i / 2))
  center : ∀ i i', (ch i).χ 0 = (ch i').χ 0 → i = i'
  tips : ∀ i i', i ≠ i' → (ch i).kind.IsTip → (ch i').kind.IsTip →
    Disjoint ((ch i).χ '' (closure (ch i).kind.M ∩ ball 0 (rad i))) ((ch i').χ '' (closure (ch i').kind.M ∩ ball 0 (rad i')))

/-- **step**: a finite atlas; the radii can be prescribed, for each chart, before the atlas is chosen -/
def AtlasStmt : Prop := ∀ (K : ℕ) (p : Par K), Surface.IsParam p → ∀ r : LocalChart p → ℝ, (∀ c, 0 < r c) →
  ∃ A : Atlas p, ∀ i, A.rad i ≤ r (A.ch i)

/-- `w` is the point of the wall `j` at the distance `s` from the corner `j` -/
def OnWall (p : Par K) (j : ℕ) (w : ℂ) (s : ℝ) : Prop :=
  (∃ (h : j < K + 6) (x : ℝ), p.1 (Fin.castSucc ⟨j, h⟩) < x ∧ x < p.1 (Fin.succ ⟨j, h⟩) ∧ w = cay x ∧
    s = ∫ r in (p.1 (Fin.castSucc ⟨j, h⟩))..x, ‖Surface.fk p 0 (r : ℂ)‖) ∨
  j = K + 6 ∧
    ((∃ x : ℝ, p.1 (Fin.last (K + 6)) < x ∧ w = cay x ∧ s = ∫ r in (p.1 (Fin.last (K + 6)))..x, ‖Surface.fk p 0 (r : ℂ)‖) ∨
      (w = 1 ∧ s = ∫ r in Ioi (p.1 (Fin.last (K + 6))), ‖Surface.fk p 0 (r : ℂ)‖) ∨
      ∃ x : ℝ, x < p.1 0 ∧ w = cay x ∧ s = wallInf p - ∫ r in x..(p.1 0), ‖Surface.fk p 0 (r : ℂ)‖)

/-- the feet on the walls -/
noncomputable def feetSet (δ : ℝ) (p : Par K) : Set ℂ := {w | ∃ j s, OnWall p j w s ∧ ∃ k : ℤ, s = δ * (2 * k + 3 / 2)}
/-- the lattice points of the surface (`surfLatt` of `FlatSurface/FlatCharts.lean`) -/
noncomputable def lattSet (δ : ℝ) (p : Par K) : Set ℂ := surfLatt (K + 1) (nodeA p) (Gk p) δ

/-- the possible shifts of the lattice coordinate -/
def Kind.OffsetOk : Kind K → ℂ → Prop
  | plane, _ => True
  | half, y => y.im = 0
  | wedge _, y => y = 0
  | cone _, y => y = 0

/-- the chart in the coordinate shifted by `y`: it is defined on the ball around `y` -/
def LocalChart.al {p : Par K} (c : LocalChart p) (y : ℂ) : ℂ → ℂ := fun z => c.χ (z - y)

/-- in the coordinate shifted by `y`, the chart sees the lattice points and the feet at their places in the model.
For `plane` and `half` these are `PlaneChart` and `HalfChart` (`PlaneChart.toHalf` turns the first into the second), so
that `mesh_view` and `chart_transition` apply as they are. -/
def Aligned {p : Par K} (δ : ℝ) (c : LocalChart p) (y : ℂ) : Prop :=
  c.kind.OffsetOk y ∧
  match c.kind with
  | .plane => PlaneChart (diskR (sextic p)) (lattSet δ p) δ y c.rad (c.al y)
  | .half => HalfChart (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ y c.rad (c.al y)
  | .wedge _ => (∀ z ∈ wedgeM ∩ ball 0 c.rad, (c.χ z ∈ lattSet δ p ↔ z ∈ latt δ)) ∧
      ∀ x : ℝ, 0 < x → x < c.rad → (c.χ x ∈ feetSet δ p ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2)) ∧
        (c.χ (omega * x) ∈ feetSet δ p ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2))
  | .cone _ => ∀ (s : ZMod 7) (z : ℂ), 0 < z.re → ‖z‖ ^ (6 / 7 : ℝ) < c.rad →
      (c.χ (e7 s * z ^ (6 / 7 : ℂ)) ∈ lattSet δ p ↔ z ∈ latt δ)

/-- **step**: the lattice and the feet are at their places in every chart -/
def AlignStmt : Prop := ∀ (K : ℕ) (p : Par K) (δ : ℝ), Surface.IsParam p → IsLattice δ p → ∀ c : LocalChart p,
  ∃ y, ‖y‖ ≤ 2 * δ ∧ Aligned δ c y

/-- the transition between a flat chart and a cone chart (for two flat charts it is `chart_transition` of `FlatSurface/FlatCharts.lean`).
`T z = ε z + b` is the flat coordinate of the cone chart, in the sector that begins at `e7 s`; the common point is near the middle of
the half plane `Re > 0`.  Both charts must see a disk of radius `5δ` around the common point, away from the apex: if `δ` were larger
than the charts, `Aligned` would say nothing, and `b ∈ latt δ` would be false. -/
def ConeTransitionStmt : Prop := ∀ (K : ℕ) (p : Par K) (δ : ℝ), Surface.IsParam p → IsLattice δ p →
  ∀ (c c' : LocalChart p) (y : ℂ) (l : Fin (K + 1)), (c.kind = .plane ∨ c.kind = .half) → c'.kind = .cone l → Aligned δ c y →
  Aligned δ c' 0 → ∀ z ∈ closure c.kind.M, ∀ w : ℂ, ‖z - y‖ + 5 * δ ≤ c.rad → 10 * δ ≤ ‖w‖ ^ (7 / 6 : ℝ) →
  ‖w‖ ^ (7 / 6 : ℝ) + 5 * δ ≤ c'.rad ^ (7 / 6 : ℝ) → c.al y z = c'.χ w →
  ∃ (ε b : ℂ) (s : ZMod 7), ε ^ 6 = 1 ∧ b ∈ latt δ ∧ |(ε * z + b).arg| ≤ Real.pi / 6 ∧ w = e7 s * (ε * z + b) ^ (6 / 7 : ℂ) ∧
    ∀ z₁ ∈ closure c.kind.M ∩ ball y c.rad, 0 < (ε * z₁ + b).re → ‖ε * z₁ + b‖ ^ (6 / 7 : ℝ) < c'.rad →
      c.al y z₁ = c'.χ (e7 s * (ε * z₁ + b) ^ (6 / 7 : ℂ))

/-! ### 6. patterns -/

/-- a vertex of a pattern: a position, or the name of a tabulated vertex of the corner gadget -/
abbrev PV := ℂ ⊕ CV
/-- a vertex of the mesh: a point of the closed disk, or a tabulated vertex at the corner `j` -/
abbrev Vx := ℂ ⊕ (ℕ × CV)

def planePat : Set (List ℂ) := {T | ∃ u v : ℤ, T = hexAt (u + v * zeta)}

open Classical in
noncomputable def cornerPV (v : CV) : PV := if v.Tabulated then .inr v else .inl v.flat

/-- the cells of the model, with the lattice constant 1 (for a cone in the coordinate `w = z^{6/7}`) -/
def Kind.pat : Kind K → Set (List PV)
  | plane => {T | ∃ L ∈ planePat, T = L.map .inl}
  | half => {T | ∃ L ∈ halfPat, T = L.map .inl}
  | wedge _ => {T | ∃ c : CC, c.Valid ∧ T = c.verts.map cornerPV}
  | cone _ => {T | ∃ c : NC, c.Valid ∧ T = c.poly.map .inl}

/-- the oriented boundary edges of the pattern -/
def Kind.WallEdge : Kind K → PV → PV → Prop
  | half, u, w => ∃ k : ℤ, u = .inl (3 / 2 + 2 * k) ∧ w = .inl (3 / 2 + 2 * (k + 1))
  | wedge _, u, w => ∃ u₀ w₀, CC.Bdry u₀ w₀ ∧ u = cornerPV u₀ ∧ w = cornerPV w₀
  | _, _, _ => False

/-- the vertex is not on a wall of the model (the names on the walls are the feet and the corner itself) -/
def Kind.OffWall (κ : Kind K) : PV → Prop
  | .inl z => z ∈ κ.M
  | .inr v => v ≠ .tip ∧ ∀ s k, v ≠ .foot s k

/-- an edge that is not a boundary edge has an end off the walls -/
def EdgeOffWallStmt : Prop := ∀ (K : ℕ) (κ : Kind K), ∀ T ∈ κ.pat, ∀ u w : PV, (u, w) ∈ cyc T → ¬ κ.WallEdge u w → κ.OffWall u ∨ κ.OffWall w

/-- the cells of a pattern are matched along edges: each oriented edge is in one cell; its reverse is in exactly one other cell, or in none
if it is a boundary edge -/
def PatMatchedStmt : Prop := ∀ (K : ℕ) (κ : Kind K), ∀ T ∈ κ.pat, ∀ u w : PV, (u, w) ∈ cyc T →
  (∀ T' ∈ κ.pat, (u, w) ∈ cyc T' → T' = T) ∧
  ((κ.WallEdge u w ∧ ∀ T' ∈ κ.pat, (w, u) ∉ cyc T') ∨
    (¬ κ.WallEdge u w ∧ ∃ T' ∈ κ.pat, T' ≠ T ∧ (w, u) ∈ cyc T' ∧ ∀ T'' ∈ κ.pat, (w, u) ∈ cyc T'' → T'' = T'))

/-- symmetries of the patterns, and relations between them: up to the place where the list begins, the patterns agree where they should -/
structure PatFacts : Prop where
  plane_move : ∀ T ∈ planePat, ∀ ε b : ℂ, ε ^ 6 = 1 → b ∈ latt 1 → ∃ T' ∈ planePat, (T.map fun z => ε * z + b) ~r T'
  half_move : ∀ T ∈ halfPat, ∀ k : ℤ, (T.map fun z : ℂ => z + 2 * (k : ℂ)) ∈ halfPat
  half_plane : ∀ T : List ℂ, (∃ z ∈ T, 5 < z.im) → ((∃ T' ∈ halfPat, T ~r T') ↔ ∃ T' ∈ planePat, T ~r T')
  wedge_one : ∀ T : List ℂ, (∃ z ∈ T, 10 < ‖z‖ ∧ 0 ≤ z.im ∧ 5 ≤ (mir120 z).im) →
    ((∃ c : CC, c.Valid ∧ T.map .inl ~r c.verts.map cornerPV) ↔ ∃ T' ∈ halfPat, T ~r T')
  wedge_two : ∀ T : List ℂ, (∃ z ∈ T, 10 < ‖z‖ ∧ 0 ≤ (mir120 z).im ∧ 5 ≤ z.im) →
    ((∃ c : CC, c.Valid ∧ T.map .inl ~r c.verts.map cornerPV) ↔ ∃ T' ∈ halfPat, (T.map fun z => zeta * z + 1) ~r T')
  wedge_tab : ∀ c : CC, c.Valid → (∃ v ∈ c.verts, v.Tabulated) → ∀ v ∈ c.verts, ¬ v.Tabulated → ‖v.flat‖ ≤ 8
  cone_hex : ∀ (s : ZMod 7), ∀ q ∈ latt 1, (∀ z ∈ hexAt q, 0 < z.re) →
    ∃ c : NC, c.Valid ∧ c ≠ .apex ∧ ((hexAt q).map fun z => e7 s * z ^ (6 / 7 : ℂ)) ~r c.poly
  cone_all : ∀ c : NC, c.Valid → c ≠ .apex → ∃ (s : ZMod 7), ∃ q ∈ latt 1, (∀ z ∈ hexAt q, 0 < z.re) ∧
    c.poly = (hexAt q).map fun z => e7 s * z ^ (6 / 7 : ℂ)

/-! ### 7. cells of the surface, the mesh -/

/-- the factor between the pattern and the chart -/
noncomputable def Kind.scale (δ : ℝ) : Kind K → ℝ
  | cone _ => δ ^ (6 / 7 : ℝ)
  | _ => δ

/-- the number of the corner of a wedge -/
def Kind.cornerNo : Kind K → ℕ
  | wedge j => j
  | _ => 0

namespace LocalChart
variable {p : Par K}

/-- the point of the chart that belongs to the position `z` of the pattern -/
noncomputable def put (c : LocalChart p) (δ : ℝ) (y z : ℂ) : ℂ := c.kind.scale δ * z - y
/-- the vertex of the mesh that belongs to a vertex of the pattern -/
noncomputable def place (c : LocalChart p) (δ : ℝ) (y : ℂ) : PV → Vx :=
  Sum.elim (fun z => .inl (c.χ (c.put δ y z))) fun v => .inr (c.kind.cornerNo, v)
/-- the cell is seen inside the radius `r` (tabulated vertices count as the centre) -/
def Inside (c : LocalChart p) (δ : ℝ) (y : ℂ) (r : ℝ) (T : List PV) : Prop := ∀ z : ℂ, .inl z ∈ T → ‖c.put δ y z‖ < r
/-- **at least one** vertex of the cell, **not on a wall**, is seen inside the radius `r` (or the cell has a tabulated vertex) -/
def Touch (c : LocalChart p) (δ : ℝ) (y : ℂ) (r : ℝ) (T : List PV) : Prop :=
  (∃ v, .inr v ∈ T) ∨ ∃ z : ℂ, .inl z ∈ T ∧ c.put δ y z ∈ c.kind.M ∧ ‖c.put δ y z‖ < r

end LocalChart

/-- the cells of the mesh, as lists; the same cell occurs with different beginnings of the list -/
def meshCells {p : Par K} (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) : Set (List Vx) :=
  {L | ∃ i, ∃ T ∈ (A.ch i).kind.pat, (A.ch i).Touch δ (y i) (A.rad i / 2) T ∧ L = T.map ((A.ch i).place δ (y i))}

/-- different charts see the same cells: for small `δ`, a cell that touches a half ball is inside the ball, and a cell with a vertex in the half ball of
another chart, not on a wall, is also a cell of that chart.  (`mesh_view` of `Mesh/HalfPlanePattern.lean` is the case of two half-plane charts.) -/
def MeshViewStmt : Prop := ∀ (K : ℕ) (p : Par K) (δ₀ : ℝ), Surface.IsParam p → IsLattice δ₀ p → ∀ A : Atlas p, ∃ q₀ : ℕ, ∀ q : ℕ, Odd q → q₀ ≤ q →
  ∀ y : Fin A.num → ℂ, (∀ i, ‖y i‖ ≤ 2 * (δ₀ / q) ∧ Aligned (δ₀ / q) (A.ch i) (y i)) →
  (∀ i, ∀ T ∈ (A.ch i).kind.pat, (A.ch i).Touch (δ₀ / q) (y i) (A.rad i / 2) T → (A.ch i).Inside (δ₀ / q) (y i) (A.rad i) T) ∧
  ∀ i i', ∀ T ∈ (A.ch i).kind.pat, (A.ch i).Touch (δ₀ / q) (y i) (A.rad i / 2) T →
    ∀ z : ℂ, .inl z ∈ T → (A.ch i).put (δ₀ / q) (y i) z ∈ (A.ch i).kind.M → ∀ z' ∈ (A.ch i').kind.M ∩ ball 0 (A.rad i' / 2), (A.ch i).χ ((A.ch i).put (δ₀ / q) (y i) z) = (A.ch i').χ z' →
    ∃ T' ∈ (A.ch i').kind.pat, (A.ch i').Touch (δ₀ / q) (y i') (A.rad i' / 2) T' ∧
      T.map ((A.ch i).place (δ₀ / q) (y i)) ~r T'.map ((A.ch i').place (δ₀ / q) (y i')) ∧
      ∃ z'' : ℂ, .inl z'' ∈ T' ∧ (A.ch i').put (δ₀ / q) (y i') z'' = z'

/-- the angle of the corner `j` on the circle; the corner `K+7` is the corner 0 after one turn -/
noncomputable def cornerAng (p : Par K) (j : ℕ) : ℝ := if h : j < K + 6 + 1 then ang (p.1 ⟨j, h⟩) else ang (p.1 0) + 2 * Real.pi

/-- the boundary of the mesh.  On the wall `j` there are `N j` feet; `bw j 0` is the vertex at the corner `j`, `bw j 1, …, bw j (N j)` are the
feet in the order of the wall, `bw j (N j + 1)` is the vertex at the corner `j+1`.  `th j k` is the angle of the foot on the circle
(also for the tabulated feet).  The angles differ by less than `η`. -/
structure MeshBdry (p : Par K) (δ η : ℝ) (N : ℕ → ℕ) (th : ℕ → ℕ → ℝ) (bw : ℕ → ℕ → Vx) : Prop where
  large : ∀ j < K + 7, 7 ≤ N j
  first : ∀ j < K + 7, th j 0 = cornerAng p j
  last : ∀ j < K + 7, th j (N j + 1) = cornerAng p (j + 1)
  mono : ∀ j < K + 7, ∀ k ≤ N j, th j k < th j (k + 1)
  fine : ∀ j < K + 7, ∀ k ≤ N j, th j (k + 1) - th j k < η
  tip₁ : ∀ j < K + 7, bw j 0 = .inr (j, .tip)
  tip₂ : ∀ j < K + 7, bw j (N j + 1) = .inr ((j + 1) % (K + 7), .tip)
  near₁ : ∀ j < K + 7, ∀ k < 3, bw j (k + 1) = .inr (j, .foot .one k)
  near₂ : ∀ j < K + 7, ∀ k < 3, bw j (N j - k) = .inr ((j + 1) % (K + 7), .foot .two k)
  far : ∀ j < K + 7, ∀ k, 4 ≤ k → k + 3 ≤ N j → bw j k = .inl (circ (th j k))
  chart₁ : ∀ j < K + 7, ∀ c : LocalChart p, (∃ i, c.kind = .wedge i ∧ (i : ℕ) = j) → ∀ k < N j, δ * (3 / 2 + 2 * k) < c.rad →
    circ (th j (k + 1)) = c.χ ((δ * (3 / 2 + 2 * k) : ℝ) : ℂ)
  chart₂ : ∀ j < K + 7, ∀ c : LocalChart p, (∃ i, c.kind = .wedge i ∧ (i : ℕ) = (j + 1) % (K + 7)) → ∀ k < N j, δ * (3 / 2 + 2 * k) < c.rad →
    circ (th j (N j - k)) = c.χ (omega * ((δ * (3 / 2 + 2 * k) : ℝ) : ℂ))

/-- **step**: the finite mesh.  `F` has one list for each cell; the sum of the edges is that of the boundary, for every placement
`V` of the vertices -/
def MeshStmt : Prop := ∀ (K : ℕ) (p : Par K) (δ₀ : ℝ), Surface.IsParam p → IsLattice δ₀ p → ∀ A : Atlas p, ∀ η > 0, ∃ q₀ : ℕ, ∀ q : ℕ, Odd q →
  q₀ ≤ q → ∃ (F : Finset (List Vx)) (N : ℕ → ℕ) (th : ℕ → ℕ → ℝ) (bw : ℕ → ℕ → Vx), MeshBdry p (δ₀ / q) η N th bw ∧
  (∀ L ∈ F, ∃ i y, ∃ T ∈ (A.ch i).kind.pat, (A.ch i).kind.OffsetOk y ∧ (A.ch i).Inside (δ₀ / q) y (A.rad i) T ∧
    L = T.map ((A.ch i).place (δ₀ / q) y)) ∧
  ∀ V : Vx → ℂ, ∑ L ∈ F, bdry (L.map V).length (poly (L.map V)) =
    ∑ j ∈ Finset.range (K + 7), ∑ k ∈ Finset.range (N j + 1), edge (V (bw j k)) (V (bw j (k + 1)))

/-! ### 8. the correction ι and the image of a cell -/

/-- 1 in the disk of radius `ϱ` around `x`, 0 outside the radius `2ϱ`, linear in between -/
noncomputable def tent (ϱ x : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (2 - ‖z - x‖ / ϱ))
/-- `ι` moves `x' j` to `x j` -/
noncomputable def iota {m : ℕ} (ϱ : ℝ) (x x' : Fin m → ℝ) (z : ℂ) : ℂ := z + ∑ j, ((x j - x' j : ℝ) : ℂ) * tent ϱ (x j) z
/-- `ι` on the closed disk -/
noncomputable def iotaD {m : ℕ} (ϱ : ℝ) (x x' : Fin m → ℝ) (w : ℂ) : ℂ := if w = 1 then 1 else cay (iota ϱ x x' (cayInv w))

namespace HeadRing
variable {ε τ : ℝ} (H : HeadRing ε τ K)

/-- the preimages of the valleys -/
def x₀ (ξ : ℕ → ℝ) : Fin (K + 6 + 1) → ℝ := fun j => ξ (H.s j)

/-- the conditions for `ϱ` and `κ = ϱ/8000`: the disks of radius `2ϱ` are disjoint, and the preimages of the bends and the cone points
**of the moved surface** `p` are outside of them -/
structure IotaOk (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) : Prop where
  pos : 0 < ϱ
  sep : ∀ i j, i ≠ j → 5 * ϱ ≤ |H.x₀ ξ i - H.x₀ ξ j|
  bend : ∀ k < H.n, (∀ j, k ≠ H.s j) → ∀ i, 3 * ϱ ≤ |ξ k - H.x₀ ξ i|
  cone : ∀ l i, 3 * ϱ ≤ ‖p.2.1 l - H.x₀ ξ i‖
  close : ∀ i, |p.1 i - H.x₀ ξ i| ≤ ϱ / 8000

/-- the map from the surface (the closed disk) to the closure of `Q` -/
noncomputable def Phi (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) (w : ℂ) : ℂ :=
  binv (region H.n H.v) f (iotaD ϱ (H.x₀ ξ) p.1 w)

/-- the images of the vertices of the mesh: `Φ` for the points, the scaled gadget at the valley `j` for the tabulated vertices -/
noncomputable def V (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) (Λ : ℕ → ℂ) (δ : ℝ) : Vx → ℂ :=
  Sum.elim (H.Phi f ξ ϱ p) fun u => H.v (H.s u.1) + Λ u.1 * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.2.pos

/-- the factors `Λ j`: a positive multiple of the edge that leaves the valley, and `Φ = v + Λ z^{9/10} (1 + o(1))` in the charts at the
corner `j` -/
structure LamOk (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) (Λ : ℕ → ℂ) : Prop where
  dir : ∀ j < K + 7, ∃ r : ℝ, 0 < r ∧ Λ j = r * dirOut H.v (H.s j)
  form : ∀ (c : LocalChart p) (i : Fin (K + 6 + 1)), c.kind = .wedge i →
    Tendsto (fun z => (H.Phi f ξ ϱ p (c.χ z) - H.v (H.s i)) / (Λ i * z ^ (9 / 10 : ℂ))) (𝓝[closure wedgeM \ {0}] 0) (𝓝 1)

end HeadRing

/-- strictly convex, counterclockwise, ratio less than 1.2886 -/
def GoodCell (T : List ℂ) : Prop := StrictCCW T ∧ aspect (cell T) < 1.2886

/-- **step**: each chart has a radius inside which all cells are good, for all `δ` and all shifts -/
def CellGoodStmt : Prop := ∀ (ε τ : ℝ) (K : ℕ) (H : HeadRing ε τ K) (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K), τ ≤ 1 / 2000 →
  BdryMap H.n H.v f ξ → Surface.IsParam p → H.IotaOk ξ ϱ p → ∃ Λ : ℕ → ℂ, H.LamOk f ξ ϱ p Λ ∧
  ∀ c : LocalChart p, ∃ r > 0, ∀ (δ : ℝ) (y : ℂ), ∀ T ∈ c.kind.pat, 0 < δ → c.kind.OffsetOk y → c.Inside δ y r T →
    GoodCell ((T.map (c.place δ y)).map (H.V f ξ ϱ p Λ δ))

/-! ### 9. the boundary pieces with the new heads -/

/-- **step**: the piece `j` with the head replaced by the images of the feet.  Only `MeshBdry` is used of the mesh. -/
def HeadsStmt : Prop := ∀ (ε τ : ℝ) (K : ℕ) (H : HeadRing ε τ K) (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) (Λ : ℕ → ℂ), 0 < ε → τ ≤ 1 / 2000 →
  BdryMap H.n H.v f ξ → Surface.IsParam p → H.IotaOk ξ ϱ p → H.LamOk f ξ ϱ p Λ → (∀ i, ∃ c : LocalChart p, c.kind = .wedge i) →
  ∃ η > 0, ∃ δ₁ > 0, ∀ (δ : ℝ) (N : ℕ → ℕ) (th : ℕ → ℕ → ℝ) (bw : ℕ → ℕ → Vx), 0 < δ → δ < δ₁ → MeshBdry p δ η N th bw →
  ∀ j < K + 7, ∃ (n : ℕ) (u : ℕ → ℂ), WeakPoly n u ∧ aspect (hull u) < gammaStar + ε ∧
    bdry n u = edge (H.b j) (H.mid j) + edge (H.mid j) (H.b (j + 1))
      + edge (H.b (j + 1)) (H.V f ξ ϱ p Λ δ (.inr ((j + 1) % (K + 7), .tip)))
      - ∑ k ∈ Finset.range (N j + 1), edge (H.V f ξ ϱ p Λ δ (bw j k)) (H.V f ξ ϱ p Λ δ (bw j (k + 1)))
      + edge (H.V f ξ ϱ p Λ δ (.inr (j, .tip))) (H.b j)

/-! ### 10. the result -/

/-- **Theorem 1(ii) of the paper**, piece by piece -/
def UpperBound : Prop := ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) < gammaStar + ε

end RoundLean.Assembly
