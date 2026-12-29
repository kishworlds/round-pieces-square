/-
Cells given by lists of vertices: strict convexity, similarities, and robustness (second half of Lemma "distortion" of the paper): if the vertices of a cell are moved a little, the cell stays strictly convex and its aspect ratio changes only a little.
Main definitions: `poly`, `cell`, `StrictCCW`, `Close`, `Margin`.
-/
import RoundLean.Polygon.WeaklyConvex
import RoundLean.Explicit.Checker

open Metric Set

namespace RoundLean

/-- the vertices of a list, read cyclically: `poly L k` is the entry number `k mod (length of L)` -/
noncomputable def poly (L : List ℂ) (k : ℕ) : ℂ := cg L 0 k

/-- the polygon with the vertices `L`, as a set: their convex hull -/
noncomputable def cell (L : List ℂ) : Set ℂ := convexHull ℝ {z | z ∈ L}

/-- strictly convex and counterclockwise: at least 3 vertices, and every vertex is strictly to the left of every edge
of which it is not an end point (star polygons and polygons that run twice around do not satisfy this) -/
def StrictCCW (L : List ℂ) : Prop :=
  3 ≤ L.length ∧ ∀ i j, j % L.length ≠ i % L.length → j % L.length ≠ (i + 1) % L.length →
    0 < cross (poly L i) (poly L (i + 1)) (poly L j)

/-- `M` is obtained from `L` by moving each vertex by at most `s` -/
def Close (s : ℝ) (L M : List ℂ) : Prop := M.length = L.length ∧ ∀ i, ‖poly M i - poly L i‖ ≤ s

/-- if each vertex of `L` is moved by at most `μ` times the circumradius, the polygon stays strictly convex and
counterclockwise, and its ratio is at most `γ`.  (For `μ = 0` this says that `L` itself is so.) -/
def Margin (μ γ : ℝ) (L : List ℂ) : Prop :=
  ∀ M, Close (μ * outRadius (cell L)) L M → StrictCCW M ∧ aspect (cell M) ≤ γ

/-! ### lists as periodic sequences -/

theorem poly_per (L : List ℂ) (k : ℕ) : poly L (k + L.length) = poly L k := cg_add L 0 k

theorem poly_mod (L : List ℂ) (k : ℕ) : poly L (k % L.length) = poly L k := by
  unfold poly cg; rw [Nat.mod_mod]

theorem poly_mod_succ (L : List ℂ) (k : ℕ) : poly L (k % L.length + 1) = poly L (k + 1) := cg_mod_succ L 0 k

theorem poly_congr (L : List ℂ) {a b : ℕ} (h : a % L.length = b % L.length) : poly L a = poly L b := by
  rw [← poly_mod L a, h, poly_mod]

theorem poly_lt {L : List ℂ} {k : ℕ} (hk : k < L.length) : poly L k = L[k] := by
  unfold poly cg
  rw [Nat.mod_eq_of_lt hk, List.getD_eq_getElem _ _ hk]

theorem poly_mem {L : List ℂ} (hL : 0 < L.length) (k : ℕ) : poly L k ∈ L := cg_mem hL 0 k

theorem range_poly {L : List ℂ} (hL : 0 < L.length) : range (poly L) = {z | z ∈ L} := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩; exact poly_mem hL k
  · intro hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show z ∈ L from hz)
    exact ⟨k, poly_lt hk⟩

theorem cell_eq {L : List ℂ} (hL : 0 < L.length) : cell L = hull (poly L) := by
  unfold cell hull; rw [range_poly hL]

theorem poly_map {L : List ℂ} (hL : 0 < L.length) (f : ℂ → ℂ) (k : ℕ) : poly (L.map f) k = f (poly L k) := by
  have h1 : k % L.length < L.length := Nat.mod_lt _ hL
  rw [← poly_mod L k, poly_lt h1, ← poly_mod (L.map f) k]
  simp only [List.length_map]
  rw [poly_lt (by simpa using h1), List.getElem_map]

/-! ### strict convexity -/

theorem StrictCCW.pos {L : List ℂ} (h : StrictCCW L) : 0 < L.length := by have := h.1; omega

theorem succ_mod_ne {n i : ℕ} (hn : 2 ≤ n) : (i + 1) % n ≠ i % n := by
  intro h
  have h8 : (i + 1) ≡ i [MOD n] := h
  have h9 := (Nat.modEq_iff_dvd' (Nat.le_succ i)).1 h8.symm
  rw [show i + 1 - i = 1 by omega] at h9
  have := Nat.le_of_dvd one_pos h9
  omega

theorem add_two_mod_ne {n i : ℕ} (hn : 3 ≤ n) : (i + 2) % n ≠ i % n := by
  intro h
  have h8 : (i + 2) ≡ i [MOD n] := h
  have h9 := (Nat.modEq_iff_dvd' (show i ≤ i + 2 by omega)).1 h8.symm
  rw [show i + 2 - i = 2 by omega] at h9
  have := Nat.le_of_dvd two_pos h9
  omega

theorem cross_self_left (a b : ℂ) : cross a b a = 0 := by unfold cross; ring
theorem cross_self_right (a b : ℂ) : cross a b b = 0 := by unfold cross; ring

theorem StrictCCW.convPoly {L : List ℂ} (h : StrictCCW L) : ConvPoly L.length (poly L) := by
  refine ⟨h.pos, poly_per L, fun i j => ?_, fun i => ?_⟩
  · by_cases h1 : j % L.length = i % L.length
    · rw [poly_congr L h1, cross_self_left]
    by_cases h2 : j % L.length = (i + 1) % L.length
    · rw [poly_congr L h2, cross_self_right]
    exact (h.2 i j h1 h2).le
  · exact h.2 i (i + 2) (add_two_mod_ne h.1) (succ_mod_ne (i := i + 1) (by have := h.1; omega))

/-- the vertices of a strictly convex polygon are distinct -/
theorem StrictCCW.inj {L : List ℂ} (h : StrictCCW L) : InjOn (poly L) (Finset.range L.length : Set ℕ) := by
  have key : ∀ i j, j % L.length ≠ i % L.length → poly L i ≠ poly L j := by
    intro i j hij heq
    by_cases h2 : j % L.length = (i + 1) % L.length
    · have h3 := h.2 (i + 1) i (succ_mod_ne (by have := h.1; omega)).symm (add_two_mod_ne h.1).symm
      rw [heq, poly_congr L h2, cross_self_left] at h3
      exact lt_irrefl _ h3
    · have h3 := h.2 i j hij h2
      rw [← heq, cross_self_left] at h3
      exact lt_irrefl _ h3
  intro i hi j hj hij
  simp only [Finset.coe_range, mem_Iio] at hi hj
  by_contra hne
  refine key i j ?_ hij
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  exact fun h => hne h.symm

/-- a sequence that is left of all its edges and turns left strictly at each vertex, given by its entries -/
theorem strictCCW_of_lt {L : List ℂ} (h3 : 3 ≤ L.length)
    (h : ∀ i j, i < L.length → j < L.length → j ≠ i → j ≠ (i + 1) % L.length →
      0 < cross (poly L i) (poly L (i + 1)) (poly L j)) : StrictCCW L := by
  refine ⟨h3, fun i j h1 h2 => ?_⟩
  have hp : 0 < L.length := by omega
  have := h (i % L.length) (j % L.length) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h1 (by rwa [Nat.mod_add_mod])
  rwa [poly_mod, poly_mod_succ, poly_mod] at this

/-! ### robustness -/

/-- moving the vertices by at most `η` shrinks an inscribed disk by at most `η` (no convex position is needed) -/
theorem ball_subset_of_close {v w : ℕ → ℂ} (hw : IsClosed (hull w)) {c : ℂ} {r η : ℝ}
    (hc : ∀ i, ‖w i - v i‖ ≤ η) (hr : closedBall c r ⊆ hull v) : closedBall c (r - η) ⊆ hull w := by
  intro x hx
  by_contra hxK
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_hull w) hw hxK
  have hη : 0 ≤ η := (norm_nonneg _).trans (hc 0)
  rw [mem_closedBall, dist_eq_norm] at hx
  have hrη : 0 ≤ r - η := (norm_nonneg _).trans hx
  -- the direction in which `f` grows
  set g : ℂ := ⟨f 1, f Complex.I⟩ with hg
  have hfg : ∀ z : ℂ, f z = z.re * g.re + z.im * g.im := by
    intro z
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfb : ∀ z, f z ≤ ‖g‖ * ‖z‖ := by
    intro z
    refine (le_abs_self _).trans ?_
    rw [hfg]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * g.im - z.im * g.re)]
  -- on `hull v` the functional is at most `u + ‖g‖ η`
  have h1 : ∀ z ∈ hull v, f z ≤ u + ‖g‖ * η := by
    have : hull v ⊆ {z | f z ≤ u + ‖g‖ * η} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        have h2 := hf1 _ (mem_hull w i)
        have h3 := hfb (v i - w i)
        rw [map_sub, norm_sub_rev] at h3
        have h4 := mul_le_mul_of_nonneg_left (hc i) (norm_nonneg g)
        show f (v i) ≤ u + ‖g‖ * η
        linarith
      · exact convex_halfSpace_le f.toLinearMap.isLinear _
    exact fun z hz => this hz
  -- the functional is attained up to the norm on the disk
  have h2 : f c + ‖g‖ * r ≤ u + ‖g‖ * η := by
    have hr0 : 0 ≤ r := by linarith
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · have := h1 c (hr (mem_closedBall_self hr0))
      rw [← h0] at this ⊢
      linarith
    · have hm : c + ((r / ‖g‖ : ℝ) : ℂ) * g ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
      have h5 := h1 _ (hr hm)
      rw [map_add] at h5
      have h6 : f (((r / ‖g‖ : ℝ) : ℂ) * g) = r * ‖g‖ := by
        rw [hfg]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have h7 : g.re * g.re + g.im * g.im = ‖g‖ * ‖g‖ := by
          have h8 := Complex.sq_norm g
          rw [Complex.normSq_apply] at h8
          rw [← h8, pow_two]
        have h9 : r / ‖g‖ * ‖g‖ = r := div_mul_cancel₀ _ h0.ne'
        linear_combination (r / ‖g‖) * h7 + ‖g‖ * h9
      rw [h6] at h5
      linarith
  have h3 := hfb (x - c)
  rw [map_sub] at h3
  have h4 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
  nlinarith

theorem isClosed_cell (L : List ℂ) : IsClosed (cell L) := (L.finite_toSet).isClosed_convexHull ℝ

/-- a change of the vertices by at most `η` changes a cross product by at most `4 η D + 4 η²` -/
theorem cross_perturb {a b c a' b' c' : ℂ} {η D : ℝ} (ha : ‖a' - a‖ ≤ η) (hb : ‖b' - b‖ ≤ η) (hc : ‖c' - c‖ ≤ η)
    (h1 : ‖b - a‖ ≤ D) (h2 : ‖c - a‖ ≤ D) : cross a b c - (4 * η * D + 4 * η ^ 2) ≤ cross a' b' c' := by
  have hη : 0 ≤ η := (norm_nonneg _).trans ha
  have hD : 0 ≤ D := (norm_nonneg _).trans h1
  -- the product of two plane vectors
  have hw : ∀ p q : ℂ, |p.re * q.im - p.im * q.re| ≤ ‖p‖ * ‖q‖ := by
    intro p q
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (p.re * q.re + p.im * q.im)]
  have k1 : ‖(b' - b) - (a' - a)‖ ≤ 2 * η := (norm_sub_le _ _).trans (by linarith)
  have k2 : ‖(c' - c) - (a' - a)‖ ≤ 2 * η := (norm_sub_le _ _).trans (by linarith)
  have m1 := (abs_le.1 (hw (b - a) ((c' - c) - (a' - a)))).1
  have m2 := (abs_le.1 (hw ((b' - b) - (a' - a)) (c - a))).1
  have m3 := (abs_le.1 (hw ((b' - b) - (a' - a)) ((c' - c) - (a' - a)))).1
  have n1 : ‖b - a‖ * ‖(c' - c) - (a' - a)‖ ≤ D * (2 * η) := mul_le_mul h1 k2 (norm_nonneg _) hD
  have n2 : ‖(b' - b) - (a' - a)‖ * ‖c - a‖ ≤ (2 * η) * D := mul_le_mul k1 h2 (norm_nonneg _) (by linarith)
  have n3 : ‖(b' - b) - (a' - a)‖ * ‖(c' - c) - (a' - a)‖ ≤ (2 * η) * (2 * η) :=
    mul_le_mul k1 k2 (norm_nonneg _) (by linarith)
  have e : cross a' b' c' = cross a b c
      + ((b - a).re * ((c' - c) - (a' - a)).im - (b - a).im * ((c' - c) - (a' - a)).re)
      + (((b' - b) - (a' - a)).re * (c - a).im - ((b' - b) - (a' - a)).im * (c - a).re)
      + (((b' - b) - (a' - a)).re * ((c' - c) - (a' - a)).im - ((b' - b) - (a' - a)).im * ((c' - c) - (a' - a)).re) := by
    unfold cross; simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [e]
  nlinarith

/-- the disks of a moved polygon -/
theorem robust_disks {L M : List ℂ} {c o : ℂ} {r R η : ℝ} (hc : Close η L M) (hL : 0 < L.length)
    (hin : closedBall c r ⊆ cell L) (hout : ∀ i, ‖poly L i - o‖ ≤ R) :
    closedBall c (r - η) ⊆ cell M ∧ cell M ⊆ closedBall o (R + η) := by
  have hM : 0 < M.length := by rw [hc.1]; exact hL
  have hclosed := isClosed_cell M
  rw [cell_eq hL] at hin
  rw [cell_eq hM] at hclosed ⊢
  refine ⟨ball_subset_of_close hclosed hc.2 hin, hull_subset_closedBall fun i => ?_⟩
  calc ‖poly M i - o‖ = ‖(poly M i - poly L i) + (poly L i - o)‖ := by congr 1; ring
    _ ≤ R + η := (norm_add_le _ _).trans (by linarith [hc.2 i, hout i])

theorem robust_strict {L M : List ℂ} {η Ξ D : ℝ} (hc : Close η L M) (h3 : 3 ≤ L.length)
    (hD : ∀ i j, ‖poly L i - poly L j‖ ≤ D)
    (hΞ : ∀ i j, j % L.length ≠ i % L.length → j % L.length ≠ (i + 1) % L.length →
      Ξ ≤ cross (poly L i) (poly L (i + 1)) (poly L j)) (hm : 4 * η * D + 4 * η ^ 2 < Ξ) : StrictCCW M := by
  refine ⟨by rw [hc.1]; exact h3, fun i j h1 h2 => ?_⟩
  rw [hc.1] at h1 h2
  have := cross_perturb (hc.2 i) (hc.2 (i + 1)) (hc.2 j) (hD _ _) (hD _ _)
  linarith [hΞ i j h1 h2]

/-- **Robustness** (second half of Lemma "distortion" of the paper).  `D` bounds the distances of the vertices, `Ξ` is a lower bound of
the cross products of an edge and a vertex that is not on it. -/
theorem robust {L M : List ℂ} {c o : ℂ} {r R η Ξ D : ℝ} (hL : StrictCCW L) (hc : Close η L M) (hηr : η < r)
    (hin : ∀ i, r * ‖poly L (i + 1) - poly L i‖ ≤ cross (poly L i) (poly L (i + 1)) c)
    (hout : ∀ i, ‖poly L i - o‖ ≤ R) (hD : ∀ i j, ‖poly L i - poly L j‖ ≤ D)
    (hΞ : ∀ i j, j % L.length ≠ i % L.length → j % L.length ≠ (i + 1) % L.length →
      Ξ ≤ cross (poly L i) (poly L (i + 1)) (poly L j)) (hm : 4 * η * D + 4 * η ^ 2 < Ξ) :
    StrictCCW M ∧ aspect (cell M) ≤ (R + η) / (r - η) := by
  refine ⟨robust_strict hc hL.1 hD hΞ hm, ?_⟩
  have h1 : closedBall c r ⊆ cell L := by
    rw [cell_eq hL.pos]; exact hL.convPoly.closedBall_subset hin
  obtain ⟨h2, h3⟩ := robust_disks hc hL.pos h1 hout
  refine aspect_le_of_disks (by linarith) h2 h3 (le_of_eq ?_)
  field_simp [show r - η ≠ 0 by linarith]

/-! ### similarities -/

/-- a similarity of the plane, with the factor `s` and an inverse -/
structure Sim (s : ℝ) (f g : ℂ → ℂ) : Prop where
  pos : 0 < s
  dist : ∀ x y, ‖f x - f y‖ = s * ‖x - y‖
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y

theorem Sim.symm {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) : Sim s⁻¹ g f := by
  refine ⟨inv_pos.2 h.pos, fun x y => ?_, h.right, h.left⟩
  have := h.dist (g x) (g y)
  rw [h.right, h.right] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul]

theorem Sim.image_ball {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) (c : ℂ) (r : ℝ) :
    f '' closedBall c r = closedBall (f c) (s * r) := by
  ext y
  simp only [mem_image, mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [h.dist]; exact mul_le_mul_of_nonneg_left hx h.pos.le
  · intro hy
    refine ⟨g y, ?_, h.right y⟩
    have := h.dist (g y) c
    rw [h.right] at this
    rw [this] at hy
    exact le_of_mul_le_mul_left hy h.pos

theorem Sim.image_image {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) (P : Set ℂ) : g '' (f '' P) = P := by
  rw [Set.image_image]; simp only [h.left, image_id']

open Pointwise in
theorem Sim.outRadius {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) (P : Set ℂ) :
    outRadius (f '' P) = s * outRadius P := by
  have e : {R | 0 ≤ R ∧ ∃ o, f '' P ⊆ closedBall o R} = s • {R | 0 ≤ R ∧ ∃ o, P ⊆ closedBall o R} := by
    ext R
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hR, o, ho⟩
      refine ⟨s⁻¹ * R, ⟨mul_nonneg (inv_pos.2 h.pos).le hR, g o, ?_⟩, ?_⟩
      · have := image_mono (f := g) ho
        rwa [h.image_image, h.symm.image_ball] at this
      · rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h.pos.ne', one_mul]
    · rintro ⟨R', ⟨hR, o, ho⟩, rfl⟩
      refine ⟨mul_nonneg h.pos.le hR, f o, ?_⟩
      rw [smul_eq_mul, ← h.image_ball]
      exact image_mono ho
  unfold RoundLean.outRadius
  rw [e, Real.sInf_smul_of_nonneg h.pos.le, smul_eq_mul]

open Pointwise in
theorem Sim.inRadius {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) (P : Set ℂ) :
    inRadius (f '' P) = s * inRadius P := by
  have e : {r | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ f '' P} = s • {r | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ P} := by
    ext R
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hR, o, ho⟩
      refine ⟨s⁻¹ * R, ⟨mul_nonneg (inv_pos.2 h.pos).le hR, g o, ?_⟩, ?_⟩
      · have := image_mono (f := g) ho
        rwa [h.image_image, h.symm.image_ball] at this
      · rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h.pos.ne', one_mul]
    · rintro ⟨R', ⟨hR, o, ho⟩, rfl⟩
      refine ⟨mul_nonneg h.pos.le hR, f o, ?_⟩
      rw [smul_eq_mul, ← h.image_ball]
      exact image_mono ho
  unfold RoundLean.inRadius
  rw [e, Real.sSup_smul_of_nonneg h.pos.le, smul_eq_mul]

theorem Sim.aspect {s : ℝ} {f g : ℂ → ℂ} (h : Sim s f g) (P : Set ℂ) : aspect (f '' P) = aspect P := by
  unfold RoundLean.aspect
  rw [h.outRadius, h.inRadius, mul_div_mul_left _ _ h.pos.ne']

/-- `z ↦ α z + β` -/
theorem sim_affine {α β : ℂ} (hα : α ≠ 0) : Sim ‖α‖ (fun z => α * z + β) (fun z => (z - β) / α) := by
  refine ⟨norm_pos_iff.2 hα, fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · rw [← norm_mul]; congr 1; ring
  · field_simp; ring
  · field_simp; ring

theorem sim_conj : Sim 1 (starRingEnd ℂ) (starRingEnd ℂ) := by
  refine ⟨one_pos, fun x y => ?_, Complex.conj_conj, Complex.conj_conj⟩
  rw [← map_sub, Complex.norm_conj, one_mul]

theorem image_cell_affine (L : List ℂ) (α β : ℂ) :
    cell (L.map fun z => α * z + β) = (fun z => α * z + β) '' cell L := by
  let A : ℂ →ᵃ[ℝ] ℂ := (LinearMap.mulLeft ℝ α).toAffineMap + AffineMap.const ℝ ℂ β
  have hA : (A : ℂ → ℂ) = fun z => α * z + β := by ext z; simp [A]
  unfold cell
  rw [← hA, AffineMap.image_convexHull]
  congr 1
  ext z
  simp only [mem_image, List.mem_map, mem_ofPred_eq]

theorem image_cell_conj (L : List ℂ) : cell (L.map (starRingEnd ℂ)) = (starRingEnd ℂ) '' cell L := by
  let A : ℂ →ᵃ[ℝ] ℂ := (Complex.conjAe.toLinearMap).toAffineMap
  have hA : (A : ℂ → ℂ) = starRingEnd ℂ := by ext z; simp [A]
  unfold cell
  rw [← hA, AffineMap.image_convexHull]
  congr 1
  ext z
  simp only [mem_image, List.mem_map, mem_ofPred_eq]

theorem cross_affine (α β a b c : ℂ) :
    cross (α * a + β) (α * b + β) (α * c + β) = ‖α‖ ^ 2 * cross a b c := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold cross
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

theorem StrictCCW.affine {L : List ℂ} (h : StrictCCW L) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    StrictCCW (L.map fun z => α * z + β) := by
  refine ⟨by simpa using h.1, fun i j h1 h2 => ?_⟩
  simp only [List.length_map] at h1 h2
  rw [poly_map h.pos, poly_map h.pos, poly_map h.pos, cross_affine]
  exact mul_pos (pow_pos (norm_pos_iff.2 hα) 2) (h.2 i j h1 h2)

/-- the empty list and lists with at most two vertices never have a margin -/
theorem Margin.three_le {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} (h : Margin μ γ L) : 3 ≤ L.length := by
  refine (h L ⟨rfl, fun i => ?_⟩).1.1
  rw [sub_self, norm_zero]
  refine mul_nonneg hμ (Real.sInf_nonneg ?_)
  rintro x hx; exact hx.1

theorem Margin.self {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} (h : Margin μ γ L) : StrictCCW L ∧ aspect (cell L) ≤ γ := by
  refine h L ⟨rfl, fun i => ?_⟩
  rw [sub_self, norm_zero]
  refine mul_nonneg hμ (Real.sInf_nonneg ?_)
  rintro x hx; exact hx.1

/-- the margin does not change under `z ↦ α z + β` -/
theorem Margin.affine {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} (h : Margin μ γ L) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    Margin μ γ (L.map fun z => α * z + β) := by
  intro M hM
  have h0 : 0 < L.length := by have := h.three_le hμ; omega
  have hS := sim_affine (β := β) hα
  have hM0 : 0 < M.length := by rw [hM.1, List.length_map]; exact h0
  set M' := M.map fun z => (z - β) / α with hM'
  have hMM : M = M'.map fun z => α * z + β := by
    rw [hM', List.map_map]
    conv_lhs => rw [← List.map_id M]
    apply List.map_congr_left
    intro z _
    simp only [id, Function.comp]
    field_simp; ring
  have hclose : Close (μ * outRadius (cell L)) L M' := by
    refine ⟨by rw [hM', List.length_map, hM.1, List.length_map], fun i => ?_⟩
    have h1 := hM.2 i
    rw [image_cell_affine, hS.outRadius, poly_map h0] at h1
    rw [hM', poly_map hM0]
    have e : poly M i - (α * poly L i + β) = α * ((poly M i - β) / α - poly L i) := by field_simp; ring
    rw [e, norm_mul] at h1
    have h2 : ‖α‖ * ‖(poly M i - β) / α - poly L i‖ ≤ ‖α‖ * (μ * outRadius (cell L)) := by linarith
    exact le_of_mul_le_mul_left h2 hS.pos
  obtain ⟨h1, h2⟩ := h M' hclose
  rw [hMM]
  refine ⟨h1.affine hα β, ?_⟩
  rwa [image_cell_affine, hS.aspect]

/-! ### reversing and rotating the list -/

theorem poly_rotate {L : List ℂ} (hL : 0 < L.length) (m k : ℕ) : poly (L.rotate m) k = poly L (k + m) := by
  have h1 : k % L.length < L.length := Nat.mod_lt _ hL
  rw [← poly_mod (L.rotate m), List.length_rotate, poly_lt (by rwa [List.length_rotate]), List.getElem_rotate,
    ← poly_mod L (k + m), poly_lt (Nat.mod_lt _ hL)]
  congr 1
  rw [Nat.mod_add_mod]

theorem poly_reverse {L : List ℂ} (hL : 0 < L.length) {k m : ℕ} (h : (k + m + 1) % L.length = 0) :
    poly L.reverse k = poly L m := by
  have h1 : k % L.length < L.length := Nat.mod_lt _ hL
  rw [← poly_mod L.reverse, List.length_reverse, poly_lt (by rwa [List.length_reverse]), List.getElem_reverse,
    ← poly_mod L m, poly_lt (Nat.mod_lt _ hL)]
  congr 1
  have h2 : m % L.length < L.length := Nat.mod_lt _ hL
  have h3 : (k % L.length + m % L.length + 1) % L.length = 0 := by
    rw [← h]; exact ((Nat.mod_modEq k _).add (Nat.mod_modEq m _)).add_right 1
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h3
  have h4 : t = 1 := by
    have h5 : t < 2 := by
      by_contra hc
      have : L.length * 2 ≤ L.length * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have h6 : t ≠ 0 := by rintro rfl; omega
    omega
  subst h4
  omega

theorem cell_rotate (L : List ℂ) (m : ℕ) : cell (L.rotate m) = cell L := by
  unfold cell; congr 1; ext z; simp

theorem cell_reverse (L : List ℂ) : cell L.reverse = cell L := by
  unfold cell; congr 1; ext z; simp

theorem StrictCCW.rotate {L : List ℂ} (h : StrictCCW L) (m : ℕ) : StrictCCW (L.rotate m) := by
  refine ⟨by rw [List.length_rotate]; exact h.1, fun i j h1 h2 => ?_⟩
  rw [List.length_rotate] at h1 h2
  rw [poly_rotate h.pos, poly_rotate h.pos, poly_rotate h.pos, show i + 1 + m = i + m + 1 by ring]
  refine h.2 _ _ (fun h3 => h1 ?_) (fun h3 => h2 ?_)
  · exact Nat.ModEq.add_right_cancel' m h3
  · exact Nat.ModEq.add_right_cancel' m (h3.trans (by rw [show i + m + 1 = i + 1 + m by ring]))

/-- a reflection reverses the orientation -/
theorem StrictCCW.conj_reverse {L : List ℂ} (h : StrictCCW L) : StrictCCW (L.map (starRingEnd ℂ)).reverse := by
  have hp := h.pos
  have hp' : 0 < (L.map (starRingEnd ℂ)).length := by simpa using hp
  refine ⟨by simpa using h.1, fun i j h1 h2 => ?_⟩
  simp only [List.length_reverse, List.length_map] at h1 h2
  set n := L.length with hn
  -- the opposite numbers
  have hex : ∀ k, ∃ m, (k + m + 1) % n = 0 := fun k => ⟨(k + 1) * n - (k + 1), by
    have : k + 1 ≤ (k + 1) * n := Nat.le_mul_of_pos_right _ hp
    rw [show k + ((k + 1) * n - (k + 1)) + 1 = (k + 1) * n by omega, Nat.mul_mod_left]⟩
  obtain ⟨a, ha⟩ := hex (i + 1)
  obtain ⟨b, hb⟩ := hex j
  have ha' : (i + (a + 1) + 1) % n = 0 := by rw [← ha]; congr 1; ring
  rw [poly_reverse hp' (m := a + 1) (by simpa using ha'), poly_reverse hp' (m := a) (by simpa using ha),
    poly_reverse hp' (m := b) (by simpa using hb), poly_map hp, poly_map hp, poly_map hp]
  have e : ∀ x y z : ℂ, cross (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) = cross y x z := by
    intro x y z; unfold cross; simp only [Complex.conj_re, Complex.conj_im]; ring
  rw [e]
  refine h.2 a b (fun h3 => h2 ?_) (fun h3 => h1 ?_)
  · -- b ≡ a gives j ≡ i + 1
    have h4 : j + b + 1 ≡ i + 1 + a + 1 [MOD n] := hb.trans ha.symm
    have h5 : j + (b + 1) ≡ (i + 1) + (b + 1) [MOD n] := by
      refine (by simpa [Nat.add_assoc] using h4 : j + (b + 1) ≡ (i + 1) + (a + 1) [MOD n]).trans ?_
      exact Nat.ModEq.add_left _ (Nat.ModEq.add_right 1 (Eq.symm h3))
    exact Nat.ModEq.add_right_cancel' _ h5
  · have h4 : j + b + 1 ≡ i + (a + 1) + 1 [MOD n] := hb.trans ha'.symm
    have h5 : j + (b + 1) ≡ i + (b + 1) [MOD n] := by
      refine (by simpa [Nat.add_assoc] using h4 : j + (b + 1) ≡ i + (a + 1 + 1) [MOD n]).trans ?_
      exact Nat.ModEq.add_left _ (Nat.ModEq.add_right 1 (Eq.symm h3))
    exact Nat.ModEq.add_right_cancel' _ h5

theorem Margin.rotate {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} (h : Margin μ γ L) (m : ℕ) : Margin μ γ (L.rotate m) := by
  intro M hM
  have h0 : 0 < L.length := by have := h.three_le hμ; omega
  have hl : M.length = L.length := by rw [hM.1, List.length_rotate]
  have hM0 : 0 < M.length := by omega
  -- rotate back
  obtain ⟨m', hm'⟩ : ∃ m', (m' + m) % L.length = 0 := ⟨m * L.length - m, by
    have : m ≤ m * L.length := Nat.le_mul_of_pos_right _ h0
    rw [Nat.sub_add_cancel this, Nat.mul_mod_left]⟩
  have hclose : Close (μ * outRadius (cell L)) L (M.rotate m') := by
    refine ⟨by rw [List.length_rotate, hl], fun i => ?_⟩
    have h1 := hM.2 (i + m')
    rw [cell_rotate, poly_rotate h0] at h1
    rw [poly_rotate hM0]
    have h2 : poly L (i + m' + m) = poly L i := poly_congr L (by
      rw [Nat.add_assoc, Nat.add_mod, hm', add_zero, Nat.mod_mod])
    rwa [h2] at h1
  obtain ⟨h1, h2⟩ := h _ hclose
  have h3 : M = (M.rotate m').rotate m := by
    rw [List.rotate_rotate, ← List.rotate_mod, hl, hm', List.rotate_zero]
  rw [cell_rotate] at h2
  refine ⟨?_, h2⟩
  rw [h3]; exact h1.rotate m

theorem Margin.conj_reverse {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} (h : Margin μ γ L) :
    Margin μ γ (L.map (starRingEnd ℂ)).reverse := by
  intro M hM
  have h0 : 0 < L.length := by have := h.three_le hμ; omega
  have h0' : 0 < (L.map (starRingEnd ℂ)).length := by simpa using h0
  have hl : M.length = L.length := by rw [hM.1]; simp
  have hM0 : 0 < M.length := by omega
  have hM0' : 0 < (M.map (starRingEnd ℂ)).length := by simpa using hM0
  have hclose : Close (μ * outRadius (cell L)) L (M.map (starRingEnd ℂ)).reverse := by
    refine ⟨by simp [hl], fun i => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, (i + m + 1) % L.length = 0 := ⟨(i + 1) * L.length - (i + 1), by
      have : i + 1 ≤ (i + 1) * L.length := Nat.le_mul_of_pos_right _ h0
      rw [show i + ((i + 1) * L.length - (i + 1)) + 1 = (i + 1) * L.length by omega, Nat.mul_mod_left]⟩
    have hm' : (m + i + 1) % L.length = 0 := by rw [← hm]; congr 1; ring
    have h1 := hM.2 m
    rw [cell_reverse, image_cell_conj, sim_conj.outRadius, one_mul, poly_reverse h0' (m := i) (by simpa using hm'),
      poly_map h0] at h1
    rw [poly_reverse hM0' (m := m) (by simpa [hl] using hm), poly_map hM0, ← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h1
  obtain ⟨h1, h2⟩ := h _ hclose
  have h3 : M = (((M.map (starRingEnd ℂ)).reverse).map (starRingEnd ℂ)).reverse := by
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    conv_lhs => rw [← List.map_id M]
    apply List.map_congr_left
    intro z _; simp
  refine ⟨by rw [h3]; exact h1.conj_reverse, ?_⟩
  rw [cell_reverse, image_cell_conj, sim_conj.aspect] at h2
  exact h2

end RoundLean
