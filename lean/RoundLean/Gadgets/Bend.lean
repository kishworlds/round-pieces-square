/-
A bend of the boundary with a small angle keeps the cells of the gadgets: under `z ↦ z^(1+b)` with small `|b|` the vertices of a cell
in the closed upper half plane move by at most `π|b|` times the circumradius, up to a similarity.
-/
import RoundLean.Gadgets.BendInequalities
import RoundLean.Gadgets.Margin

open Metric Set

namespace RoundLean

/-! ### the power with exponent `1 + b` moves the vertices only a little -/

/-- the quotient of two points of the closed upper half plane, in polar form -/
theorem eq_mul_exp_of_ne {o y : ℂ} (ho : o ≠ 0) (hy : y ≠ 0) :
    Complex.log y = Complex.log o + ((Real.log (‖y‖ / ‖o‖) : ℝ) + ((y.arg - o.arg : ℝ) : ℂ) * Complex.I) := by
  rw [Real.log_div (norm_pos_iff.2 hy).ne' (norm_pos_iff.2 ho).ne', Complex.log, Complex.log]
  push_cast; ring

/-- **The bend moves a vertex only a little**, for one point `y`: `o` is a point of the closed upper half plane with `|y| ≤ |o|`, and the bend has the angle
`τ = π b`.  Mathlib's powers use the argument in `(-π, π]`, which is `[0, π]` here, and `0^(1+b) = 0`. -/
theorem bend_point {b : ℝ} (hb : -(1 / 3) ≤ b) {o y : ℂ} (ho : o ≠ 0) (hoi : 0 ≤ o.im) (hyi : 0 ≤ y.im) (h : ‖y‖ ≤ ‖o‖) :
    ‖y ^ ((1 + b : ℝ) : ℂ) - o ^ (b : ℂ) * y‖ ≤ Real.pi / 2 * |b| * ‖o ^ (b : ℂ)‖ * ‖y - o‖ := by
  by_cases hy : y = 0
  · have : ((1 + b : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have : (1 + b : ℝ) = 0 := by exact_mod_cast h0
      linarith
    rw [hy, Complex.zero_cpow this, mul_zero, sub_zero, norm_zero]
    positivity
  have ho0 := norm_pos_iff.2 ho
  have hy0 := norm_pos_iff.2 hy
  set r := ‖y‖ / ‖o‖ with hr
  set φ := y.arg - o.arg with hφ
  have hr0 : 0 < r := div_pos hy0 ho0
  have hr1 : r ≤ 1 := (div_le_one ho0).2 h
  have hφ1 : |φ| ≤ Real.pi := by
    have a1 := Complex.arg_nonneg_iff.2 hoi
    have a2 := Complex.arg_nonneg_iff.2 hyi
    rw [abs_le]; constructor <;> linarith [Complex.arg_le_pi o, Complex.arg_le_pi y]
  have hlog := eq_mul_exp_of_ne ho hy
  have e1 : y = o * polarPow r φ 1 := by
    rw [polarPow_eq_exp hr0, Complex.ofReal_one, one_mul]
    conv_lhs => rw [← Complex.exp_log hy, hlog, Complex.exp_add, Complex.exp_log ho]
  have e2 : y ^ (b : ℂ) = o ^ (b : ℂ) * polarPow r φ b := by
    rw [polarPow_eq_exp hr0, Complex.cpow_def_of_ne_zero hy, Complex.cpow_def_of_ne_zero ho, hlog, add_mul, Complex.exp_add,
      mul_comm (b : ℂ) (_ + _)]
  have e3 : y ^ ((1 + b : ℝ) : ℂ) - o ^ (b : ℂ) * y = o ^ (b : ℂ) * y * (polarPow r φ b - 1) := by
    rw [Complex.ofReal_add, Complex.cpow_add _ _ hy, Complex.ofReal_one, Complex.cpow_one, e2]; ring
  have e4 : ‖y - o‖ = ‖o‖ * ‖polarPow r φ 1 - 1‖ := by
    rw [← norm_mul, mul_sub, mul_one, ← e1]
  have e5 : ‖y‖ = ‖o‖ * r := by rw [hr]; field_simp
  rw [e3, norm_mul, norm_mul, e4, e5]
  have := mul_le_mul_of_nonneg_left (K1 hr0 hr1 hφ1 hb) (mul_nonneg (norm_nonneg (o ^ (b : ℂ))) ho0.le)
  calc _ = ‖o ^ (b : ℂ)‖ * ‖o‖ * (r * ‖polarPow r φ b - 1‖) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-! ### distances and the circumradius -/

/-- two points of a bounded set have at most the distance `2 · outRadius` -/
theorem dist_le_two_outRadius {P : Set ℂ} (hP : Bornology.IsBounded P) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) :
    ‖x - y‖ ≤ 2 * outRadius P := by
  have h1 : ‖x - y‖ / 2 ≤ outRadius P := by
    apply le_csInf
    · obtain ⟨R, hR⟩ := hP.subset_closedBall 0
      refine ⟨max 0 R, le_max_left _ _, 0, hR.trans (closedBall_subset_closedBall (le_max_right _ _))⟩
    · rintro R ⟨_, o, hR⟩
      have h2 := hR hx
      have h3 := hR hy
      rw [mem_closedBall, dist_eq_norm] at h2 h3
      have h4 := norm_sub_le (x - o) (y - o)
      rw [sub_sub_sub_cancel_right] at h4
      linarith
  linarith

theorem isBounded_cell (L : List ℂ) : Bornology.IsBounded (cell L) :=
  (isBounded_convexHull (s := {z | z ∈ L})).2 L.finite_toSet.isBounded

theorem poly_dist_le {T : List ℂ} (hT : 0 < T.length) (i j : ℕ) : ‖poly T i - poly T j‖ ≤ 2 * outRadius (cell T) :=
  dist_le_two_outRadius (isBounded_cell T) (subset_convexHull ℝ _ (poly_mem hT i)) (subset_convexHull ℝ _ (poly_mem hT j))

theorem outRadius_nonneg (P : Set ℂ) : 0 ≤ outRadius P := Real.sInf_nonneg fun _ h => h.1

/-- a vertex with the largest absolute value after the shift by `s` -/
theorem exists_farthest {T : List ℂ} (hT : 0 < T.length) (s : ℂ) : ∃ k, ∀ i, ‖poly T i + s‖ ≤ ‖poly T k + s‖ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.range T.length) (fun i => ‖poly T i + s‖) ⟨0, Finset.mem_range.2 hT⟩
  refine ⟨k, fun i => ?_⟩
  have := hk (i % T.length) (Finset.mem_range.2 (Nat.mod_lt _ hT))
  simpa only [poly_mod] using this

/-- **The bend moves the vertices only a little**, for a polygon: all vertices in the closed upper half plane, `o` a vertex with the largest absolute value.
The power `z ↦ z^(1+b)` moves the vertices from the similar polygon `o^b T` by at most `|τ| = π|b|` times its circumradius. -/
theorem bend_polygon {b : ℝ} (hb : -(1 / 3) ≤ b) {T : List ℂ} (hT : 0 < T.length) (him : ∀ z ∈ T, 0 ≤ z.im) {k : ℕ}
    (hk : ∀ i, ‖poly T i‖ ≤ ‖poly T k‖) (ho : poly T k ≠ 0) (i : ℕ) :
    ‖poly (T.map fun z => z ^ ((1 + b : ℝ) : ℂ)) i - poly T k ^ (b : ℂ) * poly T i‖
      ≤ Real.pi * |b| * (‖poly T k ^ (b : ℂ)‖ * outRadius (cell T)) := by
  rw [poly_map hT]
  have h1 := bend_point hb ho (him _ (poly_mem hT k)) (him _ (poly_mem hT i)) (hk i)
  have h2 := poly_dist_le hT i k
  refine h1.trans ?_
  calc _ ≤ Real.pi / 2 * |b| * ‖poly T k ^ (b : ℂ)‖ * (2 * outRadius (cell T)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ### cells near a bend -/

/-- the list of the points `Φ (δ (z + s))`, for the vertices `z` of `T` -/
noncomputable def bendImage (Φ : ℂ → ℂ) (δ s : ℝ) (T : List ℂ) : List ℂ := T.map fun z => Φ (δ * (z + s))

/-- **Cells near a bend.**  Near a bend, `Φ z = p + Λ z^(1+b) (1 + E z)` on the half disk `|z| ≤ ρ`, `Im z ≥ 0`, with `|E| ≤ 1/2` there
and `E` Lipschitz with the constant `K`.  If the vertices of `δ (T + s)` lie in the half disk, their images are, up to
`π|b| + 4Kρ` times the circumradius, those of a similarity `z ↦ α z + β`. -/
theorem bend_corollary {b : ℝ} (hb : -(1 / 3) ≤ b) {Φ E : ℂ → ℂ} {p Λ : ℂ} (hΛ : Λ ≠ 0) {ρ K : ℝ}
    (hΦ : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → Φ z = p + Λ * z ^ ((1 + b : ℝ) : ℂ) * (1 + E z))
    (hE : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → ‖E z‖ ≤ 1 / 2)
    (hK : ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → 0 ≤ w.im → ‖w‖ ≤ ρ → ‖E z - E w‖ ≤ K * ‖z - w‖)
    {T : List ℂ} (hT : 0 < T.length) (hne : ∃ i j, poly T i ≠ poly T j) {δ s : ℝ} (hδ : 0 < δ)
    (him : ∀ z ∈ T, 0 ≤ z.im) (hρ : ∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ i, ‖poly (bendImage Φ δ s T) i - (α * poly T i + β)‖
      ≤ (Real.pi * |b| + 4 * K * ρ) * (‖α‖ * outRadius (cell T)) := by
  obtain ⟨k, hk⟩ := exists_farthest hT (s : ℂ)
  set y : ℕ → ℂ := fun i => (δ : ℂ) * (poly T i + s) with hy
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hyi : ∀ i, 0 ≤ (y i).im := by
    intro i
    have := him _ (poly_mem hT i)
    simp only [hy, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]
    positivity
  have hyρ : ∀ i, ‖y i‖ ≤ ρ := fun i => hρ _ (poly_mem hT i)
  have hyk : ∀ i, ‖y i‖ ≤ ‖y k‖ := by
    intro i
    simp only [hy, norm_mul]
    exact mul_le_mul_of_nonneg_left (hk i) (norm_nonneg _)
  have hyd : ∀ i, ‖y i - y k‖ ≤ δ * (2 * outRadius (cell T)) := by
    intro i
    have e : y i - y k = (δ : ℂ) * (poly T i - poly T k) := by simp only [hy]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (poly_dist_le hT i k) hδ.le
  -- the farthest point is not zero
  have ho : y k ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hne
    have hz : ∀ i, poly T i + s = 0 := by
      intro i
      have h1 := hyk i
      rw [h0, norm_zero] at h1
      exact (mul_eq_zero.1 (norm_le_zero_iff.1 h1)).resolve_left hδC
    apply hij
    have h1 := hz i
    have h2 := hz j
    linear_combination h1 - h2
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK (y k) 0 (hyi k) (hyρ k) (by simp) (by simpa using (norm_nonneg _).trans (hyρ k)))
    rw [sub_zero] at h1
    exact nonneg_of_mul_nonneg_left h1 (norm_pos_iff.2 ho)
  have hR := outRadius_nonneg (cell T)
  -- the factor `1 + E (y k)`
  have hE1 : 1 / 2 ≤ ‖1 + E (y k)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-E (y k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h1
    linarith [hE _ (hyi k) (hyρ k)]
  have hob : (y k) ^ (b : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ho]; exact Complex.exp_ne_zero _
  have hE0 : 1 + E (y k) ≠ 0 := norm_pos_iff.1 (by linarith)
  set α := Λ * (y k) ^ (b : ℂ) * (1 + E (y k)) * δ with hα
  refine ⟨α, p + α * s, mul_ne_zero (mul_ne_zero (mul_ne_zero hΛ hob) hE0) hδC, fun i => ?_⟩
  have e0 : poly (bendImage Φ δ s T) i = p + Λ * (y i) ^ ((1 + b : ℝ) : ℂ) * (1 + E (y i)) := by
    unfold bendImage
    rw [poly_map hT, ← hΦ _ (hyi i) (hyρ i)]
  have e1 : poly (bendImage Φ δ s T) i - (α * poly T i + (p + α * s))
      = Λ * ((y i ^ ((1 + b : ℝ) : ℂ) - (y k) ^ (b : ℂ) * y i) * (1 + E (y k)) + y i ^ ((1 + b : ℝ) : ℂ) * (E (y i) - E (y k))) := by
    rw [e0, hα]; simp only [hy]; ring
  have hα' : ‖α‖ = ‖Λ‖ * ‖(y k) ^ (b : ℂ)‖ * ‖1 + E (y k)‖ * δ := by
    rw [hα, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  -- first term
  have t1 : ‖y i ^ ((1 + b : ℝ) : ℂ) - (y k) ^ (b : ℂ) * y i‖ ≤ Real.pi * |b| * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) := by
    refine (bend_point hb ho (hyi k) (hyi i) (hyk i)).trans ?_
    calc _ ≤ Real.pi / 2 * |b| * ‖(y k) ^ (b : ℂ)‖ * (δ * (2 * outRadius (cell T))) :=
          mul_le_mul_of_nonneg_left (hyd i) (by positivity)
      _ = _ := by ring
  -- second term
  have t2 : ‖y i ^ ((1 + b : ℝ) : ℂ)‖ ≤ ‖(y k) ^ (b : ℂ)‖ * ρ := by
    rw [Complex.norm_cpow_real, Complex.norm_cpow_real]
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hyk i) (show 0 ≤ 1 + b by linarith)
    rw [Real.rpow_add (norm_pos_iff.2 ho), Real.rpow_one, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hyρ k) (Real.rpow_nonneg (norm_nonneg _) _))
  have t3 : ‖E (y i) - E (y k)‖ ≤ K * (δ * (2 * outRadius (cell T))) :=
    (hK _ _ (hyi i) (hyρ i) (hyi k) (hyρ k)).trans (mul_le_mul_of_nonneg_left (hyd i) hK0)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hyρ k)
  have t4 : ‖y i ^ ((1 + b : ℝ) : ℂ)‖ * ‖E (y i) - E (y k)‖ ≤ ‖(y k) ^ (b : ℂ)‖ * ρ * (K * (δ * (2 * outRadius (cell T)))) :=
    mul_le_mul t2 t3 (norm_nonneg _) (by positivity)
  have t5 : ‖y i ^ ((1 + b : ℝ) : ℂ) - (y k) ^ (b : ℂ) * y i‖ * ‖1 + E (y k)‖
      ≤ Real.pi * |b| * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) * ‖1 + E (y k)‖ :=
    mul_le_mul_of_nonneg_right t1 (norm_nonneg _)
  have t6 : ‖(y k) ^ (b : ℂ)‖ * ρ * (K * (δ * (2 * outRadius (cell T))))
      ≤ 4 * K * ρ * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) * ‖1 + E (y k)‖ := by
    have h0 : 0 ≤ 4 * K * ρ * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) := by positivity
    have := mul_le_mul_of_nonneg_left hE1 h0
    linarith
  rw [e1, norm_mul, hα']
  have t7 := norm_add_le ((y i ^ ((1 + b : ℝ) : ℂ) - (y k) ^ (b : ℂ) * y i) * (1 + E (y k)))
    (y i ^ ((1 + b : ℝ) : ℂ) * (E (y i) - E (y k)))
  rw [norm_mul, norm_mul] at t7
  calc _ ≤ ‖Λ‖ * (Real.pi * |b| * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) * ‖1 + E (y k)‖
        + 4 * K * ρ * ‖(y k) ^ (b : ℂ)‖ * (δ * outRadius (cell T)) * ‖1 + E (y k)‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = _ := by ring

/-- a function with `|E'| ≤ K` on a disk is Lipschitz there -/
theorem lipschitz_of_deriv {E : ℂ → ℂ} {ρ K : ℝ} (hd : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ E z)
    (hK : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖deriv E z‖ ≤ K) (z w : ℂ) (_ : 0 ≤ z.im) (hz : ‖z‖ ≤ ρ) (_ : 0 ≤ w.im) (hw : ‖w‖ ≤ ρ) :
    ‖E z - E w‖ ≤ K * ‖z - w‖ :=
  (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le hd hK (by simpa using hw) (by simpa using hz)

/-! ### the cells of the gadgets -/

theorem StrictCCW.exists_ne {T : List ℂ} (h : StrictCCW T) : ∃ i j, poly T i ≠ poly T j := by
  have h3 := h.1
  refine ⟨0, 1, fun h' => ?_⟩
  have := h.inj (by simp; omega) (by simp; omega) h'
  omega

/-- near a bend with `|τ| = π|b| ≤ 1/2000`, inside the radius `ρ` with `4Kρ ≤ 1/2000`, every cell of a gadget (moved along the wall
by a real number `s`, and scaled by `δ`) has a strictly convex image of ratio less than `1.2886` -/
theorem bend_gadget {b : ℝ} (hb : Real.pi * |b| ≤ 1 / 2000) {Φ E : ℂ → ℂ} {p Λ : ℂ} (hΛ : Λ ≠ 0) {ρ K : ℝ}
    (hΦ : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → Φ z = p + Λ * z ^ ((1 + b : ℝ) : ℂ) * (1 + E z))
    (hE : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → ‖E z‖ ≤ 1 / 2)
    (hK : ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ → 0 ≤ w.im → ‖w‖ ≤ ρ → ‖E z - E w‖ ≤ K * ‖z - w‖) (hKρ : 4 * K * ρ ≤ 1 / 2000)
    {T : List ℂ} (hT : IsGadgetCell T) {δ s : ℝ} (hδ : 0 < δ)
    (him : ∀ z ∈ T, 0 ≤ z.im) (hρ : ∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ) :
    StrictCCW (bendImage Φ δ s T) ∧ aspect (cell (bendImage Φ δ s T)) < 1.2886 := by
  have hs := (gadget_ratio hT).1
  have hb' : -(1 / 3) ≤ b := by
    have h1 := neg_abs_le b
    have h2 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg b)
    linarith
  obtain ⟨α, β, hα, h⟩ := bend_corollary hb' hΛ hΦ hE hK hs.pos hs.exists_ne hδ him hρ
  refine gadget_margin_similar hT hα β (by unfold bendImage; rw [List.length_map]) fun i => (h i).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (outRadius_nonneg _))

/-- the same with an `E` that is holomorphic at the bend and vanishes there: some radius `ρ` works for all cells, all `s` and `δ` -/
theorem bend_gadget_exists {b : ℝ} (hb : Real.pi * |b| ≤ 1 / 2000) {Φ E : ℂ → ℂ} {p Λ : ℂ} (hΛ : Λ ≠ 0)
    (hEa : AnalyticAt ℂ E 0) (hE0 : E 0 = 0)
    (hΦ : ∀ᶠ z in nhdsWithin (0 : ℂ) {z | 0 ≤ z.im}, Φ z = p + Λ * z ^ ((1 + b : ℝ) : ℂ) * (1 + E z)) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → (∀ z ∈ T, 0 ≤ z.im) → ∀ δ s : ℝ, 0 < δ → (∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ) →
      StrictCCW (bendImage Φ δ s T) ∧ aspect (cell (bendImage Φ δ s T)) < 1.2886 := by
  set K := ‖deriv E 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have ev1 : ∀ᶠ z in nhds (0 : ℂ), ‖E z‖ ≤ 1 / 2 := by
    have h1 : Filter.Tendsto (fun z => ‖E z‖) (nhds 0) (nhds 0) := by
      have := hEa.continuousAt.norm.tendsto
      rwa [hE0, norm_zero] at this
    exact (h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).mono fun _ h => h.le
  have ev2 : ∀ᶠ z in nhds (0 : ℂ), ‖deriv E z‖ ≤ K :=
    (hEa.deriv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖deriv E 0‖ < K by linarith))).mono fun _ h => h.le
  have ev3 : ∀ᶠ z in nhds (0 : ℂ), DifferentiableAt ℂ E z := hEa.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have ev4 := eventually_nhdsWithin_iff.1 hΦ
  obtain ⟨ρ₀, hρ₀, hall⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and (ev3.and ev4)))
  set ρ := min (ρ₀ / 2) (1 / (8000 * K)) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hin : ∀ z : ℂ, ‖z‖ ≤ ρ → z ∈ ball (0 : ℂ) ρ₀ := by
    intro z hz
    rw [mem_ball_zero_iff]
    have := min_le_left (ρ₀ / 2) (1 / (8000 * K))
    linarith
  refine ⟨ρ, hρ0, fun T hT him δ s hδ hTρ => ?_⟩
  refine bend_gadget (K := K) hb hΛ (fun z h1 h2 => (hall z (hin z h2)).2.2.2 h1) (fun z _ h2 => (hall z (hin z h2)).1)
    (lipschitz_of_deriv (fun z hz => (hall z (hin z (by simpa using hz))).2.2.1)
      (fun z hz => (hall z (hin z (by simpa using hz))).2.1)) ?_ hT hδ him hTρ
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (ρ₀ / 2) (1 / (8000 * K))) (show 0 ≤ 4 * K by positivity)
  have e : 4 * K * (1 / (8000 * K)) = 1 / 2000 := by field_simp; norm_num
  linarith

/-- the cells of the strip lie in the closed upper half plane -/
theorem strip_upper {c : SC} (hc : c.Valid) : ∀ z ∈ c.poly, 0 ≤ z.im := by
  intro z hz
  unfold SC.poly at hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hz
  exact SV.pos_im_nonneg w

end RoundLean
