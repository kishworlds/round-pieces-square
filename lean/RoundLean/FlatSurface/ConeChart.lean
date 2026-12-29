/-
A cone chart is a flat map on each half plane `Re Z > 0` of the unrolled cone; the transition between a flat model chart and a cone chart,
with the lattice.
-/
import RoundLean.FlatSurface.FlatCharts

open Metric Set Filter Topology

namespace RoundLean

theorem e7_int (k : ℤ) : e7 (k : ZMod 7) = Complex.exp ((2 * Real.pi * k / 7 : ℝ) * Complex.I) := by
  have h1 : (((k : ZMod 7).val : ℕ) : ℤ) = k % 7 := ZMod.val_intCast k
  have h2 : k = 7 * (k / 7) + ((k : ZMod 7).val : ℤ) := by rw [h1]; exact (Int.mul_ediv_add_emod k 7).symm
  have h3 : (k : ℝ) = 7 * ((k / 7 : ℤ) : ℝ) + ((k : ZMod 7).val : ℝ) := by exact_mod_cast h2
  unfold e7
  rw [h3]
  have : ((2 * Real.pi * (7 * ((k / 7 : ℤ) : ℝ) + ((k : ZMod 7).val : ℝ)) / 7 : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((k : ZMod 7).val : ℝ) / 7 : ℝ) : ℂ) * Complex.I + ((k / 7 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem e7_pow (s : ZMod 7) : e7 s ^ 7 = 1 := by
  unfold e7
  rw [← Complex.exp_natCast_mul]
  have : ((7 : ℕ) : ℂ) * (((2 * Real.pi * s.val / 7 : ℝ) : ℂ) * Complex.I) = ((s.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem norm_e7 (s : ZMod 7) : ‖e7 s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_pow67 (Z : ℂ) : ‖Z ^ (6 / 7 : ℂ)‖ = ‖Z‖ ^ (6 / 7 : ℝ) := by
  have : (6 / 7 : ℂ) = ((6 / 7 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_cpow_real]

theorem pow67_lt {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) : x ^ (6 / 7 : ℝ) < ρ ↔ x < ρ ^ (7 / 6 : ℝ) := by
  have h1 : (x ^ (6 / 7 : ℝ)) ^ (7 / 6 : ℝ) = x := by rw [← Real.rpow_mul hx]; norm_num
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hρ (show (0 : ℝ) < 7 / 6 by norm_num), h1]

/-- a half disk of the unrolled cone -/
noncomputable def halfCone (ρ : ℝ) : Set ℂ := {Z | 0 < Z.re} ∩ ball 0 (ρ ^ (7 / 6 : ℝ))

theorem mem_halfCone {ρ : ℝ} (hρ : 0 ≤ ρ) {Z : ℂ} : Z ∈ halfCone ρ ↔ 0 < Z.re ∧ ‖Z‖ ^ (6 / 7 : ℝ) < ρ := by
  rw [halfCone, mem_inter_iff, mem_ball_zero_iff, pow67_lt (norm_nonneg Z) hρ]; rfl

/-- a cone chart is flat on each half disk of the unrolled cone -/
theorem cone_flat {R χ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : DifferentiableOn ℂ χ (ball 0 ρ))
    (hf : ∀ w ∈ ball (0 : ℂ) ρ, deriv χ w ^ 6 * R (χ w) = (7 / 6) ^ 6 * w) (s : ZMod 7) :
    FlatMap R (halfCone ρ) fun Z => χ (e7 s * Z ^ (6 / 7 : ℂ)) := by
  have hin : ∀ Z ∈ halfCone ρ, e7 s * Z ^ (6 / 7 : ℂ) ∈ ball (0 : ℂ) ρ := by
    intro Z hZ
    rw [mem_ball_zero_iff, norm_mul, norm_e7, one_mul, norm_pow67]
    exact ((mem_halfCone hρ).1 hZ).2
  have hder : ∀ Z ∈ halfCone ρ, HasDerivAt (fun Z => χ (e7 s * Z ^ (6 / 7 : ℂ)))
      (deriv χ (e7 s * Z ^ (6 / 7 : ℂ)) * (e7 s * ((6 / 7) * Z ^ ((6 / 7 : ℂ) - 1)))) Z := by
    intro Z hZ
    have h1 := ((hasDerivAt_id Z).cpow_const (c := (6 / 7 : ℂ)) (Or.inl hZ.1)).const_mul (e7 s)
    simp only [id, mul_one] at h1
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds (hin Z hZ))).hasDerivAt).comp Z h1
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball,
    fun Z hZ => (hder Z hZ).differentiableAt.differentiableWithinAt, fun Z hZ => ?_⟩
  have h0 : Z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using hZ.1)
  have h1 := hf _ (hin Z hZ)
  have h2 : (Z ^ ((6 / 7 : ℂ) - 1)) ^ 6 * Z ^ (6 / 7 : ℂ) = 1 := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ h0]
    push_cast
    norm_num
  rw [(hder Z hZ).deriv]
  simp only [mul_pow]
  linear_combination (e7 s ^ 6 * (6 / 7) ^ 6 * (Z ^ ((6 / 7 : ℂ) - 1)) ^ 6) * h1 + e7 s ^ 7 * h2 + e7_pow s

/-- each point of the cone is near the middle of one of the seven half planes -/
theorem cone_branch {w : ℂ} (hw : w ≠ 0) : ∃ (s : ZMod 7) (Z : ℂ), ‖Z‖ = ‖w‖ ^ (7 / 6 : ℝ) ∧ |Z.arg| ≤ Real.pi / 6 ∧
    w = e7 s * Z ^ (6 / 7 : ℂ) := by
  have hpi := Real.pi_pos
  set x : ℝ := 7 * w.arg / (2 * Real.pi) with hx
  set k : ℤ := round x with hk
  set φ : ℝ := 7 / 6 * (w.arg - 2 * Real.pi * k / 7) with hφ
  have e1 : φ = (x - k) * (Real.pi / 3) := by rw [hφ, hx]; field_simp; ring
  have h1 : |φ| ≤ Real.pi / 6 := by
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
    have := abs_sub_round x
    nlinarith
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  set L : ℂ := ((Real.log ‖w‖ * (7 / 6) : ℝ) : ℂ) + (φ : ℂ) * Complex.I with hL
  have hLim : L.im = φ := by simp [hL]
  have hLre : L.re = Real.log ‖w‖ * (7 / 6) := by simp [hL]
  have hlog : Complex.log (Complex.exp L) = L := Complex.log_exp (by rw [hLim]; linarith) (by rw [hLim]; linarith)
  refine ⟨(k : ZMod 7), Complex.exp L, ?_, ?_, ?_⟩
  · rw [Complex.norm_exp, hLre, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  · rw [← Complex.log_im, hlog, hLim]; exact h1
  · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog, e7_int, ← Complex.exp_add]
    conv_lhs => rw [← Complex.exp_log hw]
    congr 1
    rw [Complex.log, hL, hφ]
    push_cast
    ring

/-- there is a lattice point at a distance less than `5δ` -/
theorem latt_near {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ∃ q ∈ latt δ, ‖q - z‖ < 5 * δ := by
  have hs : (0 : ℝ) < √3 := by positivity
  set v : ℝ := z.im / (δ * (√3 / 2)) with hv
  set u : ℝ := z.re / δ - v / 2 with hu
  have e : z = δ * ((u : ℂ) + v * zeta) := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, zeta]; rw [hu]; field_simp; ring
    · simp only [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, zeta]; rw [hv]; field_simp; ring
  refine ⟨δ * ((⌊u⌋ : ℤ) + (⌊v⌋ : ℤ) * zeta), ⟨_, _, rfl⟩, ?_⟩
  have e2 : (δ * (((⌊u⌋ : ℤ) : ℂ) + ((⌊v⌋ : ℤ) : ℂ) * zeta) - z : ℂ) = -((δ : ℂ) * (((Int.fract u : ℝ) : ℂ) + ((Int.fract v : ℝ) : ℂ) * zeta)) := by
    conv_lhs => rw [e]
    have h1 : (u : ℂ) = ((⌊u⌋ : ℤ) : ℂ) + ((Int.fract u : ℝ) : ℂ) := by exact_mod_cast (Int.floor_add_fract u).symm
    have h2 : (v : ℂ) = ((⌊v⌋ : ℤ) : ℂ) + ((Int.fract v : ℝ) : ℂ) := by exact_mod_cast (Int.floor_add_fract v).symm
    rw [h1, h2]; ring
  have hz : ‖zeta‖ = 1 := sixth_norm zeta_primitive.pow_eq_one
  have h3 : ‖((Int.fract u : ℝ) : ℂ) + ((Int.fract v : ℝ) : ℂ) * zeta‖ ≤ Int.fract u + Int.fract v := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u), Real.norm_of_nonneg (Int.fract_nonneg v)]
  rw [e2, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have := Int.fract_lt_one u
  have := Int.fract_lt_one v
  nlinarith

/-- **the transition between a flat model chart and a cone chart** -/
theorem cone_transition {R : ℂ → ℂ} {Λ M : Set ℂ} {δ ρ ρ' : ℝ} {y : ℂ} {χ χ' : ℂ → ℂ} (hδ : 0 < δ) (h : ModelChart R M (ball y ρ) χ)
    (hl : ∀ z ∈ M ∩ ball y ρ, (χ z ∈ Λ ↔ z ∈ latt δ)) (hρ' : 0 < ρ') (hd : DifferentiableOn ℂ χ' (ball 0 ρ'))
    (hm : MapsTo χ' (ball 0 ρ') (ball 0 1)) (hf : ∀ w ∈ ball (0 : ℂ) ρ', deriv χ' w ^ 6 * R (χ' w) = (7 / 6) ^ 6 * w)
    (hl' : ∀ (s : ZMod 7) (Z : ℂ), 0 < Z.re → ‖Z‖ ^ (6 / 7 : ℝ) < ρ' → (χ' (e7 s * Z ^ (6 / 7 : ℂ)) ∈ Λ ↔ Z ∈ latt δ))
    {z w : ℂ} (hz : z ∈ closure M) (hzρ : ‖z - y‖ + 5 * δ ≤ ρ) (hw : 10 * δ ≤ ‖w‖ ^ (7 / 6 : ℝ))
    (hwρ : ‖w‖ ^ (7 / 6 : ℝ) + 5 * δ ≤ ρ' ^ (7 / 6 : ℝ)) (e : χ z = χ' w) :
    ∃ (ε b : ℂ) (s : ZMod 7), ε ^ 6 = 1 ∧ b ∈ latt δ ∧ |(ε * z + b).arg| ≤ Real.pi / 6 ∧ w = e7 s * (ε * z + b) ^ (6 / 7 : ℂ) ∧
      ∀ z₁ ∈ closure M ∩ ball y ρ, 0 < (ε * z₁ + b).re → ‖ε * z₁ + b‖ ^ (6 / 7 : ℝ) < ρ' →
        χ z₁ = χ' (e7 s * (ε * z₁ + b) ^ (6 / 7 : ℂ)) := by
  have hpi := Real.pi_pos
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [norm_zero, Real.zero_rpow (by norm_num)] at hw; linarith
  obtain ⟨s, Z, hZn, hZa, hZw⟩ := cone_branch hw0
  -- the ball around `Z` is in the half cone
  have hZball : ∀ X ∈ ball Z (5 * δ), X ∈ halfCone ρ' := by
    intro X hX
    have h1 := mem_ball_iff_norm.1 hX
    have h2 : ‖Z‖ * (√3 / 2) ≤ Z.re := by
      rw [← Complex.norm_mul_cos_arg Z, ← Real.cos_pi_div_six, ← Real.cos_abs Z.arg]
      exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hZa) (norm_nonneg _)
    have h3 := (abs_lt.1 ((Complex.abs_re_le_norm (X - Z)).trans_lt h1)).1
    rw [Complex.sub_re] at h3
    have h4 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [← hZn] at hw hwρ
    refine ⟨?_, ?_⟩
    · show 0 < X.re
      nlinarith
    · rw [mem_ball_zero_iff]
      have h5 : ‖X‖ ≤ ‖Z‖ + ‖X - Z‖ := by simpa using norm_add_le Z (X - Z)
      linarith
  have hZU : Z ∈ halfCone ρ' := hZball Z (mem_ball_self (by linarith))
  have hin : ∀ X ∈ halfCone ρ', ‖χ' (e7 s * X ^ (6 / 7 : ℂ))‖ < 1 := by
    intro X hX
    have h1 : e7 s * X ^ (6 / 7 : ℂ) ∈ ball (0 : ℂ) ρ' := by
      rw [mem_ball_zero_iff, norm_mul, norm_e7, one_mul, norm_pow67]; exact ((mem_halfCone hρ'.le).1 hX).2
    exact mem_ball_zero_iff.1 (hm h1)
  have hzB : z ∈ ball y ρ := by rw [mem_ball_iff_norm]; linarith
  have hfr : ∀ x ∈ closure M, x ∉ M → x ∈ frontier M := fun x hx hx' => ⟨hx, by rwa [h.openM.interior_eq]⟩
  have hzM : z ∈ M := by
    by_contra hcon
    have h1 := h.wall z ⟨hfr z hz hcon, hzB⟩
    rw [e, hZw] at h1
    exact (hin Z hZU).ne h1
  have H' := cone_flat hρ'.le hd hf s
  have hconv : Convex ℝ (halfCone ρ') := (convex_halfSpace_re_gt 0).inter (convex_ball _ _)
  obtain ⟨ε, hε, hT⟩ := flat_transition h.flatMap H' (h.convM.inter h.convB) hconv ⟨hzM, hzB⟩ hZU (by rw [e, hZw])
  have hτ : ∀ x, ε * x + (Z - ε * z) = Z + ε * (x - z) := fun x => by ring
  have hτz : ε * z + (Z - ε * z) = Z := by ring
  -- up to the walls
  have hall : ∀ z₁ ∈ closure M ∩ ball y ρ, Z + ε * (z₁ - z) ∈ halfCone ρ' → χ z₁ = χ' (e7 s * (Z + ε * (z₁ - z)) ^ (6 / 7 : ℂ)) := by
    intro z₁ hz₁ hz₁'
    have hop : openSegment ℝ z z₁ ⊆ M := by
      have := h.convM.openSegment_interior_closure_subset_interior (by rw [h.openM.interior_eq]; exact hzM) hz₁.1
      rwa [h.openM.interior_eq] at this
    have hsB : segment ℝ z z₁ ⊆ ball y ρ := h.convB.segment_subset hzB hz₁.2
    have hsU : ∀ x ∈ segment ℝ z z₁, Z + ε * (x - z) ∈ halfCone ρ' := fun x hx => hconv.segment_subset hZU hz₁' (affine_segment hx)
    have hclo : segment ℝ z z₁ ⊆ closure (openSegment ℝ z z₁) := segment_subset_closure_openSegment
    have hsM : segment ℝ z z₁ ⊆ closure M := hclo.trans (closure_mono hop)
    have hE : EqOn χ (fun x => χ' (e7 s * (Z + ε * (x - z)) ^ (6 / 7 : ℂ))) (openSegment ℝ z z₁) := fun x hx =>
      hT x ⟨hop hx, hsB (openSegment_subset_segment ℝ z z₁ hx)⟩ (hsU x (openSegment_subset_segment ℝ z z₁ hx))
    have hc : ContinuousOn (fun x => χ' (e7 s * (Z + ε * (x - z)) ^ (6 / 7 : ℂ))) (segment ℝ z z₁) :=
      H'.diff.continuousOn.comp (f := fun x => Z + ε * (x - z)) (by fun_prop) hsU
    exact hE.of_subset_closure (h.cont.mono fun x hx => ⟨hsM hx, hsB hx⟩) hc (openSegment_subset_segment ℝ z z₁) hclo
      (right_mem_segment ℝ z z₁)
  -- the ball around `z` does not meet the wall
  have hballτ : ∀ x ∈ ball z (5 * δ), Z + ε * (x - z) ∈ halfCone ρ' := by
    intro x hx
    refine hZball _ ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, sixth_norm hε, one_mul]
    exact mem_ball_iff_norm.1 hx
  have hballB : ball z (5 * δ) ⊆ ball y ρ := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have hballM : ball z (5 * δ) ⊆ M := by
    refine (convex_ball z (5 * δ)).isPreconnected.subset_of_closure_inter_subset h.openM ⟨z, mem_ball_self (by linarith), hzM⟩ ?_
    rintro x' ⟨hx'', hx'⟩
    by_contra hcon
    have h1 := h.wall x' ⟨hfr x' hx'' hcon, hballB hx'⟩
    rw [hall x' ⟨hx'', hballB hx'⟩ (hballτ x' hx')] at h1
    exact (hin _ (hballτ x' hx')).ne h1
  obtain ⟨q, hq, hqz⟩ := latt_near hδ z
  have hqb : q ∈ ball z (5 * δ) := mem_ball_iff_norm.2 hqz
  have hbl : Z - ε * z ∈ latt δ := by
    have h1 := (hl q ⟨hballM hqb, hballB hqb⟩).2 hq
    rw [hall q ⟨subset_closure (hballM hqb), hballB hqb⟩ (hballτ q hqb)] at h1
    have h2 := (mem_halfCone hρ'.le).1 (hballτ q hqb)
    have h3 := (hl' s _ h2.1 h2.2).1 h1
    have h4 := (latt δ).sub_mem h3 (latt_unit hε hq)
    have h5 : Z + ε * (q - z) - ε * q = Z - ε * z := by ring
    rwa [h5] at h4
  refine ⟨ε, Z - ε * z, s, hε, hbl, by rw [hτz]; exact hZa, by rw [hτz]; exact hZw, fun z₁ hz₁ h1 h2 => ?_⟩
  rw [hτ] at h1 h2 ⊢
  exact hall z₁ hz₁ ((mem_halfCone hρ'.le).2 ⟨h1, h2⟩)

end RoundLean
