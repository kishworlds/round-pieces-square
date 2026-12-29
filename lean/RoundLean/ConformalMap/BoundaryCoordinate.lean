/-
In the coordinate `ξ` of the upper half plane, the inverse map `Q̄ ← D̄` has at a boundary point of angle `π e` the form
`w + Λ x^e (1 + E x)`; and the forms in which it is composed with a coordinate of the flat surface (a regular point of a wall, the point
at infinity, a corner of angle 120°).  Main definitions: `cay`, `AxisCoord`.
-/
import RoundLean.ConformalMap.BoundaryExtension
import RoundLean.CellImages.LocalImages

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

/-! ### the upper half plane and the disk -/

/-- the map `ξ ↦ (ξ - i)/(ξ + i)` from the upper half plane onto the unit disk -/
noncomputable def cay (ξ : ℂ) : ℂ := (ξ - Complex.I) / (ξ + Complex.I)

theorem add_I_ne {ξ : ℂ} (h : 0 ≤ ξ.im) : ξ + Complex.I ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  linarith

theorem normSq_cay_aux (ξ : ℂ) : ‖ξ + Complex.I‖ ^ 2 - ‖ξ - Complex.I‖ ^ 2 = 4 * ξ.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

theorem norm_cay_le {ξ : ℂ} (h : 0 ≤ ξ.im) : ‖cay ξ‖ ≤ 1 := by
  have h1 := norm_pos_iff.2 (add_I_ne h)
  rw [cay, norm_div, div_le_one h1]
  have := normSq_cay_aux ξ
  exact le_of_abs_le (abs_le_of_sq_le_sq (by linarith) h1.le)

theorem norm_cay_lt {ξ : ℂ} (h : 0 < ξ.im) : ‖cay ξ‖ < 1 := by
  have h1 := norm_pos_iff.2 (add_I_ne h.le)
  rw [cay, norm_div, div_lt_one h1]
  have := normSq_cay_aux ξ
  exact lt_of_pow_lt_pow_left₀ 2 h1.le (by linarith)

theorem norm_cay_real (x : ℝ) : ‖cay x‖ = 1 := by
  have h1 := norm_pos_iff.2 (add_I_ne (ξ := x) (by simp))
  rw [cay, norm_div, div_eq_one_iff_eq h1.ne']
  have := normSq_cay_aux x
  rw [Complex.ofReal_im, mul_zero] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

theorem cay_real_ne (x : ℝ) : cay x ≠ 0 := norm_pos_iff.1 (by rw [norm_cay_real]; exact one_pos)

theorem hasDerivAt_cay {ξ : ℂ} (h : ξ + Complex.I ≠ 0) : HasDerivAt cay (2 * Complex.I / (ξ + Complex.I) ^ 2) ξ := by
  have h1 : HasDerivAt (fun x : ℂ => (x - Complex.I) / (x + Complex.I)) ((1 * (ξ + Complex.I) - (ξ - Complex.I) * 1) / (ξ + Complex.I) ^ 2) ξ :=
    ((hasDerivAt_id' ξ).sub_const Complex.I).div ((hasDerivAt_id' ξ).add_const Complex.I) h
  have e : 1 * (ξ + Complex.I) - (ξ - Complex.I) * 1 = 2 * Complex.I := by ring
  rw [e] at h1
  exact h1

theorem analyticAt_cay (x : ℝ) : AnalyticAt ℂ cay x := by
  have h0 : (x : ℂ) + Complex.I ≠ 0 := add_I_ne (by simp)
  have h1 : AnalyticAt ℂ (fun ξ : ℂ => ξ - Complex.I) x := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun ξ : ℂ => ξ + Complex.I) x := analyticAt_id.add analyticAt_const
  exact h1.div h2 h0

/-- the coordinate `u = -1/ξ` at infinity: it is the coordinate `ξ` after a half turn of the disk -/
theorem cay_neg_inv {u : ℂ} (hu : u ≠ 0) : cay (-u⁻¹) = -cay u := by
  unfold cay
  by_cases h1 : u + Complex.I = 0
  · have e : u = -Complex.I := by linear_combination h1
    rw [h1, div_zero, neg_zero, e]
    simp
  · have h2 : -u⁻¹ + Complex.I ≠ 0 := by
      intro h
      apply h1
      field_simp at h
      linear_combination (-Complex.I) * h + u * Complex.I_sq
    rw [div_eq_iff h2]
    field_simp
    linear_combination (-2 * u) * Complex.I_sq

theorem cay_zero : cay 0 = -1 := by unfold cay; simp [neg_div]

/-! ### coordinates along the axis -/

/-- `z ↦ z j(z)` is a coordinate at 0 along the real axis: `j` is holomorphic at 0, real on the axis, and `j(0) > 0` -/
structure AxisCoord (j : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ j 0
  real : ∀ᶠ x : ℝ in 𝓝 0, (j x).im = 0
  pos : 0 < (j 0).re

theorem tendsto_ofReal_zero : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
  have := Complex.continuous_ofReal.tendsto 0
  rwa [Complex.ofReal_zero] at this

theorem AxisCoord.const {r : ℝ} (hr : 0 < r) : AxisCoord fun _ => (r : ℂ) :=
  ⟨analyticAt_const, Eventually.of_forall fun _ => Complex.ofReal_im r, by simpa using hr⟩

namespace AxisCoord

variable {j k : ℂ → ℂ}

theorem im_zero (h : AxisCoord j) : (j 0).im = 0 := by
  have := h.real.self_of_nhds
  rwa [Complex.ofReal_zero] at this

theorem hasDerivAt_mul (h : AxisCoord j) : HasDerivAt (fun z => z * j z) (j 0) 0 := by
  have h1 : HasDerivAt (fun z => z * j z) (1 * j 0 + 0 * deriv j 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).mul h.analytic.differentiableAt.hasDerivAt
  simpa using h1

theorem analytic_mul (h : AxisCoord j) : AnalyticAt ℂ (fun z => z * j z) 0 := analyticAt_id.mul h.analytic

/-- such a coordinate maps the closed upper half plane, near 0, into itself -/
theorem upper (h : AxisCoord j) : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → 0 ≤ (z * j z).im := by
  set H : ℂ → ℂ := fun z => z * j z with hH
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (deriv H z).re := by
    have h2 : ContinuousAt (fun z => (deriv H z).re) 0 := Complex.continuous_re.continuousAt.comp h.analytic_mul.deriv.continuousAt
    refine h2.eventually (lt_mem_nhds ?_)
    show 0 < (deriv H 0).re
    rw [h.hasDerivAt_mul.deriv]; exact h.pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h.analytic_mul.eventually_analyticAt)
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 h.real
  filter_upwards [ball_mem_nhds (0:ℂ) (lt_min hr hr')] with z hz h0
  rw [mem_ball_zero_iff] at hz
  have hzr := hz.trans_le (min_le_left _ _)
  have hin : ∀ t ∈ Icc 0 z.im, (z.re + t * Complex.I : ℂ) ∈ ball (0:ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ hzr
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.normSq_apply]
    nlinarith [ht.1, ht.2]
  have hd : ∀ t ∈ Icc 0 z.im, HasDerivAt (fun s : ℝ => (H (z.re + s * Complex.I)).im)
      (deriv H (z.re + t * Complex.I)).re t := by
    intro t ht
    have h3 := hasDerivAt_vertical (hball _ (hin t ht)).2.differentiableAt.hasDerivAt
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h3
    have e : Complex.imCLM (deriv H (z.re + t * Complex.I) * Complex.I) = (deriv H (z.re + t * Complex.I)).re := by
      rw [Complex.imCLM_apply, Complex.mul_I_im]
    rw [e] at h4
    exact h4
  have hmono : MonotoneOn (fun s : ℝ => (H (z.re + s * Complex.I)).im) (Icc 0 z.im) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact (hball _ (hin t (interior_subset ht))).1.le
  have h5 := hmono (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.re_add_im] at h5
  have h6 : (H (z.re : ℂ)).im = 0 := by
    have h7 := hball' z.re (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm z).trans_lt (hz.trans_le (min_le_right _ _)))
    simp only [hH, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h7, mul_zero, zero_mul, add_zero]
  rw [h6] at h5
  exact h5

theorem tendsto_mul (h : AxisCoord j) : Tendsto (fun z => z * j z) (𝓝 0) (𝓝 0) := by
  have := h.analytic_mul.continuousAt.tendsto
  simpa using this

theorem tendsto_mul_upper (h : AxisCoord j) :
    Tendsto (fun z => z * j z) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨h.tendsto_mul.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_iff.2 h.upper⟩

/-- the composition of two such coordinates -/
theorem comp (hk : AxisCoord k) (hj : AxisCoord j) : AxisCoord fun z => j z * k (z * j z) := by
  have hk' : AnalyticAt ℂ (fun z => k (z * j z)) 0 := hk.analytic.comp_of_eq hj.analytic_mul (by simp)
  refine ⟨hj.analytic.mul hk', ?_, ?_⟩
  · have ht : Tendsto (fun x : ℝ => x * (j x).re) (𝓝 0) (𝓝 0) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hj.analytic.continuousAt.tendsto.comp tendsto_ofReal_zero)
      have h2 := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul h1
      simpa using h2
    filter_upwards [hj.real, ht.eventually hk.real] with x h1 h2
    have e1 : j x = ((j x).re : ℂ) := Complex.ext (by simp) (by simpa using h1)
    have e2 : (x : ℂ) * j x = ((x * (j x).re : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← e1]
    rw [e2, Complex.mul_im, h1, h2]; ring
  · have e1 : j 0 = ((j 0).re : ℂ) := Complex.ext (by simp) (by simpa using hj.im_zero)
    simp only [zero_mul]
    rw [e1, Complex.re_ofReal_mul]
    exact mul_pos hj.pos hk.pos

/-- a power of such a coordinate -/
theorem power (h : AxisCoord k) {e : ℝ} (he : 0 < e) : ∃ (r : ℝ) (E : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
    (∀ᶠ x : ℝ in 𝓝 0, (E x).im = 0) ∧
    ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, (z * k z) ^ (e : ℂ) = r * z ^ (e : ℂ) * (1 + E z) := by
  have hkr : k 0 = ((k 0).re : ℂ) := Complex.ext (by simp) (by simpa using h.im_zero)
  set r : ℝ := (k 0).re ^ e with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h.pos e
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hpow : k 0 ^ (e : ℂ) = (r : ℂ) := by
    conv_lhs => rw [hkr]
    rw [hr, Complex.ofReal_cpow h.pos.le]
  have hre : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (k z).re :=
    ((Complex.continuous_re.tendsto _).comp h.analytic.continuousAt.tendsto).eventually (lt_mem_nhds h.pos)
  refine ⟨r, fun x => k x ^ (e : ℂ) / r - 1, hr0, ?_, ?_, ?_, ?_⟩
  · exact ((h.analytic.cpow analyticAt_const (Or.inl h.pos)).div_const).sub analyticAt_const
  · show k 0 ^ (e : ℂ) / r - 1 = 0
    rw [hpow, div_self hrC, sub_self]
  · filter_upwards [h.real, tendsto_ofReal_zero.eventually hre] with x h1 h2
    have e1 : k x = ((k x).re : ℂ) := Complex.ext (by simp) (by simpa using h1)
    have e2 : k x ^ (e : ℂ) / r - 1 = (((k x).re ^ e / r - 1 : ℝ) : ℂ) := by
      conv_lhs => rw [e1]
      rw [← Complex.ofReal_cpow h2.le]; push_cast; rfl
    rw [e2, Complex.ofReal_im]
  · filter_upwards [eventually_nhdsWithin_iff.2 h.upper, mem_nhdsWithin_of_mem_nhds hre, self_mem_nhdsWithin] with z h1 h2 h3
    rw [mul_cpow_upper h3 h2 h1 he]
    field_simp
    ring

end AxisCoord

/-! ### the coordinate `k` at a boundary point -/

namespace BoundaryChart

variable {F G : ℂ → ℂ} {a : ℝ}

theorem im_nonneg_of (h : BoundaryChart F G a) {z : ℂ} (hz : z ∈ box a) (hG : 0 ≤ (G z).im) : 0 ≤ z.im := by
  by_contra hcon
  have h2 := h.upper (conj z) ⟨by simpa using hz.1, by simpa using hz.2⟩ (by rw [Complex.conj_im]; linarith)
  rw [h.symm z hz, Complex.conj_im] at h2
  linarith

theorem deriv_zero (h : BoundaryChart F G a) : (deriv G 0).im = 0 ∧ 0 < (deriv G 0).re := by
  have hbox := (isOpen_box a).mem_nhds h.zero_mem
  have := deriv_pos_of_upper (G := G) (x₀ := 0) (by rw [Complex.ofReal_zero]; exact h.diff.analyticAt hbox)
    (by rw [Complex.ofReal_zero]; exact h.im_zero) (by
      rw [Complex.ofReal_zero]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbox] with z h1 h2
      exact h.upper z h2 h1)
  rwa [Complex.ofReal_zero] at this

end BoundaryChart

namespace DiskBij

variable {Q : Set ℂ} {f : ℂ → ℂ} {w l : ℂ} {e ρ : ℝ}

/-- **The coordinate `k`**.  `w` is a boundary point of `Q` with the sector coordinate `w + l ζ^e`, and its
image on the circle is `c · cay x₀` (`c = 1`: the coordinate is `ξ`; `c = -1`: it is `u = -1/ξ`).  Then `ζ = x k(x)` for `ξ = x₀ + x`:
the inverse map is `g(c · cay(x₀ + x)) = w + l (x k(x))^e`, where `k` is holomorphic at 0, real on the axis, `k(0) > 0`. -/
theorem exists_coordinate (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q) (hs : SectorAt Q w l e ρ) {c : ℂ} {x₀ : ℝ}
    (hc : bext Q f w = c * cay x₀) : ∃ k : ℂ → ℂ, AxisCoord k ∧
      ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, binv Q f (c * cay (x₀ + x)) = sec w l e (x * k x) := by
  obtain ⟨a, G, haρ, hG⟩ := h.exists_chart hs
  have hval := bext_chart hw hs hG
  rw [hc] at hval
  have hbox := (isOpen_box a).mem_nhds hG.zero_mem
  have hGa : AnalyticAt ℂ G 0 := hG.diff.analyticAt hbox
  obtain ⟨hd1, hd2⟩ := hG.deriv_zero
  have hd : deriv G 0 ≠ 0 := fun h0 => by rw [h0] at hd2; simp at hd2
  have hc0 := cay_real_ne x₀
  -- the function `L` with `c · cay (x₀ + x) = e^{i L x}`
  set q : ℂ → ℂ := fun x => cay (x₀ + x) / cay x₀ with hq
  have hq0 : q 0 = 1 := by simp only [hq, add_zero]; exact div_self hc0
  have hqa : AnalyticAt ℂ q 0 := by
    have h1 : AnalyticAt ℂ cay ((x₀ : ℂ) + 0) := by rw [add_zero]; exact analyticAt_cay x₀
    exact (h1.comp (analyticAt_const.add analyticAt_id)).div_const
  have hqs : q 0 ∈ Complex.slitPlane := by rw [hq0]; exact Complex.one_mem_slitPlane
  have hqd : HasDerivAt q (2 * Complex.I / (x₀ + Complex.I) ^ 2 / cay x₀) 0 := by
    have h1 : HasDerivAt cay (2 * Complex.I / (x₀ + Complex.I) ^ 2) ((x₀ : ℂ) + 0) := by
      rw [add_zero]; exact hasDerivAt_cay (add_I_ne (by simp))
    have h2 := (h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_add (x₀ : ℂ))).div_const (cay x₀)
    rwa [mul_one] at h2
  set L : ℂ → ℂ := fun x => G 0 - Complex.I * Complex.log (q x) with hL
  have hL0 : L 0 = G 0 := by simp only [hL, hq0, Complex.log_one, mul_zero, sub_zero]
  have hLa : AnalyticAt ℂ L 0 := analyticAt_const.sub (analyticAt_const.mul (hqa.clog hqs))
  have hLd : HasDerivAt L ((2 / (x₀ ^ 2 + 1) : ℝ) : ℂ) 0 := by
    have h1 := ((hqd.clog hqs).const_mul Complex.I).const_sub (G 0)
    convert h1 using 1
    have h2 : (x₀ : ℂ) + Complex.I ≠ 0 := add_I_ne (by simp)
    have h3 : (x₀ : ℂ) - Complex.I ≠ 0 := fun h0 => hc0 (by unfold cay; rw [h0, zero_div])
    have h4 : (x₀ : ℂ) ^ 2 + 1 = (x₀ + Complex.I) * (x₀ - Complex.I) := by linear_combination Complex.I_sq
    rw [hq0]
    unfold cay
    push_cast
    rw [h4]
    field_simp
    linear_combination Complex.I_sq
  have hLexp : ∀ x, q x ≠ 0 → Complex.exp (Complex.I * L x) = c * cay (x₀ + x) := by
    intro x hx
    have e1 : Complex.I * L x = Complex.I * G 0 + Complex.log (q x) := by
      simp only [hL]; linear_combination (-Complex.log (q x)) * Complex.I_sq
    rw [e1, Complex.exp_add, ← hval, Complex.exp_log hx]
    simp only [hq]; field_simp
  have hLim : ∀ x, (L x).im = -Real.log ‖cay (x₀ + x)‖ := by
    intro x
    simp only [hL, hq, Complex.sub_im, hG.im_zero, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.log_re, norm_div, norm_cay_real]
    ring_nf
  -- `Z = G⁻¹ ∘ L`
  set I := hGa.hasStrictDerivAt.localInverse G _ 0 hd with hI
  have hIa : AnalyticAt ℂ I (G 0) := hGa.analyticAt_localInverse hd
  have hI0 : I (G 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hIr : ∀ᶠ y in 𝓝 (G 0), G (I y) = y := HasStrictDerivAt.eventually_right_inverse ..
  set Z : ℂ → ℂ := fun x => I (L x) with hZ
  have hZ0 : Z 0 = 0 := by simp only [hZ, hL0, hI0]
  have hZa : AnalyticAt ℂ Z 0 := by
    have h1 : AnalyticAt ℂ I (L 0) := by rw [hL0]; exact hIa
    exact h1.comp hLa
  have hLt : Tendsto L (𝓝 0) (𝓝 (G 0)) := by have := hLa.continuousAt.tendsto; rwa [hL0] at this
  have hGZ : ∀ᶠ x in 𝓝 (0:ℂ), G (Z x) = L x := hLt.eventually hIr
  have hZt : Tendsto Z (𝓝 0) (𝓝 0) := by have := hZa.continuousAt.tendsto; rwa [hZ0] at this
  have hZd : deriv Z 0 = ((2 / (x₀ ^ 2 + 1) : ℝ) : ℂ) / deriv G 0 := by
    have h1 : HasDerivAt G (deriv G 0) (Z 0) := by rw [hZ0]; exact hGa.differentiableAt.hasDerivAt
    have h2 : HasDerivAt L (deriv G 0 * deriv Z 0) 0 :=
      (h1.comp (0:ℂ) hZa.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hGZ.mono fun x hx => hx.symm)
    rw [eq_div_iff hd, mul_comm]
    exact h2.unique hLd
  have hZbox : ∀ᶠ x in 𝓝 (0:ℂ), Z x ∈ box a := hZt.eventually hbox
  set k : ℂ → ℂ := dslope Z 0 with hk
  have hkZ : ∀ x, x * k x = Z x := by
    intro x
    have := sub_smul_dslope Z 0 x
    rw [sub_zero, smul_eq_mul, hZ0, sub_zero] at this
    exact this
  have hk0 : k 0 = (((2 / (x₀ ^ 2 + 1)) / (deriv G 0).re : ℝ) : ℂ) := by
    have e1 : deriv G 0 = ((deriv G 0).re : ℂ) := Complex.ext (by simp) (by simpa using hd1)
    rw [hk, dslope_same, hZd]
    conv_lhs => rw [e1]
    push_cast; rfl
  have hupper : ∀ᶠ x in 𝓝 (0:ℂ), 0 ≤ x.im → 0 ≤ (Z x).im := by
    filter_upwards [hGZ, hZbox] with x h1 h2 h3
    refine hG.im_nonneg_of h2 ?_
    rw [h1, hLim]
    have h4 : ‖cay (x₀ + x)‖ ≤ 1 := norm_cay_le (by simpa using h3)
    linarith [Real.log_nonpos (norm_nonneg _) h4]
  refine ⟨k, ⟨hZa.dslope 0, ?_, ?_⟩, ?_⟩
  · filter_upwards [tendsto_ofReal_zero.eventually hGZ, tendsto_ofReal_zero.eventually hZbox,
      tendsto_ofReal_zero.eventually hupper] with x h1 h2 h3
    by_cases hx : x = 0
    · rw [hx, Complex.ofReal_zero, hk0, Complex.ofReal_im]
    · have h4 : (Z x).im = 0 := by
        refine le_antisymm (not_lt.1 fun h5 => ?_) (h3 (by simp))
        have h6 := hG.upper _ h2 h5
        rw [h1, hLim, ← Complex.ofReal_add, norm_cay_real, Real.log_one, neg_zero] at h6
        exact lt_irrefl _ h6
      rw [← hkZ, Complex.im_ofReal_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left hx
  · rw [hk0, Complex.ofReal_re]; positivity
  · have hqne : ∀ᶠ x in 𝓝 (0:ℂ), q x ≠ 0 := hqa.continuousAt.eventually_ne (by rw [hq0]; exact one_ne_zero)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hGZ, mem_nhdsWithin_of_mem_nhds hZbox, mem_nhdsWithin_of_mem_nhds hupper,
      mem_nhdsWithin_of_mem_nhds hqne, self_mem_nhdsWithin] with x h1 h2 h3 h4 h5
    obtain ⟨h6, h7⟩ := h.bext_sec hD hs haρ hG (Z x) h2 (h3 h5)
    rw [h1, hLexp x h4] at h7
    rw [hkZ, ← h7, h.binv_bext hD h6]

/-! ### the forms for the walls -/

/-- **a point of a wall** (also at a bend).  `ξ = x₀ + z j(z)` is a coordinate of the flat surface, real and increasing along the wall.
Then the composition is `w + Λ z^e (1 + E z)` with `Λ/l = r > 0`, `E` holomorphic, real on the axis, `E 0 = 0`. -/
theorem wall_form (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q) (hs : SectorAt Q w l e ρ) {c : ℂ} {x₀ : ℝ}
    (hc : bext Q f w = c * cay x₀) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ (r : ℝ) (E : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧ (∀ᶠ x : ℝ in 𝓝 0, (E x).im = 0) ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, binv Q f (c * cay (x₀ + z * j z)) = w + l * r * z ^ (e : ℂ) * (1 + E z) := by
  obtain ⟨k, hk, hform⟩ := h.exists_coordinate hD hw hs hc
  obtain ⟨r, E, hr, hE, hE0, hEr, hpow⟩ := (hk.comp hj).power hs.e_pos
  refine ⟨r, E, hr, hE, hE0, hEr, ?_⟩
  filter_upwards [hj.tendsto_mul_upper.eventually hform, hpow] with z h1 h2
  rw [h1]
  unfold sec
  rw [show z * j z * k (z * j z) = z * (j z * k (z * j z)) by ring, h2]
  ring

/-- **A regular point of a wall** (`e = 1`): the composition is holomorphic across the wall, with derivative `≠ 0` -/
theorem wall_regular (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q) (hs : SectorAt Q w l 1 ρ) {c : ℂ} {x₀ : ℝ}
    (hc : bext Q f w = c * cay x₀) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ H 0 ∧ H 0 = w ∧ deriv H 0 = l * r ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, binv Q f (c * cay (x₀ + z * j z)) = H z := by
  obtain ⟨r, E, hr, hE, hE0, _, hform⟩ := h.wall_form hD hw hs hc hj
  refine ⟨r, fun z => w + l * r * z * (1 + E z), hr, ?_, by simp, ?_, ?_⟩
  · exact analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.add hE))
  · have h1 := (((hasDerivAt_id (0:ℂ)).const_mul (l * r)).mul (hE.differentiableAt.hasDerivAt.const_add 1)).const_add w
    have h2 := h1.deriv
    simpa [hE0] using h2
  · filter_upwards [hform] with z h1
    rw [h1, Complex.ofReal_one, Complex.cpow_one]

/-- **The point at infinity.**  `w` is a regular boundary point with the image 1, and the coordinate of the flat surface
satisfies `-1/ξ = z j(z)` -/
theorem wall_infinity (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q) (hs : SectorAt Q w l 1 ρ)
    (hc : bext Q f w = 1) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ H 0 ∧ H 0 = w ∧ deriv H 0 = l * r ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, z ≠ 0 → binv Q f (cay (-(z * j z)⁻¹)) = H z := by
  have hc' : bext Q f w = -1 * cay ((0:ℝ) : ℂ) := by rw [hc, Complex.ofReal_zero, cay_zero]; ring
  obtain ⟨r, H, hr, hH, hH0, hH1, hform⟩ := h.wall_regular hD hw hs hc' hj
  refine ⟨r, H, hr, hH, hH0, hH1, ?_⟩
  have hjne : ∀ᶠ z in 𝓝 (0:ℂ), j z ≠ 0 :=
    hj.analytic.continuousAt.eventually_ne fun h0 => by have := hj.pos; rw [h0] at this; simp at this
  filter_upwards [hform, mem_nhdsWithin_of_mem_nhds hjne] with z h1 h2 h3
  rw [← h1, cay_neg_inv (mul_ne_zero h3 h2), Complex.ofReal_zero, zero_add, neg_one_mul]

/-- **A corner.**  The corner of the flat surface has the angle `π/s` (`s = 3/2`: 120°), and `ξ = x₀ + z^s j(z^s)` there.
Then the composition is `w + Λ z^(s e) (1 + E(z^s))` in the wedge -/
theorem wall_corner (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q) (hs : SectorAt Q w l e ρ) {c : ℂ} {x₀ : ℝ}
    (hc : bext Q f w = c * cay x₀) {j : ℂ → ℂ} (hj : AxisCoord j) {s : ℝ} (hs0 : 0 < s) :
    ∃ (r : ℝ) (E : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧ (∀ᶠ x : ℝ in 𝓝 0, (E x).im = 0) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), 0 ≤ z.arg → z.arg * s ≤ Real.pi →
        binv Q f (c * cay (x₀ + z ^ (s : ℂ) * j (z ^ (s : ℂ)))) = w + l * r * z ^ ((s * e : ℝ) : ℂ) * (1 + E (z ^ (s : ℂ))) := by
  obtain ⟨r, E, hr, hE, hE0, hEr, hform⟩ := h.wall_form hD hw hs hc hj
  refine ⟨r, E, hr, hE, hE0, hEr, ?_⟩
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have ht : Tendsto (fun z : ℂ => z ^ (s : ℂ)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_cpow_real]
    have h1 : ContinuousAt (fun ζ : ℂ => ‖ζ‖ ^ s) 0 := continuous_norm.continuousAt.rpow_const (Or.inr hs0.le)
    have h2 := h1.tendsto
    rwa [norm_zero, Real.zero_rpow hs0.ne'] at h2
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 hform)] with z h1 h2 h3
  by_cases hz : z = 0
  · have := h1 (by rw [hz, Complex.zero_cpow hsC]; simp)
    rw [this, hz, Complex.zero_cpow hsC, Complex.zero_cpow (by exact_mod_cast hs.e_pos.ne'),
      Complex.zero_cpow (by exact_mod_cast (mul_pos hs0 hs.e_pos).ne')]
  · have him : (Complex.log z * s).im = z.arg * s := by rw [Complex.im_mul_ofReal, Complex.log_im]
    have h4 : 0 ≤ (z ^ (s : ℂ)).im := by
      rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_im, him]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h2 hs0.le) h3)
    rw [h1 h4, Complex.ofReal_mul, Complex.cpow_mul]
    · rw [him]; linarith [mul_nonneg h2 hs0.le, Real.pi_pos]
    · rw [him]; exact h3

/-! ### with the cells of the gadgets -/

/-- **cells near a bend of the boundary**: `ξ = x₀ + z j(z)` along the wall, and the angle of `Q` is `π + τ`, `|τ| = π|b| ≤ 1/2000` -/
theorem bend_cells (h : DiskBij Q f) (hD : SectorDomain Q) {b : ℝ} (hb : Real.pi * |b| ≤ 1 / 2000) (hw : w ∈ frontier Q)
    (hs : SectorAt Q w l (1 + b) ρ) {c : ℂ} {x₀ : ℝ} (hc : bext Q f w = c * cay x₀) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ' > 0, ∀ T : List ℂ, IsGadgetCell T → (∀ z ∈ T, 0 ≤ z.im) → ∀ δ s : ℝ, 0 < δ → (∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ') →
      StrictCCW (bendImage (fun z => binv Q f (c * cay (x₀ + z * j z))) δ s T) ∧
        aspect (cell (bendImage (fun z => binv Q f (c * cay (x₀ + z * j z))) δ s T)) < 1.2886 := by
  obtain ⟨r, E, hr, hE, hE0, _, hform⟩ := h.wall_form hD hw hs hc hj
  exact bend_gadget_exists hb (mul_ne_zero hs.l_ne (by exact_mod_cast hr.ne')) hE hE0 hform

/-- **cells near a corner**: the angle of `Q` is `π e`, `e ≤ 2/3` (108°: `e = 3/5`), and `T` is a cell whose vertices are `κ z^(3e/2)`
for points `z` of the wedge of 120° -/
theorem corner_cells (h : DiskBij Q f) (hD : SectorDomain Q) (he : e ≤ 2 / 3) (hw : w ∈ frontier Q)
    (hs : SectorAt Q w l e ρ) {c : ℂ} {x₀ : ℝ} (hc : bext Q f w = c * cay x₀) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ' > 0, ∀ (V : List ℂ) (κ : ℂ), κ ≠ 0 → IsGadgetCell (V.map fun z => κ * z ^ ((3 / 2 * e : ℝ) : ℂ)) →
      (∀ z ∈ V, 0 ≤ z.arg ∧ z.arg ≤ 2 * Real.pi / 3) → ∀ δ : ℝ, 0 < δ → (∀ z ∈ V, ‖(δ : ℂ) * z‖ ≤ ρ') →
      StrictCCW (V.map fun z => binv Q f (c * cay (x₀ + ((δ : ℂ) * z) ^ ((3 / 2 : ℝ) : ℂ) * j (((δ : ℂ) * z) ^ ((3 / 2 : ℝ) : ℂ))))) ∧
        aspect (cell (V.map fun z =>
          binv Q f (c * cay (x₀ + ((δ : ℂ) * z) ^ ((3 / 2 : ℝ) : ℂ) * j (((δ : ℂ) * z) ^ ((3 / 2 : ℝ) : ℂ)))))) < 1.2886 := by
  obtain ⟨r, E, hr, hE, hE0, _, hform⟩ := h.wall_corner hD hw hs hc hj (s := 3 / 2) (by norm_num)
  have he0 := hs.e_pos
  have he' : 0 < 3 / 2 * e := by positivity
  set K := ‖deriv E 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have ev1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖E z‖ ≤ 1 / 2 := by
    have h1 : Tendsto (fun z => ‖E z‖) (𝓝 0) (𝓝 0) := by
      have := hE.continuousAt.norm.tendsto
      rwa [hE0, norm_zero] at this
    exact (h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).mono fun _ h => h.le
  have ev2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv E z‖ ≤ K :=
    (hE.deriv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖deriv E 0‖ < K by linarith))).mono fun _ h => h.le
  have ev3 : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ E z := hE.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r₁, hr₁, hall⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and ev3))
  obtain ⟨r₂, hr₂, hall'⟩ := Metric.eventually_nhds_iff_ball.1 hform
  -- `ρ'` so small that `ρ' ≤ 1`, `ρ' < r₁`, `ρ' < r₂` and `6 K ρ' ≤ (3/2) e / 1000`
  set ρ' := min 1 (min (r₁ / 2) (min (r₂ / 2) (e / (4000 * K)))) with hρ'
  have p1 : ρ' ≤ 1 := min_le_left _ _
  have p2 : ρ' ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : ρ' ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p4 : ρ' ≤ e / (4000 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < ρ' := lt_min one_pos (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
  have hpow : ρ' ^ (3 / 2 : ℝ) ≤ ρ' := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ0 p1 (show (1:ℝ) ≤ 3 / 2 by norm_num)
    rwa [Real.rpow_one] at this
  have hin : ∀ u : ℂ, ‖u‖ ≤ ρ' ^ (3 / 2 : ℝ) → u ∈ ball (0:ℂ) r₁ := fun u hu => by
    rw [mem_ball_zero_iff]; linarith
  refine ⟨ρ', hρ0, fun V κ hκ hT hV δ hδ hVρ => ?_⟩
  refine corner_gadget (Φ := fun z => binv Q f (c * cay (x₀ + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ))))) (E := E) (p := w) (K := K) he'
    (by linarith) (mul_ne_zero hs.l_ne (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)) hK0.le (fun z h1 h2 h3 => ?_)
    (fun u hu => (hall u (hin u hu)).1) (fun u u' hu hu' => ?_) ?_ hκ hT hδ hV hVρ
  · exact hall' z (by rw [mem_ball_zero_iff]; linarith) h1 (by linarith)
  · refine (convex_closedBall (0 : ℂ) (ρ' ^ (3 / 2 : ℝ))).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hall v (hin v (by simpa using hv))).2.2) (fun v hv => (hall v (hin v (by simpa using hv))).2.1)
      (by simpa using hu') (by simpa using hu)
  · have h1 := mul_le_mul_of_nonneg_left (hpow.trans p4) (show 0 ≤ 6 * K by positivity)
    have e1 : 6 * K * (e / (4000 * K)) = 3 / 2 * e / 1000 := by field_simp; norm_num
    linarith

end DiskBij

end RoundLean
