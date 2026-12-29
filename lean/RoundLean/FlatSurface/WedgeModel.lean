/-
The models of the charts: the power `z ^ (3/2)` on the wedge of angle 120°, the Cayley map near the circle, and the flat equation in the
disk.
-/
import RoundLean.FlatSurface.FlatCoordinate
import RoundLean.Mesh.WedgePattern

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

/-! ### the wedge and the power 3/2 -/

/-- the open wedge `0 < arg z < 120°` (the same set as `Assembly.wedgeM`) -/
def wedgeO : Set ℂ := {z | 0 < z.im ∧ 0 < (mir120 z).im}
/-- the closed wedge -/
def wedgeC : Set ℂ := {z | 0 ≤ z.im ∧ 0 ≤ (mir120 z).im}

theorem mir120_im_continuous : Continuous fun z : ℂ => (mir120 z).im := by
  have : (fun z : ℂ => (mir120 z).im) = fun z => (√3 * z.re + z.im) / 2 := by ext z; exact mir120_im z
  rw [this]; fun_prop

theorem isOpen_wedgeO : IsOpen wedgeO := by
  have h : wedgeO = {z : ℂ | 0 < z.im} ∩ {z : ℂ | 0 < (mir120 z).im} := rfl
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const mir120_im_continuous)

theorem convex_wedgeO : Convex ℝ wedgeO := by
  intro z hz w hw a b ha hb hab
  have e1 : (a • z + b • w).im = a * z.im + b * w.im := by simp
  have e2 : (mir120 (a • z + b • w)).im = a * (mir120 z).im + b * (mir120 w).im := by
    simp only [mir120_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have key : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := by
    intro x y hx hy
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos h hx
      have := mul_nonneg hb hy.le
      linarith
  exact ⟨by rw [e1]; exact key _ _ hz.1 hw.1, by rw [e2]; exact key _ _ hz.2 hw.2⟩

theorem closure_wedgeO : closure wedgeO = wedgeC := by
  refine (closure_minimal (fun z (hz : z ∈ wedgeO) => (⟨hz.1.le, hz.2.le⟩ : z ∈ wedgeC)) ?_).antisymm fun z hz => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const mir120_im_continuous)
  · have hs : (0 : ℝ) < √3 := by positivity
    have hc : Tendsto (fun ε : ℝ => z + ε * zeta) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun ε : ℝ => z + ε * zeta := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    have h1 := hz.1
    have h2 := hz.2
    rw [mir120_im] at h2
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_im, Complex.im_ofReal_mul, zeta]; positivity
    · rw [mir120_im]
      simp only [Complex.add_im, Complex.add_re, Complex.im_ofReal_mul, Complex.re_ofReal_mul, zeta]
      have : 0 < ε * √3 := mul_pos hε' hs
      nlinarith

theorem zero_mem_wedgeC : (0 : ℂ) ∈ wedgeC := ⟨by simp, by rw [mir120_im]; simp⟩

theorem mir120_im_polar (z : ℂ) : (mir120 z).im = ‖z‖ * Real.sin (2 * Real.pi / 3 - z.arg) := by
  have h1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [mir120_im, Real.sin_sub, h1, h2]
  have h3 := Complex.norm_mul_cos_arg z
  have h4 := Complex.norm_mul_sin_arg z
  linear_combination (-(√3 / 2)) * h3 - (1 / 2) * h4

theorem arg_wedgeC {z : ℂ} (hz : z ∈ wedgeC) (h0 : z ≠ 0) : 0 ≤ z.arg ∧ z.arg ≤ 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  refine ⟨Complex.arg_nonneg_iff.2 hz.1, ?_⟩
  by_contra hcon
  have h1 := hz.2
  rw [mir120_im_polar] at h1
  have h2 : Real.sin (2 * Real.pi / 3 - z.arg) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Complex.arg_le_pi z])
  nlinarith [norm_pos_iff.2 h0]

/-- `z ↦ z ^ (3/2)` -/
noncomputable def p32 (z : ℂ) : ℂ := z ^ ((3 / 2 : ℝ) : ℂ)
/-- `w ↦ w ^ (2/3)` -/
noncomputable def p23 (w : ℂ) : ℂ := w ^ ((2 / 3 : ℝ) : ℂ)

theorem p32_zero : p32 0 = 0 := by
  rw [p32, Complex.zero_cpow]; exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≠ 0)
theorem p23_zero : p23 0 = 0 := by
  rw [p23, Complex.zero_cpow]; exact_mod_cast (by norm_num : (2 / 3 : ℝ) ≠ 0)

theorem p32_im (z : ℂ) : (p32 z).im = ‖z‖ ^ (3 / 2 : ℝ) * Real.sin (z.arg * (3 / 2)) := Complex.cpow_ofReal_im z _
theorem norm_p32 (z : ℂ) : ‖p32 z‖ = ‖z‖ ^ (3 / 2 : ℝ) := Complex.norm_cpow_real z _

theorem p32_im_nonneg {z : ℂ} (hz : z ∈ wedgeC) : 0 ≤ (p32 z).im := by
  by_cases h0 : z = 0
  · rw [h0, p32_zero, Complex.zero_im]
  · obtain ⟨h1, h2⟩ := arg_wedgeC hz h0
    rw [p32_im]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem wedgeO_ne {z : ℂ} (hz : z ∈ wedgeO) : z ≠ 0 := by rintro rfl; exact lt_irrefl _ hz.1

theorem p32_im_pos {z : ℂ} (hz : z ∈ wedgeO) : 0 < (p32 z).im := by
  have h0 := wedgeO_ne hz
  obtain ⟨h1, h2⟩ := arg_wedgeC ⟨hz.1.le, hz.2.le⟩ h0
  have h3 : z.arg ≠ 0 := fun h => by
    have := hz.1; rw [(Complex.arg_eq_zero_iff.1 h).2] at this; exact lt_irrefl _ this
  have h4 : z.arg ≠ 2 * Real.pi / 3 := fun h => by
    have := hz.2; rw [mir120_im_polar, h, sub_self, Real.sin_zero, mul_zero] at this; exact lt_irrefl _ this
  have h5 := lt_of_le_of_ne h1 h3.symm
  have h6 := lt_of_le_of_ne h2 h4
  rw [p32_im]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem p32_im_zero {z : ℂ} (hz : z ∈ wedgeC) (hz' : z ∉ wedgeO) : (p32 z).im = 0 := by
  by_cases h0 : z = 0
  · rw [h0, p32_zero, Complex.zero_im]
  · obtain ⟨h1, h2⟩ := arg_wedgeC hz h0
    have hn := norm_pos_iff.2 h0
    have hpi := Real.pi_pos
    have h3 : z.arg = 0 ∨ z.arg = 2 * Real.pi / 3 := by
      by_contra hcon
      rw [not_or] at hcon
      have h5 := lt_of_le_of_ne h1 (Ne.symm hcon.1)
      have h6 := lt_of_le_of_ne h2 hcon.2
      refine hz' ⟨?_, ?_⟩
      · rw [← Complex.norm_mul_sin_arg z]
        exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi h5 (by linarith))
      · rw [mir120_im_polar]
        exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    rw [p32_im]
    rcases h3 with h3 | h3
    · rw [h3, zero_mul, Real.sin_zero, mul_zero]
    · rw [h3, show 2 * Real.pi / 3 * (3 / 2) = Real.pi by ring, Real.sin_pi, mul_zero]

theorem p23_p32 {z : ℂ} (hz : z ∈ wedgeC) : p23 (p32 z) = z := by
  by_cases h0 : z = 0
  · rw [h0, p32_zero, p23_zero]
  · obtain ⟨h1, h2⟩ := arg_wedgeC hz h0
    have hpi := Real.pi_pos
    have e : (Complex.log z * ((3 / 2 : ℝ) : ℂ)).im = z.arg * (3 / 2) := by rw [Complex.im_mul_ofReal, Complex.log_im]
    rw [p23, p32, ← Complex.cpow_mul _ (by rw [e]; nlinarith) (by rw [e]; linarith), ← Complex.ofReal_mul]
    norm_num

theorem p23_mem {w : ℂ} (hw : 0 ≤ w.im) : p23 w ∈ wedgeC ∧ p32 (p23 w) = w := by
  by_cases h0 : w = 0
  · subst h0; rw [p23_zero]; exact ⟨zero_mem_wedgeC, p32_zero⟩
  · have hpi := Real.pi_pos
    have h1 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 hw
    have h2 := Complex.arg_le_pi w
    have h3 : 0 ≤ ‖w‖ ^ (2 / 3 : ℝ) := by positivity
    have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have s2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [p23, Complex.cpow_ofReal_im]
      exact mul_nonneg h3 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · have h4 : (mir120 (p23 w)).im = ‖w‖ ^ (2 / 3 : ℝ) * Real.sin (2 * Real.pi / 3 - w.arg * (2 / 3)) := by
        rw [mir120_im, p23, Complex.cpow_ofReal_im, Complex.cpow_ofReal_re, Real.sin_sub, s1, s2]; ring
      rw [h4]
      exact mul_nonneg h3 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · have e : (Complex.log w * ((2 / 3 : ℝ) : ℂ)).im = w.arg * (2 / 3) := by rw [Complex.im_mul_ofReal, Complex.log_im]
      rw [p32, p23, ← Complex.cpow_mul _ (by rw [e]; nlinarith) (by rw [e]; linarith), ← Complex.ofReal_mul]
      norm_num

theorem p32_continuousAt {z : ℂ} (hz : z ∈ wedgeC) : ContinuousAt p32 z := by
  refine Complex.continuousAt_cpow_const_of_re_pos ?_ (by rw [Complex.ofReal_re]; norm_num)
  by_cases h : z.im = 0
  · left
    have h1 := hz.2
    rw [mir120_im, h] at h1
    have hs : (0 : ℝ) < √3 := by positivity
    by_contra hcon
    nlinarith [not_le.1 hcon]
  · exact Or.inr h

theorem p32_hasDerivAt {z : ℂ} (hz : 0 < z.im) : ∃ d : ℂ, HasDerivAt p32 d z ∧ d ^ 6 = (3 / 2) ^ 6 * p32 z ^ 2 := by
  have hs : z ∈ Complex.slitPlane := Or.inr hz.ne'
  have h := (hasDerivAt_id z).cpow_const (c := ((3 / 2 : ℝ) : ℂ)) hs
  refine ⟨_, h, ?_⟩
  simp only [id, mul_one]
  rw [p32, mul_pow, ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  push_cast
  norm_num

/-! ### the Cayley map near the circle -/

theorem cayInv_cay {z : ℂ} (hz : z + Complex.I ≠ 0) : cayInv (cay z) = z := PlaneExample.cayInv_cay hz

theorem cay_inj {z w : ℂ} (hz : z + Complex.I ≠ 0) (hw : w + Complex.I ≠ 0) (h : cay z = cay w) : z = w := by
  rw [← cayInv_cay hz, h, cayInv_cay hw]

theorem cay_ne_one (z : ℂ) : cay z ≠ 1 := by
  intro h
  by_cases hz : z + Complex.I = 0
  · rw [cay, hz, div_zero] at h; exact zero_ne_one h
  · rw [cay, div_eq_one_iff_eq hz] at h
    have := congrArg Complex.im h
    simp at this; linarith

theorem cay_cayInv {w : ℂ} (hw : w ≠ 1) : cayInv w + Complex.I ≠ 0 ∧ cay (cayInv w) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 hw.symm
  have e1 : cayInv w + Complex.I = 2 * Complex.I / (1 - w) := by unfold cayInv; field_simp; ring
  have e2 : cayInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by unfold cayInv; field_simp; ring
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := by simp
  refine ⟨by rw [e1]; exact div_ne_zero h2 h1, ?_⟩
  rw [cay, e1, e2]; field_simp

/-- inside / on / outside of the disk is above / on / below the axis -/
theorem norm_cay_sign {ξ : ℂ} (h : ξ + Complex.I ≠ 0) :
    (‖cay ξ‖ < 1 ↔ 0 < ξ.im) ∧ (‖cay ξ‖ ≤ 1 ↔ 0 ≤ ξ.im) ∧ (‖cay ξ‖ = 1 ↔ ξ.im = 0) := by
  have h1 := norm_pos_iff.2 h
  have h2 := normSq_cay_aux ξ
  have h3 := norm_nonneg (ξ - Complex.I)
  have e : ‖cay ξ‖ = ‖ξ - Complex.I‖ / ‖ξ + Complex.I‖ := by rw [cay, norm_div]
  have a1 : ‖cay ξ‖ < 1 ↔ 0 < ξ.im := by
    rw [e, div_lt_one h1]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have a2 : ‖cay ξ‖ ≤ 1 ↔ 0 ≤ ξ.im := by
    rw [e, div_le_one h1]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  refine ⟨a1, a2, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact le_antisymm (not_lt.1 fun h' => (a1.2 h').ne h) (a2.1 h.le)
  · exact le_antisymm (a2.2 h.ge) (not_lt.1 fun h' => (a1.1 h').ne' h)

/-- the flat equation in the disk is the flat equation in the upper half plane -/
theorem disk_flat (R : ℂ → ℂ) {Ξ : ℂ → ℂ} {Ξ' z : ℂ} (hd : HasDerivAt Ξ Ξ' z) (him : 0 < (Ξ z).im) :
    deriv (fun z => cay (Ξ z)) z ^ 6 * diskR R (cay (Ξ z)) = Ξ' ^ 6 * R (Ξ z) := by
  have h0 : Ξ z + Complex.I ≠ 0 := add_I_ne him.le
  have h1 : HasDerivAt (fun z => cay (Ξ z)) (deriv cay (Ξ z) * Ξ') z := (hasDerivAt_cay h0).differentiableAt.hasDerivAt.comp z hd
  have h2 : deriv cay (Ξ z) ^ 6 * (1 * deriv cayInv (cay (Ξ z)) ^ 6) = 1 := PlaneExample.cay_flat him
  rw [h1.deriv, diskR, cayInv_cay h0]
  linear_combination (Ξ' ^ 6 * R (Ξ z)) * h2

/-- the same at infinity: `χ = -cay U`, `ξ = -1/U` -/
theorem disk_flat_inf (R : ℂ → ℂ) {U : ℂ → ℂ} {U' z : ℂ} (hd : HasDerivAt U U' z) (him : 0 < (U z).im) :
    deriv (fun z => -cay (U z)) z ^ 6 * diskR R (-cay (U z)) = U' ^ 6 * ((U z)⁻¹ ^ 12 * R (-(U z)⁻¹)) := by
  have h0 : U z ≠ 0 := by intro h; rw [h] at him; exact lt_irrefl _ him
  have h1 : HasDerivAt (fun z => -(U z)⁻¹) (-(-U' / U z ^ 2)) z := (hd.inv h0).neg
  have h2 : 0 < (-(U z)⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos him (Complex.normSq_pos.2 h0)
  have h3 := disk_flat R h1 h2
  have h4 : (fun z => -cay (U z)) =ᶠ[𝓝 z] fun z => cay (-(U z)⁻¹) := by
    filter_upwards [hd.continuousAt.eventually_ne h0] with s hs
    rw [cay_neg_inv hs]
  rw [h4.deriv_eq, ← cay_neg_inv h0, h3]
  field_simp

/-! ### a coordinate at a wall -/

set_option maxHeartbeats 1000000 in
/-- everything that a chart at a wall needs of `Ψ w = c · cay (x₀ + w j(w))` -/
theorem wall_map {c : ℂ} (hc : ‖c‖ = 1) (x₀ : ℝ) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ r > 0, InjOn (fun w => c * cay (x₀ + w * j w)) (ball 0 r) ∧
      DifferentiableOn ℂ (fun w => c * cay (x₀ + w * j w)) (ball 0 r) ∧
      (∀ w ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (fun w => w * j w) w ∧ (0 < w.im → 0 < (w * j w).im ∧ ‖c * cay (x₀ + w * j w)‖ < 1) ∧
        (w.im = 0 → ‖c * cay (x₀ + w * j w)‖ = 1)) ∧
      ∀ s > 0, (fun w => c * cay (x₀ + w * j w)) '' ({w | 0 ≤ w.im} ∩ ball 0 s) ∈ 𝓝[closedBall 0 1] (c * cay x₀) := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  set G : ℂ → ℂ := fun w => w * j w with hG
  set Ψ : ℂ → ℂ := fun w => c * cay (x₀ + w * j w) with hΨ
  have hG0 : G 0 = 0 := by simp [hG]
  have hx : (x₀ : ℂ) + G 0 + Complex.I ≠ 0 := by rw [hG0, add_zero]; exact add_I_ne (by simp)
  have hGa : AnalyticAt ℂ G 0 := hj.analytic_mul
  have hGd : HasDerivAt G (j 0) 0 := hj.hasDerivAt_mul
  have hj0 : j 0 ≠ 0 := by intro h; have := hj.pos; rw [h] at this; simp at this
  have hΨd : HasDerivAt Ψ (c * (2 * Complex.I / (x₀ + G 0 + Complex.I) ^ 2 * j 0)) 0 := by
    have h1 : HasDerivAt (fun w => (x₀ : ℂ) + G w) (j 0) 0 := hGd.const_add (x₀ : ℂ)
    have h2 : HasDerivAt (fun w => cay (x₀ + G w)) (2 * Complex.I / (x₀ + G 0 + Complex.I) ^ 2 * j 0) 0 :=
      HasDerivAt.comp (h₂ := cay) (h := fun w => (x₀ : ℂ) + G w) (0 : ℂ) (hasDerivAt_cay hx) h1
    exact h2.const_mul c
  have hΨ0 : Ψ 0 = c * cay x₀ := by simp [hΨ]
  have hΨa : AnalyticAt ℂ Ψ 0 := by
    have h1 : AnalyticAt ℂ cay (x₀ + G 0) := by rw [hG0, add_zero]; exact analyticAt_cay x₀
    have h2 : AnalyticAt ℂ (fun w => (x₀ : ℂ) + G w) 0 := analyticAt_const.add hGa
    have h3 : AnalyticAt ℂ (fun w => cay (x₀ + G w)) 0 := AnalyticAt.comp_of_eq (g := cay) (f := fun w => (x₀ : ℂ) + G w) h1 h2 rfl
    exact analyticAt_const.mul h3
  have hd : deriv Ψ 0 ≠ 0 := by
    rw [hΨd.deriv]
    exact mul_ne_zero hc0 (mul_ne_zero (div_ne_zero (by simp) (pow_ne_zero 2 hx)) hj0)
  obtain ⟨r₁, hr₁, hinj⟩ := inj_near hΨa hd
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), (x₀ : ℂ) + G w + Complex.I ≠ 0 :=
    ((continuousAt_const.add hGa.continuousAt).add continuousAt_const).eventually_ne hx
  obtain ⟨r₂, hr₂, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (((hne.and hj.sign).and hGa.eventually_analyticAt).and hΨa.eventually_analyticAt)
  have him : ∀ w, ((x₀ : ℂ) + G w).im = (G w).im := by intro w; simp
  have hnorm : ∀ w, ‖Ψ w‖ = ‖cay (x₀ + G w)‖ := by intro w; simp only [hΨ]; rw [norm_mul, hc, one_mul]
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hinj.mono (ball_subset_ball (min_le_left _ _)), fun w hw => ?_, fun w hw => ?_, fun s hs => ?_⟩
  · exact (hB w (ball_subset_ball (min_le_right _ _) hw)).2.differentiableAt.differentiableWithinAt
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hB w (ball_subset_ball (min_le_right _ _) hw)
    have h4 := norm_cay_sign h1
    rw [him] at h4
    refine ⟨h3.differentiableAt, fun h => ⟨h2.1.1 h, ?_⟩, fun h => ?_⟩
    · exact (hnorm w).trans_lt (h4.1.2 (h2.1.1 h))
    · exact (hnorm w).trans (h4.2.2.2 (h2.2.1 h))
  · have h1 : Ψ '' ball 0 (min s r₂) ∈ 𝓝 (Ψ 0) := by
      rw [← map_nhds_near hΨa hd]; exact image_mem_map (ball_mem_nhds 0 (lt_min hs hr₂))
    rw [← hΨ0]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hy1
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hB w (ball_subset_ball (min_le_right _ _) hw)
    have h4 := norm_cay_sign h1
    rw [him] at h4
    rw [mem_closedBall_zero_iff, hnorm w, h4.2.1] at hy1
    refine ⟨w, ⟨?_, ball_subset_ball (min_le_left _ _) hw⟩, rfl⟩
    by_contra hcon
    have h5 : w.im < 0 := not_le.1 hcon
    rcases hy1.eq_or_lt with h6 | h6
    · exact h5.ne (h2.2.2 h6.symm)
    · linarith [h2.1.2 h6]

end RoundLean
