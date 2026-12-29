/-
A holomorphic bijection `f` onto the open unit disk satisfies `|f| → 1` at the boundary.  And: a holomorphic function that is real at a
point of the real axis and has positive imaginary part above the axis has a positive derivative there.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening

open Metric Set Filter Topology

namespace RoundLean

/-! ### `|f| → 1` -/

/-- the points where `|f| ≤ r < 1` form a compact set.  (`Q` need not be bounded or simply connected.) -/
theorem isCompact_sublevel {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Q)
    (hb : BijOn f Q (ball 0 1)) {r : ℝ} (hr : r < 1) : IsCompact {w | w ∈ Q ∧ ‖f w‖ ≤ r} := by
  have hopen : ∀ s ⊆ Q, IsOpen s → IsOpen (f '' s) := by
    refine ((hf.analyticOnNhd hQ).is_constant_or_isOpen hc).resolve_left ?_
    rintro ⟨w, hw⟩
    obtain ⟨a, ha, ha'⟩ := hb.surjOn (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)
    obtain ⟨b, hb', hb''⟩ := hb.surjOn (show (1 / 2 : ℂ) ∈ ball (0:ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
    rw [hw a ha] at ha'
    rw [hw b hb', ha'] at hb''
    norm_num at hb''
  set g := Function.invFunOn f Q with hg
  have hgl : ∀ z ∈ Q, g (f z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  have hgr : ∀ y ∈ ball (0:ℂ) 1, f (g y) = y := fun y hy => hb.surjOn.rightInvOn_invFunOn hy
  have hgm : ∀ y ∈ ball (0:ℂ) 1, g y ∈ Q := fun y hy => hb.surjOn.mapsTo_invFunOn hy
  have hgc : ContinuousOn g (ball 0 1) := by
    rw [_root_.continuousOn_iff']
    intro t ht
    refine ⟨f '' (t ∩ Q), hopen _ inter_subset_right (ht.inter hQ), ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g y, ⟨h1, hgm y h2⟩, hgr y h2⟩, h2⟩
    · rintro ⟨⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
      exact ⟨by show g (f z) ∈ t; rwa [hgl z h2], h3⟩
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have e : {w | w ∈ Q ∧ ‖f w‖ ≤ r} = g '' closedBall 0 r := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨f w, by simpa using h2, hgl w h1⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hgm y (hsub hy), by rw [hgr y (hsub hy)]; simpa using hy⟩
  rw [e]
  exact (isCompact_closedBall _ _).image_of_continuousOn (hgc.mono hsub)

/-- near the complement of `Q` one has `|f| > r`, uniformly -/
theorem norm_gt_near_compl {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Q)
    (hb : BijOn f Q (ball 0 1)) {r : ℝ} (hr : r < 1) : ∃ d > 0, ∀ w ∈ Q, ∀ p ∉ Q, dist w p ≤ d → r < ‖f w‖ := by
  obtain ⟨d, hd, hsub⟩ := (isCompact_sublevel hQ hc hf hb hr).exists_cthickening_subset_open hQ fun w hw => hw.1
  refine ⟨d, hd, fun w hw p hp hwp => ?_⟩
  by_contra hcon
  refine hp (hsub (mem_cthickening_of_dist_le p w d _ ⟨hw, not_lt.1 hcon⟩ ?_))
  rwa [dist_comm]

/-- **`|f(w)| → 1` when `w` tends to a boundary point of `Q`** -/
theorem tendsto_norm_one {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Q)
    (hb : BijOn f Q (ball 0 1)) {p : ℂ} (hp : p ∉ Q) : Tendsto (fun w => ‖f w‖) (𝓝[Q] p) (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨d, hd, h⟩ := norm_gt_near_compl hQ hc hf hb hr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hd)] with w h1 h2
    exact h w h1 p hp h2
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with w h1
    have := hb.mapsTo h1
    rw [mem_ball_zero_iff] at this
    linarith

/-! ### the derivative on the real axis is positive -/

/-- the leading coefficient of a function with positive imaginary part above the axis -/
theorem upper_limit {G g : ℂ → ℂ} {x₀ : ℝ} {k : ℕ} (hg : ContinuousAt g x₀)
    (hG : ∀ᶠ z in 𝓝 (x₀ : ℂ), G z - G x₀ = (z - x₀) ^ k * g z) (h0 : (G x₀).im = 0)
    (hup : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ), 0 < (G z).im) {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    0 ≤ (Complex.exp ((k * φ : ℝ) * Complex.I) * g x₀).im := by
  -- it is enough to look at `0 < φ < π`
  have key : ∀ φ ∈ Ioo 0 Real.pi, 0 ≤ (Complex.exp ((k * φ : ℝ) * Complex.I) * g x₀).im := by
    intro φ hφ
    set p : ℝ → ℂ := fun t => x₀ + t * Complex.exp (φ * Complex.I) with hp
    have hpc : Continuous p := by fun_prop
    have hp0 : p 0 = x₀ := by simp [hp]
    have hpt : Tendsto p (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by
      have := hpc.tendsto 0
      rw [hp0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpu : Tendsto p (𝓝[>] 0) (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hpt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 < (p t).im
      simp only [hp, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_add]
      exact mul_pos ht (Real.sin_pos_of_mem_Ioo hφ)
    have hlim : Tendsto (fun t => (Complex.exp ((k * φ : ℝ) * Complex.I) * g (p t)).im) (𝓝[>] 0)
        (𝓝 (Complex.exp ((k * φ : ℝ) * Complex.I) * g x₀).im) :=
      (Complex.continuous_im.tendsto _).comp ((hg.tendsto.comp hpt).const_mul _)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, hpt.eventually hG, hpu.eventually hup] with t ht h1 h2
    have e1 : (p t - x₀) ^ k = ((t ^ k : ℝ) : ℂ) * Complex.exp ((k * φ : ℝ) * Complex.I) := by
      simp only [hp, add_sub_cancel_left, mul_pow]
      rw [← Complex.exp_natCast_mul]
      push_cast; ring_nf
    rw [e1, mul_assoc] at h1
    have h3 := congrArg Complex.im h1
    rw [Complex.sub_im, h0, sub_zero, Complex.im_ofReal_mul] at h3
    rw [h3] at h2
    exact ((mul_pos_iff_of_pos_left (pow_pos ht k)).1 h2).le
  have hcl : IsClosed {φ : ℝ | 0 ≤ (Complex.exp ((k * φ : ℝ) * Complex.I) * g x₀).im} :=
    isClosed_le continuous_const (by fun_prop)
  have h1 : Icc 0 Real.pi ⊆ {φ : ℝ | 0 ≤ (Complex.exp ((k * φ : ℝ) * Complex.I) * g x₀).im} := by
    rw [← closure_Ioo Real.pi_pos.ne]
    exact closure_minimal key hcl
  exact h1 hφ

/-- **The derivative on the axis is positive.**  That `G` is real on the axis is asked only at the point `x₀`. -/
theorem deriv_pos_of_upper {G : ℂ → ℂ} {x₀ : ℝ} (hG : AnalyticAt ℂ G x₀) (h0 : (G x₀).im = 0)
    (hup : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ), 0 < (G z).im) : (deriv G x₀).im = 0 ∧ 0 < (deriv G x₀).re := by
  have hF : AnalyticAt ℂ (fun z => G z - G x₀) x₀ := hG.sub analyticAt_const
  -- `G` is not constant near `x₀`
  have htop : analyticOrderAt (fun z => G z - G x₀) x₀ ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    have hne : (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
      simp
    obtain ⟨z, h1, h2⟩ := (hup.and (eventually_nhdsWithin_of_eventually_nhds h)).exists
    rw [sub_eq_zero.1 h2, h0] at h1
    exact lt_irrefl _ h1
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨g, hg, hgne, hfac⟩ := hF.analyticOrderAt_eq_natCast.1 hk.symm
  simp only [smul_eq_mul] at hfac
  have hpos := fun φ hφ => upper_limit (φ := φ) hg.continuousAt hfac h0 hup hφ
  have hpi := Real.pi_pos
  have hval : ∀ θ : ℝ, (Complex.exp ((θ : ℝ) * Complex.I) * g x₀).im = Real.cos θ * (g x₀).im + Real.sin θ * (g x₀).re := by
    intro θ; rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [hval] at hpos
  -- the order is 1
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hfac.self_of_nhds
    simp only [sub_self, pow_zero, one_mul] at this
    exact hgne this.symm
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hkp : (0:ℝ) < k := by linarith
    have hin : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → Real.pi * c / k ∈ Icc 0 Real.pi := by
      intro c hc hc2
      refine ⟨by positivity, (div_le_iff₀ hkp).2 ?_⟩
      exact mul_le_mul_of_nonneg_left (hc2.trans hk2) hpi.le
    have hmul : ∀ c : ℝ, (k:ℝ) * (Real.pi * c / k) = Real.pi * c := fun c => by field_simp
    have a1 := hpos _ (hin 0 (by norm_num) (by norm_num))
    have a2 := hpos _ (hin 1 (by norm_num) (by norm_num))
    have a3 := hpos _ (hin (1 / 2) (by norm_num) (by norm_num))
    have a4 := hpos _ (hin (3 / 2) (by norm_num) (by norm_num))
    rw [hmul] at a1 a2 a3 a4
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at a3
    rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at a4
    rw [mul_zero, Real.cos_zero, Real.sin_zero] at a1
    rw [mul_one, Real.cos_pi, Real.sin_pi] at a2
    apply hgne
    apply Complex.ext
    · show (g x₀).re = 0; linarith
    · show (g x₀).im = 0; linarith
  subst hk1
  -- the derivative is `g x₀`
  have hder : deriv G x₀ = g x₀ := by
    have h1 : HasDerivAt (fun z => G x₀ + (z - x₀) * g z) (g x₀) x₀ := by
      have h2 := (((hasDerivAt_id (x₀ : ℂ)).sub_const (x₀ : ℂ)).mul hg.differentiableAt.hasDerivAt).const_add (G x₀)
      simpa using h2
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hfac] with z hz
    rw [pow_one] at hz
    linear_combination hz
  have b1 := hpos 0 ⟨le_rfl, hpi.le⟩
  have b2 := hpos Real.pi ⟨hpi.le, le_rfl⟩
  have b3 := hpos (Real.pi / 2) ⟨by linarith, by linarith⟩
  simp only [Nat.cast_one, one_mul, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at b1 b2 b3
  have him : (g x₀).im = 0 := by linarith
  rw [hder]
  refine ⟨him, lt_of_le_of_ne (by linarith) fun h => hgne ?_⟩
  exact Complex.ext h.symm him

end RoundLean
