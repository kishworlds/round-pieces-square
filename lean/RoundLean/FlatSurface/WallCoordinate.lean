/-
The coordinate along a wall (`WallCoordStmt`).  Near a wall every chart agrees with one of the charts of `FlatSurface/ChartExists.lean`,
`χ t = c · cay (x₀ + t j(t))`, and the flat equation says that the real coordinate `x₀ + t j(t)` runs with the speed `1 / ‖f₀‖`; so `t` is the
length along the wall.
-/
import RoundLean.FlatSurface.WallLength
import RoundLean.FlatSurface.WallStatement
import RoundLean.FlatSurface.Atlas
import RoundLean.FlatSurface.Development

open Metric Set Filter Topology MeasureTheory

namespace RoundLean.Assembly

variable {K : ℕ}

/-! ### the form of a chart at a point of a wall -/

theorem closure_upper : closure {z : ℂ | 0 < z.im} = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0

set_option maxHeartbeats 2000000 in
/-- near a point `β` of a wall, which is no corner, a chart has the form `c₀ cay (x₀ + z j(z))` in the coordinate `β + u z` -/
theorem wall_local {p : Par K} (hp : Surface.IsParam p) (c : LocalChart p) {β u : ℂ} (hβ : ‖β‖ < c.rad) (hu : u ^ 6 = 1) {r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ ball (0 : ℂ) r, (β + u * z ∈ c.kind.M ↔ 0 < z.im)) (hnc : ∀ j, c.χ β ≠ cay (p.1 j)) :
    ∃ (c₀ : ℂ) (x₀ : ℝ) (j : ℂ → ℂ), (c₀ = 1 ∨ c₀ = -1 ∧ x₀ = 0) ∧ AxisCoord j ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → c.χ (β + u * z) = c₀ * cay (x₀ + z * j z)) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → deriv (fun z => c₀ * cay (x₀ + z * j z)) z ^ 6 * diskR (sextic p) (c₀ * cay (x₀ + z * j z)) = 1 := by
  have hun := sixth_norm hu
  have hβM : β ∉ c.kind.M := fun h => by
    have := (hM 0 (mem_ball_self hr)).1 (by simpa using h); simp at this
  -- the chart is a model chart
  have hC : ModelChart (diskR (sextic p)) c.kind.M (ball 0 c.rad) c.χ := by
    have hs := c.spec
    revert hs hβM
    cases c.kind with
    | plane => exact fun h _ => absurd (mem_univ _) h
    | half => exact fun _ hs => hs.1
    | wedge i => exact fun _ hs => hs.1
    | cone l => exact fun h _ => absurd (mem_univ _) h
  set r₁ := min r (c.rad - ‖β‖) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr (by linarith)
  have hσb : ∀ z ∈ ball (0 : ℂ) r₁, β + u * z ∈ ball (0 : ℂ) c.rad := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 : ‖β + u * z‖ ≤ ‖β‖ + ‖z‖ := by
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, hun, one_mul]
    have h2 : r₁ ≤ c.rad - ‖β‖ := min_le_right _ _
    linarith
  have hσM : ∀ z ∈ ball (0 : ℂ) r₁, (β + u * z ∈ c.kind.M ↔ 0 < z.im) := fun z hz => hM z (ball_subset_ball (min_le_left _ _) hz)
  have hσc : Continuous fun z : ℂ => β + u * z := by fun_prop
  have hσcl : ∀ z ∈ closure {z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) r₁, β + u * z ∈ closure c.kind.M := by
    intro z hz
    have h1 : z ∈ closure ({z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) r₁) := isOpen_ball.closure_inter hz
    have h2 : (fun z : ℂ => β + u * z) '' ({z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) r₁) ⊆ c.kind.M := by
      rintro _ ⟨x, hx, rfl⟩; exact (hσM x hx.2).2 hx.1
    exact closure_mono h2 (image_closure_subset_closure_image hσc ⟨z, h1, rfl⟩)
  set ψ : ℂ → ℂ := fun z => c.χ (β + u * z) with hψ
  have hder : ∀ z ∈ {z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) r₁, HasDerivAt ψ (deriv c.χ (β + u * z) * u) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => β + u * z) u z := by simpa using ((hasDerivAt_id z).const_mul u).const_add β
    exact ((hC.diff.differentiableAt ((hC.openM.inter hC.openB).mem_nhds ⟨(hσM z hz.2).2 hz.1, hσb z hz.2⟩)).hasDerivAt).comp z h1
  have hψC : ModelChart (diskR (sextic p)) {z : ℂ | 0 < z.im} (ball 0 r₁) ψ := by
    refine ⟨isOpen_lt continuous_const Complex.continuous_im, convex_halfSpace_im_gt 0, isOpen_ball, convex_ball _ _, ?_, ?_, ?_, ?_, ?_⟩
    · exact hC.cont.comp hσc.continuousOn fun z hz => ⟨hσcl z hz, hσb z hz.2⟩
    · exact fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(hder z hz).deriv, mul_pow, hu, mul_one]
      exact hC.flat _ ⟨(hσM z hz.2).2 hz.1, hσb z hz.2⟩
    · exact fun z hz => hC.inner _ ⟨(hσM z hz.2).2 hz.1, hσb z hz.2⟩
    · intro z hz
      refine hC.wall _ ⟨⟨hσcl z ⟨frontier_subset_closure hz.1, hz.2⟩, ?_⟩, hσb z hz.2⟩
      rw [hC.openM.interior_eq, hσM z hz.2]
      rw [Complex.frontier_setOfPred_lt_im] at hz
      exact fun h => h.ne' hz.1
  set q := c.χ β with hq
  have hψ0 : ψ 0 = q := by simp [hψ, hq]
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₁ := mem_ball_self hr₁0
  have h0c : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by rw [closure_upper]; simp
  have hqn : ‖q‖ = 1 := by
    rw [← hψ0]; exact hψC.wall 0 ⟨by rw [Complex.frontier_setOfPred_lt_im]; simp, h0b⟩
  -- the chart of `FlatSurface/ChartExists.lean` at the same point
  obtain ⟨c₂, hc₂⟩ := chartStmt K p hp q (by rw [mem_closedBall_zero_iff, hqn])
  have hk : c₂.kind = .half := by
    have hs := c₂.spec
    cases hk : c₂.kind with
    | plane =>
      rw [hk] at hs
      have := ModelChart.inner hs 0 ⟨mem_univ _, mem_ball_self c₂.rad_pos⟩
      rw [hc₂, hqn] at this; exact absurd this (lt_irrefl _)
    | half => rfl
    | wedge i => exact absurd (hc₂.symm.trans (c₂.wedge_center hk)) (hnc i)
    | cone l =>
      rw [hk] at hs
      have := mem_ball_zero_iff.1 (hs.2.1 (mem_ball_self c₂.rad_pos))
      rw [hc₂, hqn] at this; exact absurd this (lt_irrefl _)
  have hS := c₂.spec
  have hinj := c₂.inj
  have hnear := c₂.near (c₂.rad / 2) (half_pos c₂.rad_pos) (half_le_self c₂.rad_pos.le)
  rw [hk] at hS hinj hnear
  rw [hc₂] at hnear
  have hinj : InjOn c₂.χ (closure {z : ℂ | 0 < z.im} ∩ ball 0 c₂.rad) := hinj
  have hnear : c₂.χ '' (closure {z : ℂ | 0 < z.im} ∩ ball 0 (c₂.rad / 2)) ∈ 𝓝[closedBall 0 1] q := hnear
  obtain ⟨h₂, c₀, x₀, j, hc₀, hj, hform⟩ := hS
  have hr₂ := c₂.rad_pos
  have hψcc : ContinuousWithinAt ψ (closure {z : ℂ | 0 < z.im}) 0 := by
    have hn : closure {z : ℂ | 0 < z.im} ∩ ball 0 r₁ ∈ 𝓝[closure {z : ℂ | 0 < z.im}] 0 := inter_mem_nhdsWithin _ (ball_mem_nhds 0 hr₁0)
    exact (hψC.cont 0 ⟨h0c, h0b⟩).mono_of_mem_nhdsWithin hn
  have hupo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- a common point
  obtain ⟨t, ht0, htb, htr, t', ht', htt⟩ : ∃ t : ℂ, 0 < t.im ∧ t ∈ ball (0 : ℂ) r₁ ∧ ‖t‖ < c₂.rad / 2 ∧
      ∃ t' ∈ closure {z : ℂ | 0 < z.im} ∩ ball 0 (c₂.rad / 2), c₂.χ t' = ψ t := by
    have h1 : Tendsto ψ (𝓝[{z : ℂ | 0 < z.im}] 0) (𝓝[closedBall 0 1] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := hψcc
        rw [← hψ0]; exact h2.tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr₁0)] with z h1 h2
        rw [mem_closedBall_zero_iff]; exact (hψC.inner z ⟨h1, h2⟩).le
    have : (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0c
    have g1 : ∀ᶠ t in 𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ), t ∈ {z : ℂ | 0 < z.im} := self_mem_nhdsWithin
    have g2 : ∀ᶠ t in 𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ), t ∈ ball (0 : ℂ) r₁ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr₁0)
    have g3 : ∀ᶠ t in 𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ), t ∈ ball (0 : ℂ) (c₂.rad / 2) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (half_pos hr₂))
    obtain ⟨t, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((g1.and g2).and g3).and (h1.eventually hnear)).exists
    obtain ⟨t', h7, h8⟩ := h6
    exact ⟨t, h3, h4, mem_ball_zero_iff.1 h5, t', h7, h8⟩
  have hhalf : ball (0 : ℂ) (c₂.rad / 2) ⊆ ball 0 c₂.rad := ball_subset_ball (by linarith)
  have ht'0 : 0 < t'.im := by
    have h1 := ht'.1
    rw [closure_upper] at h1
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 := h₂.wall t' ⟨by rw [Complex.frontier_setOfPred_lt_im]; exact h2.symm, hhalf ht'.2⟩
    rw [htt] at h3
    exact (hψC.inner t ⟨ht0, htb⟩).ne h3
  obtain ⟨ε, hε, hT⟩ := chart_transition hψC h₂ ⟨ht0, htb⟩ ⟨ht'0, hhalf ht'.2⟩ htt.symm
  have hεn := sixth_norm hε
  -- the transition is `z ↦ ε z`
  have hb : t' + ε * (0 - t) = 0 := by
    have h1 : t' + ε * (0 - t) ∈ ball (0 : ℂ) c₂.rad := by
      rw [mem_ball_zero_iff]
      have h2 := mem_ball_zero_iff.1 ht'.2
      have h3 : ‖t' + ε * (0 - t)‖ ≤ ‖t'‖ + ‖t‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, hεn, one_mul, zero_sub, norm_neg]
      linarith
    obtain ⟨h4, h5, -⟩ := hT 0 ⟨h0c, h0b⟩ h1
    refine hinj ⟨h4, h1⟩ ⟨h0c, mem_ball_self hr₂⟩ ?_
    rw [← h5, hψ0, hc₂]
  have hτ : ∀ z, t' + ε * (z - t) = ε * z := fun z => by linear_combination hb
  have hT' : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < min r₁ c₂.rad → 0 ≤ (ε * z).im ∧ ψ z = c₂.χ (ε * z) ∧ (0 < z.im ↔ 0 < (ε * z).im) := by
    intro z hz hz'
    have h1 : z ∈ ball (0 : ℂ) r₁ := mem_ball_zero_iff.2 (hz'.trans_le (min_le_left _ _))
    have h2 := hT z ⟨by rw [closure_upper]; exact hz, h1⟩ (by
      rw [hτ, mem_ball_zero_iff, norm_mul, hεn, one_mul]; exact hz'.trans_le (min_le_right _ _))
    rw [hτ, closure_upper] at h2
    exact h2
  have hε1 : ε = 1 := by
    set s := min r₁ c₂.rad / 2 with hs
    have hm : 0 < min r₁ c₂.rad := lt_min hr₁0 hr₂
    have hs0 : 0 < s := by positivity
    have hsn : ‖(s : ℂ)‖ < min r₁ c₂.rad := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; linarith
    have h1 := (hT' s (by simp) hsn).1
    have h2 := (hT' (-s) (by simp) (by rwa [norm_neg])).1
    have h3 := (hT' (s * Complex.I) (by simp; exact hs0.le) (by rwa [norm_mul, Complex.norm_I, mul_one])).2.2.1 (by simp; exact hs0)
    simp only [mul_neg, Complex.neg_im, Complex.im_mul_ofReal] at h1 h2
    have h4 : ε.im = 0 := by nlinarith
    have h5 : 0 < ε.re := by
      have : (ε * (s * Complex.I)).im = ε.re * s := by simp
      rw [this] at h3; exact pos_of_mul_pos_left h3 hs0.le
    have e1 : ε = (ε.re : ℂ) := Complex.ext (by simp) (by simpa using h4)
    rw [e1, Complex.norm_real, Real.norm_of_nonneg h5.le] at hεn
    rw [e1, hεn, Complex.ofReal_one]
  have hform' := eventually_nhdsWithin_iff.1 hform
  have hb2 := ball_mem_nhds (0 : ℂ) (lt_min hr₁0 hr₂)
  refine ⟨c₀, x₀, j, hc₀, hj, ?_, ?_⟩
  · filter_upwards [hform', hb2] with z h1 h2 h3
    have h4 := (hT' z h3 (mem_ball_zero_iff.1 h2)).2.1
    rw [hε1, one_mul] at h4
    exact h4.trans (h1 h3)
  · obtain ⟨r₃, hr₃, hB⟩ := Metric.eventually_nhds_iff_ball.1 hform'
    filter_upwards [ball_mem_nhds (0 : ℂ) hr₃, ball_mem_nhds (0 : ℂ) hr₂] with z h1 h2 h3
    have h4 : (fun z => c₀ * cay (x₀ + z * j z)) =ᶠ[𝓝 z] c₂.χ := by
      filter_upwards [isOpen_ball.mem_nhds h1, hupo.mem_nhds (show z ∈ {z : ℂ | 0 < z.im} from h3)] with s hs hs'
      exact (hB s hs (le_of_lt hs')).symm
    have h5 := hB z h1 h3.le
    rw [h4.deriv_eq, ← h5]
    exact h₂.flat z ⟨h3, h2⟩

set_option maxHeartbeats 2000000 in
/-- the real coordinate along the wall, and its speed -/
theorem wall_speed {j : ℂ → ℂ} (hj : AxisCoord j) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (hflat : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → deriv (fun z => z * j z) z ^ 6 * H (z * j z) = 1) :
    ∃ (r : ℝ) (y y' : ℝ → ℝ), 0 < r ∧ y 0 = 0 ∧ ∀ t ∈ Ioo (-r) r, HasDerivAt y (y' t) t ∧ 0 < y' t ∧ (t : ℂ) * j t = y t ∧
      y' t ^ 6 * ‖H (y t)‖ = 1 := by
  set G : ℂ → ℂ := fun z => z * j z with hG
  have hGa : AnalyticAt ℂ G 0 := hj.analytic_mul
  have hG0 : G 0 = 0 := by simp [hG]
  have hΘ : AnalyticAt ℂ (fun z => deriv G z ^ 6 * H (G z)) 0 :=
    (hGa.deriv.pow 6).mul (AnalyticAt.comp_of_eq hH hGa hG0)
  have ht : Tendsto (fun η : ℝ => (η : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun η : ℝ => (η : ℂ) * Complex.I := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have : (0 : ℝ) < η := hη
      simpa using this.ne'
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv G z ^ 6 * H (G z) = 1 := by
    refine (hΘ.frequently_eq_iff_eventually_eq analyticAt_const).1 (ht.frequently (Eventually.frequently ?_))
    filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually hflat, self_mem_nhdsWithin] with η h2 h3
    exact h2 (by simpa using h3)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (deriv G z).re := by
    have h3 : ContinuousAt (fun z => (deriv G z).re) 0 := Complex.continuous_re.continuousAt.comp hGa.deriv.continuousAt
    refine h3.eventually (lt_mem_nhds ?_)
    have h4 : deriv G 0 = j 0 := hj.hasDerivAt_mul.deriv
    show 0 < (deriv G 0).re
    rw [h4]; exact hj.pos
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (tendsto_ofReal_zero.eventually ((h1.and h2).and hGa.eventually_analyticAt) |>.and hj.real)
  have hreal : ∀ t ∈ Ioo (-r) r, G t = ((G t).re : ℂ) := by
    intro t ht
    have h3 := (hB t (by rw [Real.ball_eq_Ioo]; simpa using ht)).2
    refine Complex.ext (by simp) ?_
    simp only [hG, Complex.im_ofReal_mul, h3, mul_zero, Complex.ofReal_im]
  refine ⟨r, fun t => (G t).re, fun t => (deriv G t).re, hr, by simp [hG], fun t ht => ?_⟩
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hB t (by rw [Real.ball_eq_Ioo]; simpa using ht)
  have h8 : HasDerivAt (fun t : ℝ => G t) (deriv G t) t := h6.differentiableAt.hasDerivAt.comp_ofReal
  have h9 : HasDerivAt (fun t : ℝ => (G t).re) (deriv G t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h8
  have h10 : HasDerivAt (fun t : ℝ => (G t).im) (deriv G t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h8
  have h11 : (deriv G t).im = 0 := by
    refine h10.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hreal s hs, Complex.ofReal_im]
  have h12 : deriv G t = ((deriv G t).re : ℂ) := Complex.ext (by simp) (by simpa using h11)
  refine ⟨h9, h5, hreal t ht, ?_⟩
  have h13 := congrArg norm h4
  rw [norm_mul, norm_pow, norm_one, hreal t ht, h12, Complex.norm_real, Real.norm_of_nonneg h5.le] at h13
  exact h13

/-! ### along a wall the coordinate is the length -/

theorem mul_eq_one_of_six {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 6 * b ^ 6 = 1) : a * b = 1 := by
  rw [← mul_pow] at h
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg ha hb) (by norm_num)).1 h

set_option maxHeartbeats 2000000 in
/-- near a point of a wall, moving by `t` in the chart is moving by `t` on the wall -/
theorem wall_step {p : Par K} (hp : Surface.IsParam p) (c : LocalChart p) {β u : ℂ} (hβ : ‖β‖ < c.rad) (hu : u ^ 6 = 1) {r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ ball (0 : ℂ) r, (β + u * z ∈ c.kind.M ↔ 0 < z.im)) (hnc : ∀ j, c.χ β ≠ cay (p.1 j)) :
    (∃ j < K + 7, ∃ s, OnWall p j (c.χ β) s) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ j s, OnWall p j (c.χ β) s → OnWall p j (c.χ (β + u * t)) (s + t) := by
  obtain ⟨c₀, x₀, j, hc₀, hj, hform, hflat⟩ := wall_local hp c hβ hu hr hM hnc
  have hq : c.χ β = c₀ * cay x₀ := by
    have := hform.self_of_nhds (by simp); simpa using this
  have hformR : ∀ᶠ t : ℝ in 𝓝 0, c.χ (β + u * t) = c₀ * cay (x₀ + t * j t) := by
    filter_upwards [tendsto_ofReal_zero.eventually hform] with t ht using ht (by simp)
  have hpos : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (z * j z).im ∧ DifferentiableAt ℂ (fun z => z * j z) z := by
    filter_upwards [hj.sign, hj.analytic_mul.eventually_analyticAt] with z h1 h2 h3 using ⟨h1.1.1 h3, h2.differentiableAt⟩
  rcases hc₀ with rfl | ⟨rfl, rfl⟩
  · -- the coordinate `ξ`
    simp only [one_mul] at hq hformR hflat
    have hx : ∀ i, x₀ ≠ p.1 i := fun i h => hnc i (by rw [hq, h])
    have hx' : ∀ i ∈ (Finset.univ : Finset (Fin (K + 6 + 1))), (x₀ : ℂ) ≠ p.1 i := fun i _ h => hx i (by exact_mod_cast h)
    obtain ⟨r₁, y, y', hr₁, hy0, hy⟩ := wall_speed hj (H := fun t => sextic p (x₀ + t)) (sexticOn_analytic p hx') (by
      filter_upwards [hflat, hpos] with z h1 h2 h3
      obtain ⟨h4, h5⟩ := h2 h3
      rw [← h1 h3, disk_flat (sextic p) (Ξ := fun z => (x₀ : ℂ) + z * j z) (h5.hasDerivAt.const_add (x₀ : ℂ)) (by simpa using h4)])
    have h0 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁⟩
    -- the walls near `x₀`
    have hside : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (p.1 i < x₀ → p.1 i < x₀ + y t) ∧ (x₀ < p.1 i → x₀ + y t < p.1 i) := by
      have hc : ContinuousAt (fun t => x₀ + y t) 0 := continuousAt_const.add (hy 0 h0).1.continuousAt
      have e0 : x₀ + y 0 = x₀ := by rw [hy0, add_zero]
      refine eventually_all.2 fun i => ?_
      rcases lt_or_gt_of_ne (hx i) with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds (show x₀ + y 0 < p.1 i by rw [e0]; exact h))] with t ht
        exact ⟨fun h' => absurd h' h.le.not_gt, fun _ => ht⟩
      · filter_upwards [hc.eventually (lt_mem_nhds (show p.1 i < x₀ + y 0 by rw [e0]; exact h))] with t ht
        exact ⟨fun _ => ht, fun h' => absurd h' h.le.not_gt⟩
    obtain ⟨r₂, hr₂, hB⟩ := Metric.eventually_nhds_iff_ball.1 hside
    set r₃ := min r₁ r₂ with hr₃
    have hr₃0 : 0 < r₃ := lt_min hr₁ hr₂
    have s1 : ∀ t ∈ Ioo (-r₃) r₃, t ∈ Ioo (-r₁) r₁ := fun t ht =>
      ⟨by linarith [ht.1, min_le_left r₁ r₂], ht.2.trans_le (min_le_left _ _)⟩
    have s2 : ∀ t ∈ Ioo (-r₃) r₃, t ∈ ball (0 : ℝ) r₂ := fun t ht => by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩
    have hne : ∀ t ∈ Ioo (-r₃) r₃, ∀ i, x₀ + y t ≠ p.1 i := by
      intro t ht i h
      have h1 := hB t (s2 t ht) i
      rcases lt_or_gt_of_ne (hx i) with h2 | h2
      · exact (h1.2 h2).ne h
      · exact (h1.1 h2).ne' h
    have hlen : ∀ t ∈ Ioo (-r₃) r₃, lenA p (x₀ + y t) - lenA p x₀ = t := by
      intro t ht
      have h1 := lenA_curve hp (Y := fun t => x₀ + y t) (Y' := y') (a := -r₃) (b := r₃) (fun τ hτ => by
        obtain ⟨g1, g2, -, g4⟩ := hy τ (s1 τ hτ)
        refine ⟨g1.const_add x₀, hne τ hτ, mul_eq_one_of_six g2.le (norm_nonneg _) ?_⟩
        rw [len_six]; push_cast; exact g4) (s := 0) (t := t) ⟨by linarith, hr₃0⟩ ht
      simp only [hy0, add_zero, sub_zero] at h1
      exact h1
    refine ⟨by rw [hq]; exact onWall_exists hp hx, ?_⟩
    filter_upwards [hformR, Ioo_mem_nhds (show -r₃ < 0 by linarith) hr₃0] with t h1 h2 i s hs
    obtain ⟨-, -, g3, -⟩ := hy t (s1 t h2)
    have h3 : c.χ (β + u * t) = cay ((x₀ + y t : ℝ) : ℂ) := by rw [h1, g3]; push_cast; rfl
    have h4 := hB t (s2 t h2)
    have h5 := hlen t h2
    rw [hq, onWall_iff hp] at hs
    rw [h3, onWall_iff hp]
    rcases hs with ⟨hi, x, a1, a2, a3, a4⟩ | ⟨hi, ⟨x, a1, a3, a4⟩ | ⟨a3, a4⟩ | ⟨x, a1, a3, a4⟩⟩
    · have e := cay_real_inj a3; subst e
      exact Or.inl ⟨hi, _, (h4 _).1 a1, (h4 _).2 a2, rfl, by linarith⟩
    · have e := cay_real_inj a3; subst e
      exact Or.inr ⟨hi, Or.inl ⟨_, (h4 _).1 a1, rfl, by linarith⟩⟩
    · exact absurd a3 (cay_ne_one _)
    · have e := cay_real_inj a3; subst e
      exact Or.inr ⟨hi, Or.inr (Or.inr ⟨_, (h4 _).2 a1, rfl, by linarith⟩)⟩
  · -- infinity
    have hq1 : c.χ β = 1 := by rw [hq, Complex.ofReal_zero, cay_zero]; ring
    simp only [neg_one_mul, Complex.ofReal_zero, zero_add] at hformR hflat
    obtain ⟨r₁, y, y', hr₁, hy0, hy⟩ := wall_speed hj (H := sexticInf p) (sexticInf_analytic p) (by
      filter_upwards [hflat, hpos] with z h1 h2 h3
      obtain ⟨h4, h5⟩ := h2 h3
      have hne : z * j z ≠ 0 := by intro h; rw [h] at h4; exact lt_irrefl _ h4
      rw [← h1 h3, disk_flat_inf (sextic p) (U := fun z => z * j z) h5.hasDerivAt h4, sexticInf_eq p hne])
    have h0 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁⟩
    have hyc : Tendsto y (𝓝 0) (𝓝 0) := by have := (hy 0 h0).1.continuousAt.tendsto; rwa [hy0] at this
    -- `y` increases
    have hymono : StrictMonoOn y (Ioo (-r₁) r₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hy t ht).1.continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht
      rw [(hy t ht).1.deriv]; exact (hy t ht).2.1
    have ypos : ∀ t ∈ Ioo (0 : ℝ) r₁, 0 < y t := fun t ht => by
      have := hymono h0 (⟨by linarith [ht.1], ht.2⟩ : t ∈ Ioo (-r₁) r₁) ht.1; rwa [hy0] at this
    have yneg : ∀ t ∈ Ioo (-r₁) (0 : ℝ), y t < 0 := fun t ht => by
      have := hymono (⟨ht.1, by linarith [ht.2]⟩ : t ∈ Ioo (-r₁) r₁) h0 ht.2; rwa [hy0] at this
    set Y : ℝ → ℝ := fun t => -(y t)⁻¹ with hY
    have hYp : Tendsto Y (𝓝[>] 0) atBot := by
      refine tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hyc.mono_left nhdsWithin_le_nhds, ?_⟩))
      filter_upwards [Ioo_mem_nhdsGT hr₁] with t ht using ypos t ht
    have hYn : Tendsto Y (𝓝[<] 0) atTop := by
      refine tendsto_neg_atBot_atTop.comp (tendsto_inv_nhdsLT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hyc.mono_left nhdsWithin_le_nhds, ?_⟩))
      filter_upwards [Ioo_mem_nhdsLT (show -r₁ < 0 by linarith)] with t ht using yneg t ht
    have hside1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y t < p.1 0 := hYp.eventually (eventually_lt_atBot _)
    have hside2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), p.1 (Fin.last (K + 6)) < Y t := hYn.eventually (eventually_gt_atTop _)
    obtain ⟨r₂, hr₂, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 hside1).and (eventually_nhdsWithin_iff.1 hside2))
    set r₃ := min r₁ r₂ with hr₃
    have hr₃0 : 0 < r₃ := lt_min hr₁ hr₂
    have s1 : ∀ t ∈ Ioo (-r₃) r₃, t ∈ Ioo (-r₁) r₁ := fun t ht =>
      ⟨by linarith [ht.1, min_le_left r₁ r₂], ht.2.trans_le (min_le_left _ _)⟩
    have s2 : ∀ t ∈ Ioo (-r₃) r₃, t ∈ ball (0 : ℝ) r₂ := fun t ht => by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩
    have hmono := hp.x.monotone
    have hspeed : ∀ t ∈ Ioo (-r₃) r₃, t ≠ 0 → HasDerivAt Y (y' t / y t ^ 2) t ∧ (∀ i, Y t ≠ p.1 i) ∧ y' t / y t ^ 2 * len p (Y t) = 1 := by
      intro t ht ht0
      obtain ⟨g1, g2, -, g4⟩ := hy t (s1 t ht)
      have hyt : y t ≠ 0 := by
        rcases lt_or_gt_of_ne ht0 with h | h
        · exact (yneg t ⟨(s1 t ht).1, h⟩).ne
        · exact (ypos t ⟨h, (s1 t ht).2⟩).ne'
      refine ⟨?_, fun i h => ?_, ?_⟩
      · refine (g1.inv hyt).neg.congr_deriv ?_
        ring
      · rcases lt_or_gt_of_ne ht0 with h' | h'
        · have h1 := (hB t (s2 t ht)).2 h'
          have h2 : p.1 i ≤ p.1 (Fin.last (K + 6)) := hmono (Fin.le_last _)
          rw [h] at h1; linarith
        · have h1 := (hB t (s2 t ht)).1 h'
          have h2 : p.1 0 ≤ p.1 i := hmono (Fin.zero_le _)
          rw [h] at h1; linarith
      · refine mul_eq_one_of_six (by positivity) (norm_nonneg _) ?_
        have h1 := sexticInf_eq p (u := (y t : ℂ)) (by exact_mod_cast hyt)
        rw [len_six]
        have h2 : ((Y t : ℝ) : ℂ) = -((y t : ℂ))⁻¹ := by simp only [hY]; push_cast; rfl
        rw [h2]
        rw [← h1, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow] at g4
        have h3 : |y t| ^ 12 = y t ^ 12 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [h3] at g4
        rw [← g4]; field_simp
    have hlenp : ∀ t ∈ Ioo (0 : ℝ) r₃, lenA p (Y t) = t := by
      intro t ht
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), lenA p (Y t) - lenA p (Y s) = t - s := by
        filter_upwards [Ioo_mem_nhdsGT hr₃0] with s hs
        exact lenA_curve hp (Y := Y) (Y' := fun t => y' t / y t ^ 2) (fun τ hτ => hspeed τ ⟨by linarith [hτ.1], hτ.2⟩ hτ.1.ne') hs ht
      have h2 : Tendsto (fun s => lenA p (Y t) - lenA p (Y s)) (𝓝[>] 0) (𝓝 (lenA p (Y t) - 0)) := tendsto_const_nhds.sub (lenA_atBot hp hYp)
      have h3 : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 (t - 0)) := (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique (h2.congr' h1) h3
      linarith
    have hlenn : ∀ t ∈ Ioo (-r₃) (0 : ℝ), lenA p (Y t) = lenT p + t := by
      intro t ht
      have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), lenA p (Y t) - lenA p (Y s) = t - s := by
        filter_upwards [Ioo_mem_nhdsLT (show -r₃ < 0 by linarith)] with s hs
        exact lenA_curve hp (Y := Y) (Y' := fun t => y' t / y t ^ 2) (fun τ hτ => hspeed τ ⟨hτ.1, by linarith [hτ.2]⟩ hτ.2.ne) hs ht
      have h2 : Tendsto (fun s => lenA p (Y t) - lenA p (Y s)) (𝓝[<] 0) (𝓝 (lenA p (Y t) - lenT p)) := tendsto_const_nhds.sub (lenA_atTop hp hYn)
      have h3 : Tendsto (fun s : ℝ => t - s) (𝓝[<] 0) (𝓝 (t - 0)) := (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique (h2.congr' h1) h3
      linarith
    refine ⟨by rw [hq1]; exact onWall_one hp, ?_⟩
    filter_upwards [hformR, Ioo_mem_nhds (show -r₃ < 0 by linarith) hr₃0] with t h1 h2 i s hs
    rw [hq1, onWall_iff hp] at hs
    obtain ⟨hi, hs⟩ : i = K + 6 ∧ s = lenT p - lenA p (p.1 (Fin.last (K + 6))) := by
      rcases hs with ⟨hi, x, a1, a2, a3, a4⟩ | ⟨hi, ⟨x, a1, a3, a4⟩ | ⟨a3, a4⟩ | ⟨x, a1, a3, a4⟩⟩
      · exact absurd a3.symm (cay_ne_one _)
      · exact absurd a3.symm (cay_ne_one _)
      · exact ⟨hi, a4⟩
      · exact absurd a3.symm (cay_ne_one _)
    obtain ⟨-, -, g3, -⟩ := hy t (s1 t h2)
    rw [onWall_iff hp]
    refine Or.inr ⟨hi, ?_⟩
    have hcy : y t ≠ 0 → c.χ (β + u * t) = cay ((Y t : ℝ) : ℂ) := by
      intro hyt
      rw [h1, g3, ← cay_neg_inv (by exact_mod_cast hyt)]; simp only [hY]; push_cast; rfl
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h3 := (hB t (s2 t h2)).2 ht
      have h4 := hlenn t ⟨h2.1, ht⟩
      exact Or.inl ⟨Y t, h3, hcy (yneg t ⟨(s1 t h2).1, ht⟩).ne, by rw [hs, h4]; ring⟩
    · subst ht
      refine Or.inr (Or.inl ⟨by simpa using hq1, by rw [hs, add_zero]⟩)
    · have h3 := (hB t (s2 t h2)).1 ht
      have h4 := hlenp t ⟨ht, h2.2⟩
      exact Or.inr (Or.inr ⟨Y t, h3, hcy (ypos t ⟨ht, (s1 t h2).2⟩).ne', by rw [hs, h4]⟩)

/-- along a segment of the wall in a chart, the coordinate is the length on one wall -/
theorem wall_run {p : Par K} (hp : Surface.IsParam p) (c : LocalChart p) {b u : ℂ} (hu : u ^ 6 = 1) {a a' : ℝ} (haa : a < a')
    (hin : ∀ t ∈ Ioo a a', ‖b + u * t‖ < c.rad ∧ (∃ r > 0, ∀ z ∈ ball (0 : ℂ) r, (b + u * t + u * z ∈ c.kind.M ↔ 0 < z.im)) ∧
      ∀ j, c.χ (b + u * t) ≠ cay (p.1 j)) :
    ∃ j < K + 7, ∃ s₀ : ℝ, ∀ t ∈ Ioo a a', OnWall p j (c.χ (b + u * t)) (s₀ + t) := by
  have hstep : ∀ t ∈ Ioo a a', (∃ j < K + 7, ∃ s, OnWall p j (c.χ (b + u * t)) s) ∧
      ∀ᶠ t' : ℝ in 𝓝 t, ∀ j s, OnWall p j (c.χ (b + u * t)) s → OnWall p j (c.χ (b + u * t')) (s + (t' - t)) := by
    intro t ht
    obtain ⟨h1, ⟨r, hr, h2⟩, h3⟩ := hin t ht
    obtain ⟨h4, h5⟩ := wall_step hp c h1 hu hr h2 h3
    refine ⟨h4, ?_⟩
    have h6 : Tendsto (fun t' : ℝ => t' - t) (𝓝 t) (𝓝 0) := by
      have := (continuous_sub_right t).tendsto t; rwa [sub_self] at this
    filter_upwards [h6.eventually h5] with t' h7 j s hs
    have h8 := h7 j s hs
    have e : b + u * t + u * ((t' - t : ℝ) : ℂ) = b + u * t' := by push_cast; ring
    rwa [e] at h8
  let P : ℝ → ℝ → Prop := fun t t' => ∀ j s, OnWall p j (c.χ (b + u * t)) s → OnWall p j (c.χ (b + u * t')) (s + (t' - t))
  have hP : ∀ t ∈ Ioo a a', ∀ t' ∈ Ioo a a', P t t' := by
    intro t ht t' ht'
    refine isPreconnected_Ioo.induction₂ P ?_ ?_ ?_ ht ht'
    · intro x hx; exact (hstep x hx).2.filter_mono nhdsWithin_le_nhds
    · intro x y w _ _ _ h1 h2 j s hs
      have := h2 j _ (h1 j s hs)
      have e : s + (y - x) + (w - y) = s + (w - x) := by ring
      rwa [e] at this
    · intro x y hx _ h1 j s hs
      obtain ⟨j', -, s', hs'⟩ := (hstep x hx).1
      obtain ⟨e1, e2⟩ := onWall_unique hp hs (h1 j' s' hs')
      have e3 : s + (x - y) = s' := by rw [e2]; ring
      rw [e1, e3]; exact hs'
  have hmid : (a + a') / 2 ∈ Ioo a a' := ⟨by linarith, by linarith⟩
  obtain ⟨j, hj, s, hs⟩ := (hstep _ hmid).1
  refine ⟨j, hj, s - (a + a') / 2, fun t ht => ?_⟩
  have := hP _ hmid t ht j s hs
  have e : s + (t - (a + a') / 2) = s - (a + a') / 2 + t := by ring
  rwa [e] at this

/-! ### the corner -/

theorem omega_ne : omega ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_omega]; exact one_ne_zero)

theorem p32_real {x : ℝ} (hx : 0 < x) : p32 x = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by rw [p32, Complex.ofReal_cpow hx.le]

theorem p32_omega {x : ℝ} (hx : 0 < x) : p32 (omega * x) = ((-(x ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have h1 : omega.arg = 2 * Real.pi / 3 := by
    rw [← Complex.log_im, omega_exp, Complex.log_exp (by simp; linarith) (by simp; linarith)]; simp
  have h2 : (omega * x).arg = 2 * Real.pi / 3 := by rw [mul_comm, Complex.arg_ofReal_mul hx, h1]
  have h3 : ‖omega * x‖ = x := by rw [norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  rw [p32, Complex.cpow_ofReal, h2, h3, show 2 * Real.pi / 3 * (3 / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
  push_cast; ring

theorem ofReal_mem_wedgeC {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∈ wedgeC :=
  ⟨by simp, by rw [mir120_im]; simp; positivity⟩

theorem omega_mem_wedgeC {x : ℝ} (hx : 0 ≤ x) : omega * x ∈ wedgeC := by
  refine ⟨?_, ?_⟩
  · rw [Complex.im_mul_ofReal]; simp only [omega]; positivity
  · rw [mir120_im, Complex.im_mul_ofReal, Complex.re_mul_ofReal]; simp only [omega]; ring_nf; rfl

set_option maxHeartbeats 2000000 in
/-- the real axis of a chart is the wall, with its length -/
theorem wallCoordStmt : WallCoordStmt := by
  intro K p hp c
  have hs3 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hrad := c.rad_pos
  refine ⟨fun i hi => ?_, fun hk => ?_⟩
  · have hS := c.spec
    rw [hi] at hS
    obtain ⟨-, j, hj, hform⟩ := hS
    have hform : ∀ᶠ z in 𝓝[wedgeC] (0 : ℂ), c.χ z = cay (p.1 i + p32 z * j (p32 z)) := by
      have h1 : closure wedgeM = wedgeC := closure_wedgeO
      rw [h1] at hform; exact hform
    have hMi : c.kind.M = wedgeO := by rw [hi]; rfl
    have hcl : ∀ z ∈ wedgeC, z ∈ closure c.kind.M := fun z hz => by rw [hMi, closure_wedgeO]; exact hz
    have hnc : ∀ z ∈ wedgeC, z ≠ 0 → ‖z‖ < c.rad → ∀ j, c.χ z ≠ cay (p.1 j) := fun z hz h0 hr j h =>
      h0 (c.corner z ⟨hcl z hz, mem_ball_zero_iff.2 hr⟩ j h).1
    -- the coordinate on the axis near the corner
    obtain ⟨j₁, hj₁⟩ : ∃ y : ℝ → ℝ, ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) * j t = ((t * y t : ℝ) : ℂ) ∧ 0 < y t := by
      refine ⟨fun t => (j t).re, ?_⟩
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < (j t).re :=
        ((Complex.continuous_re.tendsto _).comp (hj.analytic.continuousAt.tendsto.comp tendsto_ofReal_zero)).eventually (lt_mem_nhds hj.pos)
      filter_upwards [hj.real, h1] with t h2 h3
      refine ⟨?_, h3⟩
      have h4 : j t = ((j t).re : ℂ) := Complex.ext (by simp) (by simpa using h2)
      conv_lhs => rw [h4]
      push_cast; rfl
    have hYc : Tendsto (fun t : ℝ => p.1 i + t * j₁ t) (𝓝 0) (𝓝 (p.1 i)) := by
      have h1 : Tendsto (fun t : ℝ => ((t : ℂ) * j t).re) (𝓝 0) (𝓝 0) := by
        have h0 := Complex.continuous_re.tendsto 0
        rw [Complex.zero_re] at h0
        exact h0.comp (hj.tendsto_mul.comp tendsto_ofReal_zero)
      have h2 : Tendsto (fun t : ℝ => t * j₁ t) (𝓝 0) (𝓝 0) := by
        refine h1.congr' ?_
        filter_upwards [hj₁] with t ht
        rw [ht.1, Complex.ofReal_re]
      simpa using h2.const_add (p.1 i)
    have hpw : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Real.continuous_rpow_const (q := (3 / 2 : ℝ)) (by norm_num)).tendsto 0
        rw [Real.zero_rpow (by norm_num)] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using Real.rpow_pos_of_pos hx _
    have hpw0 := hpw.mono_right nhdsWithin_le_nhds
    have hpwn : Tendsto (fun x : ℝ => -x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by have := hpw0.neg; rwa [neg_zero] at this
    -- first side
    obtain ⟨jj, hjj, s₀, hrun⟩ := wall_run hp c (b := 0) (u := 1) (by norm_num) hrad (fun t ht => by
      have e : (0 : ℂ) + 1 * (t : ℂ) = t := by ring
      have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      rw [e]
      refine ⟨by rw [hn]; exact ht.2, ⟨t / 2, half_pos ht.1, fun z hz => ?_⟩, hnc _ (ofReal_mem_wedgeC ht.1.le) (by exact_mod_cast ht.1.ne') (by rw [hn]; exact ht.2)⟩
      rw [mem_ball_zero_iff] at hz
      have h1 := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).1
      have h2 := (abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)).1
      rw [hMi, one_mul]
      refine ⟨fun h => by simpa using h.1, fun h => ⟨by simpa using h, ?_⟩⟩
      rw [mir120_im]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      have := ht.1
      nlinarith)
    have hrun : ∀ x : ℝ, 0 < x → x < c.rad → OnWall p jj (c.χ x) (s₀ + x) := fun x h1 h2 => by
      have := hrun x ⟨h1, h2⟩; simpa using this
    have hfirst : ∀ᶠ x in 𝓝[>] (0 : ℝ), jj = i ∧ s₀ + x = lenA p (p.1 i + x ^ (3 / 2 : ℝ) * j₁ (x ^ (3 / 2 : ℝ))) - lenA p (p.1 i) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[wedgeC] 0) := tendsto_nhdsWithin_iff.2
        ⟨tendsto_ofReal_zero.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_mem_wedgeC (le_of_lt hx)⟩
      have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ h : (i : ℕ) < K + 6, p.1 i + x ^ (3 / 2 : ℝ) * j₁ (x ^ (3 / 2 : ℝ)) < p.1 (Fin.succ ⟨i, h⟩) := by
        by_cases h : (i : ℕ) < K + 6
        · have h3 : p.1 i < p.1 (Fin.succ ⟨i, h⟩) := hp.x (by rw [Fin.lt_def]; simp)
          filter_upwards [(hYc.comp hpw0).eventually (gt_mem_nhds h3)] with x hx _ using hx
        · exact Eventually.of_forall fun x h' => absurd h' h
      filter_upwards [h1.eventually hform, hpw0.eventually hj₁, h2, Ioo_mem_nhdsGT hrad] with x a1 a2 a3 a4
      have hx := a4.1
      rw [p32_real hx, a2.1, ← Complex.ofReal_add] at a1
      have hw : 0 < x ^ (3 / 2 : ℝ) * j₁ (x ^ (3 / 2 : ℝ)) := mul_pos (Real.rpow_pos_of_pos hx _) a2.2
      refine onWall_unique hp (hrun x hx a4.2) ?_
      rw [a1, onWall_iff hp]
      by_cases h : (i : ℕ) < K + 6
      · exact Or.inl ⟨h, _, lt_add_of_pos_right _ hw, a3 h, rfl, rfl⟩
      · have h5 : i = Fin.last (K + 6) := Fin.ext (by simp; omega)
        have h6 : (i : ℕ) = K + 6 := by omega
        refine Or.inr ⟨h6, Or.inl ⟨_, ?_, rfl, ?_⟩⟩
        · rw [← h5]; exact lt_add_of_pos_right _ hw
        · rw [← h5]
    have hjj' : jj = i := hfirst.exists.choose_spec.1
    have hs₀ : s₀ = 0 := by
      have h1 : Tendsto (fun x : ℝ => s₀ + x) (𝓝[>] 0) (𝓝 (s₀ + 0)) := (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun x : ℝ => lenA p (p.1 i + x ^ (3 / 2 : ℝ) * j₁ (x ^ (3 / 2 : ℝ))) - lenA p (p.1 i)) (𝓝[>] 0)
          (𝓝 (lenA p (p.1 i) - lenA p (p.1 i))) :=
        (((lenA_continuous hp).tendsto _).comp (hYc.comp hpw0)).sub_const _
      have := tendsto_nhds_unique (h1.congr' (hfirst.mono fun x hx => hx.2)) h2
      linarith
    -- second side
    obtain ⟨jk, hjk, s₁, hrun2⟩ := wall_run hp c (b := 0) (u := -omega) (a := -c.rad) (a' := 0)
      (by have h1 : omega = zeta ^ 2 := by rw [pow_two, zeta_sq, omega_eq]
          have h2 := zeta_primitive.pow_eq_one
          rw [h1]; linear_combination (zeta ^ 6 + 1) * h2) (by linarith) (fun t ht => by
      set x := -t with hx
      have hx0 : 0 < x := by rw [hx]; linarith [ht.2]
      have hxr : x < c.rad := by rw [hx]; linarith [ht.1]
      have e : (0 : ℂ) + -omega * (t : ℂ) = omega * x := by rw [hx]; push_cast; ring
      have hn : ‖omega * x‖ = x := by rw [norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      rw [e]
      refine ⟨by rw [hn]; exact hxr, ⟨x / 2, half_pos hx0, fun z hz => ?_⟩, hnc _ (omega_mem_wedgeC hx0.le)
        (mul_ne_zero omega_ne (by exact_mod_cast hx0.ne')) (by rw [hn]; exact hxr)⟩
      rw [mem_ball_zero_iff] at hz
      have h1 := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).2
      have h2 := (abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)).1
      have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      have e1 : (omega * x + -omega * z).im = √3 / 2 * (x - z.re) + 1 / 2 * z.im := by simp [omega]; ring
      have e2 : (mir120 (omega * x + -omega * z)).im = z.im := by
        rw [mir120_im, e1]
        have : (omega * x + -omega * z).re = -(1 / 2) * (x - z.re) + √3 / 2 * z.im := by simp [omega]; ring
        rw [this]; linear_combination (z.im / 4) * h3
      rw [hMi]
      refine ⟨fun h => by rw [← e2]; exact h.2, fun h => ⟨?_, by rw [e2]; exact h⟩⟩
      rw [e1]; nlinarith)
    have hrun2 : ∀ x : ℝ, 0 < x → x < c.rad → OnWall p jk (c.χ (omega * x)) (s₁ - x) := fun x h1 h2 => by
      have := hrun2 (-x) ⟨by linarith, by linarith⟩
      have e : (0 : ℂ) + -omega * ((-x : ℝ) : ℂ) = omega * x := by push_cast; ring
      rwa [e, ← sub_eq_add_neg] at this
    -- the number and the length of the other wall
    obtain ⟨j', hj', hj'i, hj's⟩ : ∃ j' < K + 7, (j' + 1) % (K + 7) = i ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ),
        OnWall p j' (cay ((p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ)) : ℝ) : ℂ)) ((if h : j' < K + 6 then Surface.wallLen ⟨j', h⟩ p else wallInf p) -
          (lenA p (p.1 i) - lenA p (p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ))))) := by
      have hneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ)) < p.1 i := by
        filter_upwards [hpwn.eventually hj₁, self_mem_nhdsWithin] with x h1 h2
        have h3 := mul_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < x from h2) (3 / 2)) h1.2
        linarith
      by_cases h0 : (i : ℕ) = 0
      · have hi0 : i = 0 := Fin.ext h0
        refine ⟨K + 6, by omega, by rw [h0, Nat.mod_self], ?_⟩
        filter_upwards [hneg] with x hx
        rw [onWall_iff hp, dite_eq_right (lt_irrefl _), lenA_wallInf hp]
        refine Or.inr ⟨rfl, Or.inr (Or.inr ⟨_, by rw [hi0] at hx ⊢; exact hx, rfl, by rw [hi0]; ring⟩)⟩
      · have hi' := i.2
        have hlt : (i : ℕ) - 1 < K + 6 := by omega
        have hsucc : Fin.succ ⟨(i : ℕ) - 1, hlt⟩ = i := Fin.ext (by simp; omega)
        have h3 : p.1 (Fin.castSucc ⟨(i : ℕ) - 1, hlt⟩) < p.1 i :=
          hp.x (Fin.lt_def.2 (show (i : ℕ) - 1 < (i : ℕ) by omega))
        refine ⟨(i : ℕ) - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt hi', ?_⟩
        filter_upwards [hneg, (hYc.comp hpwn).eventually (lt_mem_nhds h3)] with x hx hx'
        have hx' : p.1 (Fin.castSucc ⟨(i : ℕ) - 1, hlt⟩) < p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ)) := hx'
        rw [onWall_iff hp, dite_eq_left hlt]
        refine Or.inl ⟨hlt, _, hx', by rw [hsucc]; exact hx, rfl, ?_⟩
        have h4 : Surface.wallLen ⟨(i : ℕ) - 1, hlt⟩ p = lenA p (p.1 i) - lenA p (p.1 (Fin.castSucc ⟨(i : ℕ) - 1, hlt⟩)) := by
          have := lenA_sub hp (p.1 (Fin.castSucc ⟨(i : ℕ) - 1, hlt⟩)) (p.1 (Fin.succ ⟨(i : ℕ) - 1, hlt⟩))
          rw [hsucc] at this
          rw [← this]; unfold Surface.wallLen; rw [hsucc]; rfl
        rw [h4]; ring
    set L : ℝ := (if h : j' < K + 6 then Surface.wallLen ⟨j', h⟩ p else wallInf p) with hL
    have hsecond : ∀ᶠ x in 𝓝[>] (0 : ℝ), jk = j' ∧ s₁ - x = L - (lenA p (p.1 i) - lenA p (p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ)))) := by
      have h1 : Tendsto (fun x : ℝ => omega * (x : ℂ)) (𝓝[>] 0) (𝓝[wedgeC] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with x hx using omega_mem_wedgeC (le_of_lt hx)⟩
        have := (tendsto_ofReal_zero.const_mul omega).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [mul_zero] at this
      filter_upwards [h1.eventually hform, hpwn.eventually hj₁, hj's, Ioo_mem_nhdsGT hrad] with x a1 a2 a3 a4
      rw [p32_omega a4.1, a2.1, ← Complex.ofReal_add] at a1
      refine onWall_unique hp (hrun2 x a4.1 a4.2) ?_
      rw [a1]; exact a3
    have hjk' : jk = j' := hsecond.exists.choose_spec.1
    have hs₁ : s₁ = L := by
      have h1 : Tendsto (fun x : ℝ => s₁ - x) (𝓝[>] 0) (𝓝 (s₁ - 0)) := (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun x : ℝ => L - (lenA p (p.1 i) - lenA p (p.1 i + -x ^ (3 / 2 : ℝ) * j₁ (-x ^ (3 / 2 : ℝ))))) (𝓝[>] 0)
          (𝓝 (L - (lenA p (p.1 i) - lenA p (p.1 i)))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.sub (((lenA_continuous hp).tendsto _).comp (hYc.comp hpwn)))
      have := tendsto_nhds_unique (h1.congr' (hsecond.mono fun x hx => hx.2)) h2
      linarith
    intro x hx hx'
    refine ⟨?_, j', hj', hj'i, ?_⟩
    · have := hrun x hx hx'
      rwa [hjj', hs₀, zero_add] at this
    · have := hrun2 x hx hx'
      rwa [hjk', hs₁] at this
  · have hM : c.kind.M = {z : ℂ | 0 < z.im} := by rw [hk]; rfl
    obtain ⟨j, hj, s₀, h⟩ := wall_run hp c (b := 0) (u := 1) (a := -c.rad) (a' := c.rad) (by norm_num) (by linarith) (fun t ht => by
      have e : (0 : ℂ) + 1 * (t : ℂ) = t := by ring
      have hn : ‖(t : ℂ)‖ < c.rad := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht
      rw [e]
      refine ⟨hn, ⟨1, one_pos, fun z _ => ?_⟩, fun i h => ?_⟩
      · rw [hM]; simp
      · have h1 := (c.corner t ⟨by rw [hM, closure_upper]; simp, mem_ball_zero_iff.2 hn⟩ i h).2
        rw [hk] at h1; exact absurd h1 (by simp))
    refine ⟨j, hj, s₀, fun x hx => ?_⟩
    have := h x (abs_lt.1 hx)
    simpa using this

end RoundLean.Assembly
