/-
A flat coordinate at a point where the sextic differential is `t^(N-6) H(t) dt^6`, `H` holomorphic, `H 0 ≠ 0` (`N = 6`: a regular point,
`N = 4`: a corner, `N = 7`: a cone point).  No branches and no singular integrals: the flat coordinate `z` is written `z = w^(N/6)`, and
`t = w j(w)` with `j` holomorphic; if `H` is real and positive on the axis, `j` is an `AxisCoord`.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import RoundLean.FlatSurface.FlatCharts
import RoundLean.ConformalMap.BoundaryCoordinate

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

theorem tendsto_ofReal_ne : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_ofReal_zero.mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx⟩

/-- an `N`-th root of a holomorphic function near a point where it is not zero -/
theorem root_exists {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (h0 : A 0 ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e 0 ∧ e 0 ≠ 0 ∧ (∀ z, e z ^ N = A z) ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (A x).im = 0) → 0 < (A 0).re → AxisCoord e) := by
  set e : ℂ → ℂ := fun z => A 0 ^ ((N : ℂ)⁻¹) * (A z / A 0) ^ ((N : ℂ)⁻¹) with he
  have hea : AnalyticAt ℂ e 0 := by
    refine analyticAt_const.mul ((hA.div_const).cpow analyticAt_const ?_)
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  have hpow : ∀ z, e z ^ N = A z := by
    intro z
    simp only [he]
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hN, Complex.cpow_nat_inv_pow _ hN]
    field_simp
  refine ⟨e, hea, fun h => h0 (by rw [← hpow 0, h, zero_pow hN]), hpow, fun hr hp => ?_⟩
  have h1 : (A 0).im = 0 := by simpa using hr.self_of_nhds
  have e0 : A 0 = ((A 0).re : ℂ) := Complex.ext (by simp) (by simpa using h1)
  have key : ∀ z, (A z).im = 0 → 0 < (A z).re → ∃ y : ℝ, 0 < y ∧ e z = y := by
    intro z h2 h3
    have e1 : A z = ((A z).re : ℂ) := Complex.ext (by simp) (by simpa using h2)
    refine ⟨(A 0).re ^ ((N : ℝ)⁻¹) * ((A z).re / (A 0).re) ^ ((N : ℝ)⁻¹), by positivity, ?_⟩
    simp only [he]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hp.le, Complex.ofReal_cpow (by positivity), Complex.ofReal_div, ← e0, ← e1]
    push_cast; rfl
  have hre : ∀ᶠ x : ℝ in 𝓝 0, 0 < (A x).re :=
    ((Complex.continuous_re.tendsto _).comp (hA.continuousAt.tendsto.comp tendsto_ofReal_zero)).eventually (lt_mem_nhds hp)
  refine ⟨hea, ?_, ?_⟩
  · filter_upwards [hr, hre] with x h2 h3
    obtain ⟨y, -, hy⟩ := key x h2 h3
    rw [hy, Complex.ofReal_im]
  · obtain ⟨y, hy0, hy⟩ := key 0 h1 hp
    rw [hy, Complex.ofReal_re]; exact hy0

/-- the equation `N F + 6 t F' = 6 h` has a holomorphic solution, `F t = ∫₀¹ 6 ρ^(N-1) h(ρ⁶ t) dρ` -/
theorem euler_solve {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) {N : ℕ} (hN : 0 < N) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ (∀ᶠ t in 𝓝 (0 : ℂ), N * F t + 6 * t * deriv F t = 6 * h t) ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0) → ∀ᶠ x : ℝ in 𝓝 0, (F x).im = 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually_analyticAt
  have hr2 : 0 < r / 2 := by positivity
  have hd : DifferentiableOn ℂ h (ball 0 r) := fun z hz => (hB z hz).differentiableAt.differentiableWithinAt
  have hd' : ContinuousOn (deriv h) (ball 0 r) := (hd.deriv isOpen_ball).continuousOn
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn (hd'.mono hsub)
  have hin : ∀ t ∈ ball (0 : ℂ) (r / 2), ∀ ρ ∈ Icc (0 : ℝ) 1, ((ρ : ℂ) ^ 6 * t) ∈ closedBall (0 : ℂ) (r / 2) := by
    intro t ht ρ hρ
    rw [mem_ball_zero_iff] at ht
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.1]
    have h1 : ρ ^ 6 ≤ 1 := pow_le_one₀ hρ.1 hρ.2
    nlinarith [norm_nonneg t, pow_nonneg hρ.1 6]
  have a1 : ContinuousOn (fun ρ : ℝ => 6 * (ρ : ℂ) ^ n) (Icc 0 1) :=
    (continuous_const.mul (Complex.continuous_ofReal.pow n)).continuousOn
  have a2 : Continuous fun ρ : ℝ => (ρ : ℂ) ^ 6 := Complex.continuous_ofReal.pow 6
  have a3 : ∀ t : ℂ, ContinuousOn (fun ρ : ℝ => (ρ : ℂ) ^ 6 * t) (Icc 0 1) := fun t => (a2.mul continuous_const).continuousOn
  have c1 : ∀ t ∈ ball (0 : ℂ) (r / 2), ContinuousOn (fun ρ : ℝ => 6 * (ρ : ℂ) ^ n * h ((ρ : ℂ) ^ 6 * t)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one]
    have b1 : ContinuousOn (fun ρ : ℝ => h ((ρ : ℂ) ^ 6 * t)) (Icc 0 1) :=
      ContinuousOn.comp (g := h) (t := ball 0 r) hd.continuousOn (a3 t) fun ρ hρ => hsub (hin t ht ρ hρ)
    exact a1.mul b1
  have c2 : ∀ t ∈ ball (0 : ℂ) (r / 2),
      ContinuousOn (fun ρ : ℝ => 6 * (ρ : ℂ) ^ n * ((ρ : ℂ) ^ 6 * deriv h ((ρ : ℂ) ^ 6 * t))) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one]
    have b1 : ContinuousOn (fun ρ : ℝ => deriv h ((ρ : ℂ) ^ 6 * t)) (Icc 0 1) :=
      ContinuousOn.comp (g := deriv h) (t := ball 0 r) hd' (a3 t) fun ρ hρ => hsub (hin t ht ρ hρ)
    exact a1.mul (a2.continuousOn.mul b1)
  set F : ℂ → ℂ := fun t => ∫ ρ in (0 : ℝ)..1, 6 * (ρ : ℂ) ^ n * h ((ρ : ℂ) ^ 6 * t) with hF
  have hFd : ∀ t ∈ ball (0 : ℂ) (r / 2),
      HasDerivAt F (∫ ρ in (0 : ℝ)..1, 6 * (ρ : ℂ) ^ n * ((ρ : ℂ) ^ 6 * deriv h ((ρ : ℂ) ^ 6 * t))) t := by
    intro t ht
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 6 * C)
      (F := fun t ρ => 6 * (ρ : ℂ) ^ n * h ((ρ : ℂ) ^ 6 * t))
      (F' := fun t ρ => 6 * (ρ : ℂ) ^ n * ((ρ : ℂ) ^ 6 * deriv h ((ρ : ℂ) ^ 6 * t))) (s := ball 0 (r / 2))
      (isOpen_ball.mem_nhds ht) ?_ (c1 t ht).intervalIntegrable (c2 t ht).intervalIntegrable.def'.aestronglyMeasurable
      ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      exact (c1 s hs).intervalIntegrable.def'.aestronglyMeasurable
    · refine Eventually.of_forall fun ρ hρ s hs => ?_
      rw [uIoc_of_le zero_le_one] at hρ
      have hρ' : ρ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hρ
      have h1 := hC _ (hin s hs ρ hρ')
      have h0 : 0 ≤ C := (norm_nonneg _).trans h1
      have h2 : ρ ^ n ≤ 1 := pow_le_one₀ hρ'.1 hρ'.2
      have h3 : ρ ^ 6 ≤ 1 := pow_le_one₀ hρ'.1 hρ'.2
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ'.1]
      have h4 : ‖(6 : ℂ)‖ = 6 := by norm_num
      rw [h4]
      have h5 : ρ ^ 6 * ‖deriv h ((ρ : ℂ) ^ 6 * s)‖ ≤ 1 * C := mul_le_mul h3 h1 (norm_nonneg _) zero_le_one
      have h6 : ρ ^ n * (ρ ^ 6 * ‖deriv h ((ρ : ℂ) ^ 6 * s)‖) ≤ 1 * (1 * C) :=
        mul_le_mul h2 h5 (mul_nonneg (pow_nonneg hρ'.1 _) (norm_nonneg _)) zero_le_one
      nlinarith
    · refine Eventually.of_forall fun ρ hρ s hs => ?_
      rw [uIoc_of_le zero_le_one] at hρ
      have h1 : HasDerivAt h (deriv h ((ρ : ℂ) ^ 6 * s)) ((ρ : ℂ) ^ 6 * s) :=
        (hB _ (hsub (hin s hs ρ (Ioc_subset_Icc_self hρ)))).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s : ℂ => (ρ : ℂ) ^ 6 * s) ((ρ : ℂ) ^ 6) s := by
        simpa using (hasDerivAt_id s).const_mul ((ρ : ℂ) ^ 6)
      have h3 := (h1.comp s h2).const_mul (6 * (ρ : ℂ) ^ n)
      refine h3.congr_deriv ?_
      ring
  refine ⟨F, ?_, ?_, fun hreal => ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ball_mem_nhds (0 : ℂ) hr2] with t ht using (hFd t ht).differentiableAt
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr2] with t ht
    rw [(hFd t ht).deriv, hF]
    simp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((c1 t ht).intervalIntegrable.const_mul _) ((c2 t ht).intervalIntegrable.const_mul _)]
    have hφ : ∀ ρ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => 6 * ((ρ : ℂ) ^ (n + 1) * h ((ρ : ℂ) ^ 6 * t)))
        (((n + 1 : ℕ) : ℂ) * (6 * (ρ : ℂ) ^ n * h ((ρ : ℂ) ^ 6 * t)) +
          6 * t * (6 * (ρ : ℂ) ^ n * ((ρ : ℂ) ^ 6 * deriv h ((ρ : ℂ) ^ 6 * t)))) ρ := by
      intro ρ hρ
      rw [uIcc_of_le zero_le_one] at hρ
      have h1 : HasDerivAt h (deriv h ((ρ : ℂ) ^ 6 * t)) ((ρ : ℂ) ^ 6 * t) :=
        (hB _ (hsub (hin t ht ρ hρ))).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s : ℂ => s ^ 6 * t) (((6 : ℕ) : ℂ) * (ρ : ℂ) ^ (6 - 1) * t) (ρ : ℂ) :=
        (hasDerivAt_pow 6 (ρ : ℂ)).mul_const t
      have h3 := (((hasDerivAt_pow (n + 1) (ρ : ℂ)).mul (h1.comp (ρ : ℂ) h2)).const_mul 6).comp_ofReal
      refine h3.congr_deriv ?_
      simp only [Function.comp, Nat.add_sub_cancel]
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφ]
    · simp
    · exact ((c1 t ht).intervalIntegrable.const_mul _).add ((c2 t ht).intervalIntegrable.const_mul _)
  · obtain ⟨r', hr', hB'⟩ := Metric.eventually_nhds_iff_ball.1 hreal
    filter_upwards [ball_mem_nhds (0 : ℝ) hr'] with x hx
    have e : F x = ∫ ρ in (0 : ℝ)..1, ((6 * ρ ^ n * (h ((ρ : ℂ) ^ 6 * x)).re : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun ρ hρ => ?_
      rw [uIcc_of_le zero_le_one] at hρ
      have h1 : (h ((ρ : ℂ) ^ 6 * x)).im = 0 := by
        have h2 := hB' (ρ ^ 6 * x) (by
          rw [mem_ball_zero_iff] at hx ⊢
          rw [norm_mul, norm_pow, Real.norm_of_nonneg hρ.1]
          have h1 : ρ ^ 6 ≤ 1 := pow_le_one₀ hρ.1 hρ.2
          nlinarith [norm_nonneg x, pow_nonneg hρ.1 6])
        push_cast at h2; exact h2
      have h3 : h ((ρ : ℂ) ^ 6 * x) = ((h ((ρ : ℂ) ^ 6 * x)).re : ℂ) := Complex.ext (by simp) (by simpa using h1)
      conv_lhs => rw [h3]
      push_cast; ring
    rw [e, intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- the flat coordinate as a function of `t`: `w = t e(t)` -/
theorem flat_series {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e 0 ∧ e 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), (N : ℂ) ^ 6 * e t ^ N * deriv (fun t => t * e t) t ^ 6 = 6 ^ 6 * e t ^ 6 * H t) ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (H x).im = 0) → 0 < (H 0).re → AxisCoord e) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨h, hha, hh0, hh, hhr⟩ := root_exists hH h0 (N := 6) (by norm_num)
  obtain ⟨F, hFa, hF, hFr⟩ := euler_solve hha hN
  have hF0 : F 0 = 6 * h 0 / N := by
    have := hF.self_of_nhds
    rw [eq_div_iff hN0]; linear_combination this
  have hF0' : F 0 ≠ 0 := by rw [hF0]; exact div_ne_zero (mul_ne_zero (by norm_num) hh0) hN0
  obtain ⟨e, hea, he0, he, her⟩ := root_exists (A := fun t => F t ^ 6) (hFa.pow 6) (pow_ne_zero 6 hF0') hN.ne'
  refine ⟨e, hea, he0, ?_, fun hr hp => ?_⟩
  · filter_upwards [hF, hFa.eventually_analyticAt, hea.eventually_analyticAt, hFa.continuousAt.eventually_ne hF0',
      hea.continuousAt.eventually_ne he0] with t h1 h2 h3 h4 h5
    have d1 := h2.differentiableAt.hasDerivAt
    have d2 := h3.differentiableAt.hasDerivAt
    have d3 : HasDerivAt (fun t => t * e t) (1 * e t + t * deriv e t) t := (hasDerivAt_id' t).mul d2
    have d4 : (N : ℂ) * e t ^ (N - 1) * deriv e t = ((6 : ℕ) : ℂ) * F t ^ (6 - 1) * deriv F t := by
      refine (d2.pow N).unique ((d1.pow 6).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      exact he s
    have d5 : (N : ℂ) * F t * deriv e t = 6 * deriv F t * e t := by
      have h6 : e t ^ (N - 1) * e t = F t ^ 6 := by rw [← pow_succ, Nat.sub_add_cancel hN, he]
      refine mul_left_cancel₀ (pow_ne_zero 5 h4) ?_
      push_cast at d4
      linear_combination (-(N : ℂ) * deriv e t) * h6 + e t * d4
    have d6 : (N : ℂ) * F t * (1 * e t + t * deriv e t) = 6 * e t * h t := by
      linear_combination t * d5 + e t * h1
    rw [d3.deriv, he t, ← hh t]
    have := congrArg (· ^ 6) d6
    linear_combination this
  · have hhr' := hhr hr hp
    have hFr' := hFr hhr'.real
    have h1 : 0 < (F 0).re := by
      have e1 : h 0 = ((h 0).re : ℂ) := Complex.ext (by simp) (by simpa using hhr'.im_zero)
      have e2 : F 0 = ((6 * (h 0).re / N : ℝ) : ℂ) := by rw [hF0]; conv_lhs => rw [e1]
                                                         push_cast; rfl
      rw [e2, Complex.ofReal_re]
      have := hhr'.pos
      have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    have key : ∀ x : ℂ, (F x).im = 0 → F x ^ 6 = (((F x).re ^ 6 : ℝ) : ℂ) := by
      intro x hx
      have e1 : F x = ((F x).re : ℂ) := Complex.ext (by simp) (by simpa using hx)
      conv_lhs => rw [e1]
      push_cast; rfl
    refine her ?_ ?_
    · filter_upwards [hFr'] with x hx
      rw [key x hx, Complex.ofReal_im]
    · have h2 : (F 0).im = 0 := by simpa using hFr'.self_of_nhds
      rw [key 0 h2, Complex.ofReal_re]; positivity

/-! ### functions that are real on the axis -/

/-- a holomorphic function that is real on the axis commutes with the conjugation -/
theorem conj_symm {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hr : ∀ᶠ x : ℝ in 𝓝 0, (g x).im = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), g (conj z) = conj (g z) := by
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    have := Complex.continuous_conj.tendsto 0
    rwa [map_zero] at this
  have hk : AnalyticAt ℂ (conj ∘ g ∘ conj) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc.eventually hg.eventually_analyticAt] with z hz
    exact differentiableAt_conj_conj_iff.2 hz.differentiableAt
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, (conj ∘ g ∘ conj) (x : ℂ) = g x := by
    filter_upwards [nhdsWithin_le_nhds hr] with x hx
    simp only [Function.comp, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 hx
  have h2 := (hk.frequently_eq_iff_eventually_eq hg).1 (tendsto_ofReal_ne.frequently h1.frequently)
  filter_upwards [h2] with z hz
  have h3 := congrArg conj hz
  simp only [Function.comp, Complex.conj_conj] at h3
  exact h3

/-- a map with non-zero derivative is injective near the point -/
theorem inj_near {χ : ℂ → ℂ} {t : ℂ} (hχ : AnalyticAt ℂ χ t) (hd : deriv χ t ≠ 0) : ∃ r > 0, InjOn χ (ball t r) := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hχ.eventually_analyticAt
  obtain ⟨W, -, -, hW⟩ := exists_local_inverse isOpen_ball
    (fun z hz => (hB z hz).differentiableAt.differentiableWithinAt) (mem_ball_self hr) hd
  obtain ⟨r', hr', hB'⟩ := Metric.eventually_nhds_iff_ball.1 hW
  exact ⟨r', hr', fun x hx y hy e => by rw [← hB' x hx, e, hB' y hy]⟩

theorem map_nhds_near {χ : ℂ → ℂ} {t : ℂ} (hχ : AnalyticAt ℂ χ t) (hd : deriv χ t ≠ 0) : map χ (𝓝 t) = 𝓝 (χ t) :=
  hχ.hasStrictDerivAt.map_nhds_eq hd

/-- `z ↦ z j(z)` keeps the upper half plane, the axis and the lower half plane -/
theorem AxisCoord.sign {j : ℂ → ℂ} (h : AxisCoord j) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (0 < z.im ↔ 0 < (z * j z).im) ∧ (z.im = 0 ↔ (z * j z).im = 0) := by
  have hd : deriv (fun z => z * j z) 0 ≠ 0 := by
    rw [h.hasDerivAt_mul.deriv]; intro h0; have := h.pos; rw [h0] at this; simp at this
  obtain ⟨r, hr, hinj⟩ := inj_near h.analytic_mul hd
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    have := Complex.continuous_conj.tendsto 0
    rwa [map_zero] at this
  have hs := conj_symm h.analytic h.real
  -- strict sign on the upper half plane
  have up : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (z * j z).im := by
    filter_upwards [h.upper, hs, ball_mem_nhds (0 : ℂ) hr, hc.eventually (ball_mem_nhds (0 : ℂ) hr)] with z h1 h2 h3 h4 h5
    refine lt_of_le_of_ne (h1 h5.le) fun h6 => ?_
    have h7 : conj z * j (conj z) = z * j z := by
      rw [h2, ← map_mul]; exact Complex.conj_eq_iff_im.2 h6.symm
    have h8 := hinj h4 h3 h7
    have := Complex.conj_eq_iff_im.1 h8
    linarith
  have hreal : ∀ᶠ z in 𝓝 (0 : ℂ), z.im = 0 → (z * j z).im = 0 := by
    filter_upwards [hs] with z h1 h2
    have h3 := Complex.conj_eq_iff_im.2 h2
    apply Complex.conj_eq_iff_im.1
    rw [map_mul, ← h1, h3]
  filter_upwards [up, hc.eventually up, hs, hreal] with z h1 h2 h3 h4
  have h5 : z.im < 0 → (z * j z).im < 0 := by
    intro h6
    have h7 := h2 (by rw [Complex.conj_im]; linarith)
    rw [h3, ← map_mul, Complex.conj_im] at h7
    linarith
  rcases lt_trichotomy z.im 0 with h6 | h6 | h6
  · have := h5 h6
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have := h4 h6
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => this, fun _ => h6⟩⟩
  · have := h1 h6
    exact ⟨⟨fun _ => this, fun _ => h6⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ### the coordinate -/

/-- **the flat coordinate**: `t = w j(w)`, where `w = z^(6/N)` and `z` is the flat coordinate of `t^(N-6) H(t) dt^6` -/
theorem flat_coordinate {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ j : ℂ → ℂ, AnalyticAt ℂ j 0 ∧ j 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), j w ≠ 0 ∧
        6 ^ 6 * j w ^ N * H (w * j w) * deriv (fun w => w * j w) w ^ 6 = (N : ℂ) ^ 6 * j w ^ 6) ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (H x).im = 0) → 0 < (H 0).re → AxisCoord j) := by
  obtain ⟨e, hea, he0, he, her⟩ := flat_series hH h0 hN
  set φ : ℂ → ℂ := fun t => t * e t with hφ
  have hφa : AnalyticAt ℂ φ 0 := analyticAt_id.mul hea
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφd : deriv φ 0 = e 0 := by
    have h1 : HasDerivAt φ (1 * e 0 + 0 * deriv e 0) 0 := (hasDerivAt_id' (0 : ℂ)).mul hea.differentiableAt.hasDerivAt
    rw [h1.deriv]; ring
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hφa.eventually_analyticAt
  obtain ⟨W, hW0, hW, hWl⟩ := exists_local_inverse isOpen_ball
    (fun z hz => (hB z hz).differentiableAt.differentiableWithinAt) (mem_ball_self hr) (by rw [hφd]; exact he0)
  rw [hφ0] at hW0 hW
  have hWa : AnalyticAt ℂ W 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hW] with w hw using hw.2.2.2.differentiableAt
  set j : ℂ → ℂ := dslope W 0 with hj
  have hjW : ∀ w, w * j w = W w := by
    intro w
    have := sub_smul_dslope W 0 w
    rw [sub_zero, smul_eq_mul, hW0, sub_zero] at this
    exact this
  have hjW' : (fun w => w * j w) = W := funext hjW
  have hWt : Tendsto W (𝓝 0) (𝓝 0) := by have := hWa.continuousAt.tendsto; rwa [hW0] at this
  have hje : ∀ᶠ w in 𝓝 (0 : ℂ), j w * e (W w) = 1 := by
    filter_upwards [hW] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [hj, dslope_same, hw.2.2.2.deriv, hW0, hφd, inv_mul_cancel₀ he0]
    · have h1 : W w * e (W w) = w := hw.1
      rw [← hjW w, mul_assoc] at h1
      have h2 := mul_left_cancel₀ hw0 (h1.trans (mul_one w).symm)
      rwa [hjW w] at h2
  have hja : AnalyticAt ℂ j 0 := hWa.dslope 0
  have hj0 : j 0 * e 0 = 1 := by have := hje.self_of_nhds; rwa [hW0] at this
  refine ⟨j, hja, left_ne_zero_of_mul_eq_one hj0, ?_, fun hr' hp => ?_⟩
  · filter_upwards [hje, hW, hWt.eventually he] with w h1 h2 h3
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [hjW', hjW, h2.2.2.2.deriv]
    have h4 : (deriv φ (W w))⁻¹ * deriv φ (W w) = 1 := inv_mul_cancel₀ h2.2.2.1
    set u := (deriv φ (W w))⁻¹
    set v := deriv φ (W w)
    set E := e (W w)
    have h5 : j w ^ N * E ^ N = 1 := by rw [← mul_pow, h1, one_pow]
    have h6 : j w ^ 6 * E ^ 6 = 1 := by rw [← mul_pow, h1, one_pow]
    have h7 : u ^ 6 * v ^ 6 = 1 := by rw [← mul_pow, h4, one_pow]
    calc 6 ^ 6 * j w ^ N * H (W w) * u ^ 6
        = 6 ^ 6 * j w ^ N * H (W w) * u ^ 6 * (j w ^ 6 * E ^ 6) := by rw [h6, mul_one]
      _ = j w ^ N * u ^ 6 * j w ^ 6 * (6 ^ 6 * E ^ 6 * H (W w)) := by ring
      _ = j w ^ N * u ^ 6 * j w ^ 6 * ((N : ℂ) ^ 6 * E ^ N * v ^ 6) := by rw [h3]
      _ = (N : ℂ) ^ 6 * j w ^ 6 * (j w ^ N * E ^ N) * (u ^ 6 * v ^ 6) := by ring
      _ = (N : ℂ) ^ 6 * j w ^ 6 := by rw [h5, h7]; ring
  · have hA := her hr' hp
    have hs := conj_symm hA.analytic hA.real
    have hc : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
      have := Complex.continuous_conj.tendsto 0
      rwa [map_zero] at this
    have hWr : ∀ᶠ x : ℝ in 𝓝 0, (W x).im = 0 := by
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → (W w).im = 0 := by
        filter_upwards [hW, hWt.eventually hs, (hc.comp hWt).eventually hWl] with w h1 h2 h3 h4
        apply Complex.conj_eq_iff_im.1
        have h5 : φ (conj (W w)) = w := by
          simp only [hφ]
          rw [h2, ← map_mul]
          have h6 : W w * e (W w) = w := h1.1
          rw [h6]; exact Complex.conj_eq_iff_im.2 h4
        have h7 : W (φ (conj (W w))) = conj (W w) := h3
        rw [h5] at h7; exact h7.symm
      filter_upwards [tendsto_ofReal_zero.eventually h1] with x hx using hx (Complex.ofReal_im x)
    have hj0r : j 0 = (((e 0).re)⁻¹ : ℝ) := by
      have e1 : e 0 = ((e 0).re : ℂ) := Complex.ext (by simp) (by simpa using hA.im_zero)
      rw [eq_inv_of_mul_eq_one_left hj0, Complex.ofReal_inv, ← e1]
    refine ⟨hja, ?_, ?_⟩
    · filter_upwards [hWr] with x hx
      by_cases hx0 : x = 0
      · rw [hx0, Complex.ofReal_zero, hj0r, Complex.ofReal_im]
      · rw [← hjW, Complex.im_ofReal_mul] at hx
        exact (mul_eq_zero.1 hx).resolve_left hx0
    · rw [hj0r, Complex.ofReal_re]; exact inv_pos.2 hA.pos

end RoundLean
