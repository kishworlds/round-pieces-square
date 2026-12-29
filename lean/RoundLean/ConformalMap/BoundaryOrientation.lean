/-
The boundary extension preserves the orientation: once around the boundary with `Q` on the left is once around the circle,
counterclockwise; and the boundary points keep their order on the real line, in the coordinate of the upper half plane.
Main definition: `BoundaryLoop`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Convex.Contractible
import RoundLean.ConformalMap.BoundaryCoordinate

open Metric Set Filter Topology

namespace RoundLean

/-- a closed curve that runs once along the boundary of `Q` (period `T`, injective on one period).  `left`: at one point `γ t₀`, with
the sector coordinate `γ t₀ + l ζ^e`, the curve starts along the positive real axis of `ζ`, so that `Q` (the upper half plane of
`ζ`) is on its left.  That `γ` reaches all boundary points is not asked (it follows, `BoundaryLoop.range_eq`). -/
structure BoundaryLoop (Q : Set ℂ) (γ : ℝ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  cont : Continuous γ
  per : ∀ t, γ (t + T) = γ t
  inj : InjOn γ (Ico 0 T)
  mem : ∀ t, γ t ∈ frontier Q
  left : ∃ (t₀ : ℝ) (l : ℂ) (e ρ : ℝ), SectorAt Q (γ t₀) l e ρ ∧ ∀ᶠ t in 𝓝[>] t₀, ∃ x : ℝ, 0 < x ∧ γ t = sec (γ t₀) l e x

theorem int_eq_zero_of_abs {n : ℤ} (h : |(n:ℝ) * (2 * Real.pi)| < 2 * Real.pi) : n = 0 := by
  have hpi := Real.pi_pos
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  have h5 : |(n:ℝ)| < 1 := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)

theorem exp_mul_I_eq {a b : ℝ} (h : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I)) : ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

namespace BoundaryLoop

variable {Q : Set ℂ} {γ : ℝ → ℂ} {T : ℝ}

theorem per_int (h : BoundaryLoop Q γ T) (t : ℝ) (n : ℤ) : γ (t + n * T) = γ t :=
  (show Function.Periodic γ T from h.per).int_mul n t

theorem eq_imp (h : BoundaryLoop Q γ T) {t t' : ℝ} (heq : γ t = γ t') : ∃ n : ℤ, t' = t + n * T := by
  have hT := h.pos
  have red : ∀ t : ℝ, t + (-⌊t / T⌋ : ℤ) * T ∈ Ico 0 T := by
    intro t
    have h1 := Int.floor_le (t / T)
    have h2 := Int.lt_floor_add_one (t / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    push_cast
    constructor <;> linarith
  have h1 := h.inj (red t) (red t') (by rw [h.per_int, h.per_int, heq])
  refine ⟨⌊t' / T⌋ - ⌊t / T⌋, ?_⟩
  push_cast at h1 ⊢
  linarith

end BoundaryLoop

namespace DiskBij

variable {Q : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {T : ℝ}

/-- on the axis the exponent of a boundary chart is real and increases -/
theorem _root_.RoundLean.BoundaryChart.axis_real {F G : ℂ → ℂ} {a : ℝ} (hG : BoundaryChart F G a) {y : ℝ} (hy : |y| < a) :
    G y = ((G y).re : ℂ) := by
  have hyb : (y : ℂ) ∈ box a := ⟨by simpa using hy, by simpa using hG.pos⟩
  have h4 := hG.symm _ hyb
  rw [Complex.conj_ofReal] at h4
  exact Complex.ext (by simp) (by simpa using Complex.conj_eq_iff_im.1 h4.symm)

theorem _root_.RoundLean.BoundaryChart.axis_increases {F G : ℂ → ℂ} {a : ℝ} (hG : BoundaryChart F G a) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 0 < x → x < η → |x| < a ∧ 0 < (G x).re - (G 0).re ∧ (G x).re - (G 0).re < Real.pi := by
  have hbox := (isOpen_box a).mem_nhds hG.zero_mem
  have hGd : HasDerivAt G (deriv G 0) ((0:ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact (hG.diff.differentiableAt hbox).hasDerivAt
  have hg : HasDerivAt (fun x : ℝ => (G x).re) (deriv G 0).re 0 := hGd.real_of_complex
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < slope (fun x : ℝ => (G x).re) 0 x :=
    (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hG.deriv_zero.2)
  have h2 : ∀ᶠ x : ℝ in 𝓝 0, (G x).re < (G 0).re + Real.pi := by
    have h3 := hg.continuousAt.tendsto
    simp only [Complex.ofReal_zero] at h3
    exact h3.eventually (gt_mem_nhds (by linarith [Real.pi_pos]))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 h1).and h2)
  refine ⟨min r a, lt_min hr hG.pos, fun x hx hxr => ?_⟩
  have hx1 : |x| < r := by rw [abs_of_pos hx]; exact hxr.trans_le (min_le_left _ _)
  obtain ⟨h3, h4⟩ := hr' x (by simpa using hx1)
  have h5 := h3 hx.ne'
  rw [slope_def_field, sub_zero, Complex.ofReal_zero] at h5
  refine ⟨by rw [abs_of_pos hx]; exact hxr.trans_le (min_le_right _ _), ?_, by linarith⟩
  have h6 := mul_pos h5 hx
  rwa [div_mul_cancel₀ _ hx.ne'] at h6

/-- just after `t₀` the angle of the image increases -/
theorem angle_increases (h : DiskBij Q f) (hD : SectorDomain Q) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hγ : BoundaryLoop Q γ T) (hθγ : ∀ t, bext Q f (γ t) = Complex.exp (θ t * Complex.I)) {t₀ : ℝ} {l : ℂ} {e ρ : ℝ}
    (hs : SectorAt Q (γ t₀) l e ρ) (hl : ∀ᶠ t in 𝓝[>] t₀, ∃ x : ℝ, 0 < x ∧ γ t = sec (γ t₀) l e x) :
    ∀ᶠ t in 𝓝[>] t₀, θ t₀ < θ t := by
  obtain ⟨a, G, haρ, hG⟩ := h.exists_chart hs
  obtain ⟨η, hη, hηall⟩ := hG.axis_increases
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hs.l_ne
  have hr : 0 < ‖l‖ * η ^ e := mul_pos hlpos (Real.rpow_pos_of_pos hη e)
  have n1 : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ ball (γ t₀) (‖l‖ * η ^ e) :=
    mem_nhdsWithin_of_mem_nhds (hγ.cont.continuousAt.eventually (ball_mem_nhds _ hr))
  have n2 : ∀ᶠ t in 𝓝[>] t₀, θ t ∈ ball (θ t₀) Real.pi :=
    mem_nhdsWithin_of_mem_nhds (hθ.continuousAt.eventually (ball_mem_nhds _ Real.pi_pos))
  have q0 : Complex.exp (θ t₀ * Complex.I) = Complex.exp ((G 0).re * Complex.I) := by
    have h0 := hG.axis_real (y := 0) (by simpa using hG.pos)
    rw [Complex.ofReal_zero] at h0
    rw [← hθγ, bext_chart (hγ.mem t₀) hs hG, ← h0, mul_comm]
  obtain ⟨n₀, hn₀⟩ := exp_mul_I_eq q0
  filter_upwards [hl, n1, n2] with t h1 h2 h3
  obtain ⟨x, hx, hxt⟩ := h1
  rw [hxt, mem_ball, dist_eq_norm, norm_sec_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at h2
  have hxη : x < η := (Real.rpow_lt_rpow_iff hx.le hη.le hs.e_pos).1 (lt_of_mul_lt_mul_left h2 hlpos.le)
  obtain ⟨g1, g2, g3⟩ := hηall x hx hxη
  have hxb : (x : ℂ) ∈ box a := ⟨by simpa using g1, by simpa using hG.pos⟩
  have q1 : Complex.exp (θ t * Complex.I) = Complex.exp ((G x).re * Complex.I) := by
    rw [← hθγ, hxt, (h.bext_sec hD hs haρ hG x hxb (by simp)).2, ← hG.axis_real g1, mul_comm]
  obtain ⟨n, hn⟩ := exp_mul_I_eq q1
  rw [mem_ball, Real.dist_eq, abs_lt] at h3
  have h5 : n - n₀ = 0 := by
    apply int_eq_zero_of_abs
    push_cast
    rw [abs_lt, sub_mul]
    constructor <;> linarith [h3.1, h3.2]
  have h6 : (n : ℝ) = n₀ := by rw [show n = n₀ by omega]
  rw [hn, hn₀, h6]
  linarith

/-- **The orientation.**  Along a curve that runs once around the boundary with `Q` on the left, the image on the circle is
`e^{iθ}` with a continuous, strictly increasing `θ` that grows by `2π` in one period: once around, counterclockwise. -/
theorem exists_angle (h : DiskBij Q f) (hD : SectorDomain Q) (hγ : BoundaryLoop Q γ T) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + T) = θ t + 2 * Real.pi) ∧
      ∀ t, bext Q f (γ t) = Complex.exp (θ t * Complex.I) := by
  have hpi := Real.pi_pos
  have hT := hγ.pos
  have hcl : ∀ t, γ t ∈ closure Q := fun t => (hγ.mem t).1
  have hbc : Continuous fun t => bext Q f (γ t) := by
    rw [← continuousOn_univ]
    exact (h.bext_continuousOn hD).comp hγ.cont.continuousOn fun t _ => hcl t
  -- the lift to the line
  let c : C(ℝ, Circle) := ⟨fun t => ⟨bext Q f (γ t), mem_sphere_zero_iff_norm.2 (h.bext_norm hD (hγ.mem t))⟩, hbc.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c 0 (Complex.arg (c 0 : ℂ)) (Circle.exp_arg _)
  have hθγ : ∀ t, bext Q f (γ t) = Complex.exp (F t * Complex.I) := by
    intro t
    have h1 := congrFun hF t
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [Function.comp_apply, Circle.coe_exp] at h2
    exact h2.symm
  have hθ : Continuous F := F.continuous
  -- one period
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ t, F (t + T) = F t + d * (2 * Real.pi) := by
    obtain ⟨d, hd⟩ := exp_mul_I_eq (a := F (0 + T)) (b := F 0) (by rw [← hθγ, ← hθγ, hγ.per])
    refine ⟨d, fun t => ?_⟩
    have := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => F (t + T)) (g₂ := fun t => F t + d * (2 * Real.pi))
      (hθ.comp (continuous_id.add continuous_const)) (hθ.add continuous_const) (by
        funext t
        apply Circle.ext
        simp only [Function.comp_apply, Circle.coe_exp]
        rw [← hθγ, hγ.per, hθγ]
        push_cast
        rw [add_mul, Complex.exp_add, show (d : ℂ) * (2 * Real.pi) * Complex.I = d * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]) 0 hd
    exact congrFun this t
  -- equal angles come from equal points
  have hinj : ∀ t t' (n : ℤ), F t' = F t + n * (2 * Real.pi) → ∃ m : ℤ, t' = t + m * T := by
    intro t t' n hn
    apply hγ.eq_imp
    apply h.bext_injOn hD (hcl t) (hcl t')
    rw [hθγ, hθγ, hn]
    push_cast
    rw [add_mul, Complex.exp_add, show (n : ℂ) * (2 * Real.pi) * Complex.I = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨t₀, l, e, ρ, hs, hl⟩ := hγ.left
  have hinc := h.angle_increases hD hθ hγ hθγ hs hl
  -- on less than one period after `t₀` the angle increases
  have no_mult : ∀ {t t' : ℝ} (m : ℤ), t' = t + m * T → |t' - t| < T → t' = t := by
    intro t t' m hm hlt
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hT] at hlt
    have h1 : |(m:ℝ)| < 1 := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm, h2]; simp
  have hmono : ∀ b, t₀ < b → b < t₀ + T → StrictMonoOn F (Icc t₀ b) := by
    intro b hb hbT
    have hi : InjOn F (Icc t₀ b) := by
      intro t ht t' ht' heq
      obtain ⟨m, hm⟩ := hinj t t' 0 (by rw [heq]; simp)
      refine (no_mult m hm ?_).symm
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    refine (hθ.continuousOn.strictMonoOn_of_injOn_Icc' hb.le hi).resolve_right fun hanti => ?_
    obtain ⟨t, h1, h2, h3⟩ := (hinc.and (Ioo_mem_nhdsGT hb)).exists
    have := hanti (left_mem_Icc.2 hb.le) ⟨h2.le, h3.le⟩ h2
    linarith
  have hhalf : F t₀ < F (t₀ + T / 2) :=
    hmono (t₀ + T / 2) (by linarith) (by linarith) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have hend : F (t₀ + T / 2) ≤ F (t₀ + T) := by
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] (t₀ + T), F t < F (t₀ + T / 2) :=
      mem_nhdsWithin_of_mem_nhds (hθ.continuousAt.eventually (gt_mem_nhds (not_le.1 hcon)))
    obtain ⟨t, h2, h3, h4⟩ := (h1.and (Ioo_mem_nhdsLT (show t₀ + T / 2 < t₀ + T by linarith))).exists
    have := hmono t (by linarith) h4 ⟨by linarith, h3.le⟩ (right_mem_Icc.2 (by linarith)) h3
    linarith
  have hd1 : 1 ≤ d := by
    have h1 := hd t₀
    have h2 : (0:ℝ) < d * (2 * Real.pi) := by linarith
    have h3 : (0:ℝ) < d := (mul_pos_iff_of_pos_right (by positivity)).1 h2
    exact_mod_cast h3
  -- not more than one turn
  have hd2 : d = 1 := by
    by_contra hne
    have h1 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have h2 := hd t₀
    have h3 : F t₀ + 2 * Real.pi ∈ Ioo (F t₀) (F (t₀ + T)) := ⟨by linarith, by rw [h2]; nlinarith⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo (show t₀ ≤ t₀ + T by linarith) hθ.continuousOn h3
    obtain ⟨m, hm⟩ := hinj t₀ t 1 (by rw [ht']; push_cast; ring)
    have := no_mult m hm (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    linarith [ht.1]
  have hd' : ∀ t, F (t + T) = F t + 2 * Real.pi := fun t => by rw [hd t, hd2]; push_cast; ring
  have hdm : ∀ (m : ℤ) t, F (t + m * T) = F t + m * (2 * Real.pi) := by
    intro m t
    have hper : Function.Periodic (fun t => F t - t / T * (2 * Real.pi)) T := by
      intro t
      show F (t + T) - (t + T) / T * (2 * Real.pi) = F t - t / T * (2 * Real.pi)
      rw [hd', add_div, div_self hT.ne']; ring
    have h1 := hper.int_mul m t
    have h2 : (t + m * T) / T = t / T + m := by field_simp
    simp only [h2] at h1
    linarith
  refine ⟨F, hθ, ?_, hd', hθγ⟩
  have hi : Function.Injective F := by
    intro t t' heq
    obtain ⟨m, hm⟩ := hinj t t' 0 (by rw [heq]; simp)
    have h1 := hdm m t
    rw [← hm, ← heq] at h1
    have h2 : (m:ℝ) * (2 * Real.pi) = 0 := by linarith
    have h3 : (m:ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    rw [hm, h3]; ring
  refine (hθ.strictMono_of_inj hi).resolve_right fun hanti => ?_
  have := hanti (show t₀ < t₀ + T by linarith)
  rw [hd'] at this
  linarith

/-- the curve reaches every boundary point -/
theorem loop_range (h : DiskBij Q f) (hD : SectorDomain Q) (hγ : BoundaryLoop Q γ T) : range γ = frontier Q := by
  obtain ⟨θ, hθ, -, hper, hθγ⟩ := h.exists_angle hD hγ
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩; exact hγ.mem t
  intro w hw
  have h1 := h.bext_norm hD hw
  have h2 : bext Q f w = Complex.exp (Complex.arg (bext Q f w) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (bext Q f w)
    rw [h1, Complex.ofReal_one, one_mul] at this
    exact this.symm
  -- some angle of `w` lies between `θ 0` and `θ 0 + 2π`
  set α := Complex.arg (bext Q f w)
  have hpi := Real.pi_pos
  set n : ℤ := ⌊(α - θ 0) / (2 * Real.pi)⌋
  have h3 := Int.floor_le ((α - θ 0) / (2 * Real.pi))
  have h4 := Int.lt_floor_add_one ((α - θ 0) / (2 * Real.pi))
  rw [le_div_iff₀ (by positivity)] at h3
  rw [div_lt_iff₀ (by positivity)] at h4
  have h5 := hper 0
  rw [zero_add] at h5
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hγ.pos.le hθ.continuousOn (show α - n * (2 * Real.pi) ∈ Icc (θ 0) (θ T) from
    ⟨by linarith, by rw [h5]; linarith⟩)
  refine ⟨t, h.bext_injOn hD (hγ.mem t).1 hw.1 ?_⟩
  rw [hθγ, h2, ht]
  push_cast
  rw [sub_mul, Complex.exp_sub, show (n : ℂ) * (2 * Real.pi) * Complex.I = n * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-! ### the order on the real line -/

/-- `cay (tan ψ) = -e^{2iψ}` -/
theorem cay_tan {ψ : ℝ} (hψ : Real.cos ψ ≠ 0) : cay (Real.tan ψ) = -Complex.exp ((2 * ψ : ℝ) * Complex.I) := by
  have hc : (Real.cos ψ : ℂ) ≠ 0 := by exact_mod_cast hψ
  have h2 := add_I_ne (ξ := (Real.tan ψ : ℂ)) (by simp)
  have e1 : Complex.exp ((2 * ψ : ℝ) * Complex.I) = (Real.cos ψ + Real.sin ψ * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have e2 : (Real.sin ψ : ℂ) ^ 2 + (Real.cos ψ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ψ
  unfold cay
  rw [div_eq_iff h2, e1, Real.tan_eq_sin_div_cos]
  push_cast at *
  field_simp
  linear_combination (-(Complex.sin ψ) + Complex.I * Complex.cos ψ) * e2
    + (Complex.sin ψ ^ 3 + 2 * Complex.sin ψ * Complex.cos ψ ^ 2 + Complex.I * Complex.cos ψ * Complex.sin ψ ^ 2) * Complex.I_sq

/-- **The order.**  If the point `γ t₁` of the boundary goes to 1 (it is `g(∞)`), the coordinate
`ξ = X t` of the other boundary points `γ t`, `t₁ < t < t₁ + T`, increases with `t` through all real numbers. -/
theorem exists_order (h : DiskBij Q f) (hD : SectorDomain Q) (hγ : BoundaryLoop Q γ T) {t₁ : ℝ} (h1 : bext Q f (γ t₁) = 1) :
    ∃ X : ℝ → ℝ, StrictMonoOn X (Ioo t₁ (t₁ + T)) ∧ ContinuousOn X (Ioo t₁ (t₁ + T)) ∧ BijOn X (Ioo t₁ (t₁ + T)) univ ∧
      ∀ t ∈ Ioo t₁ (t₁ + T), bext Q f (γ t) = cay (X t) ∧ binv Q f (cay (X t)) = γ t := by
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, hmono, hper, hθγ⟩ := h.exists_angle hD hγ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ t₁ = 0 + n * (2 * Real.pi) := by
    apply exp_mul_I_eq
    rw [← hθγ, h1]; simp
  rw [zero_add] at hn
  set ψ : ℝ → ℝ := fun t => (θ t - θ t₁ - Real.pi) / 2 with hψ
  have hψm : ∀ t ∈ Ioo t₁ (t₁ + T), ψ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    have a1 := hmono ht.1
    have a2 := hmono ht.2
    rw [hper] at a2
    simp only [hψ]
    constructor <;> linarith
  have hcos : ∀ t ∈ Ioo t₁ (t₁ + T), Real.cos (ψ t) ≠ 0 := fun t ht => (Real.cos_pos_of_mem_Ioo (hψm t ht)).ne'
  have hψc : Continuous ψ := by simp only [hψ]; fun_prop
  have hX : StrictMonoOn (fun t => Real.tan (ψ t)) (Ioo t₁ (t₁ + T)) := by
    intro t ht t' ht' hlt
    refine Real.strictMonoOn_tan (hψm t ht) (hψm t' ht') ?_
    have := hmono hlt
    simp only [hψ]
    linarith
  have hval : ∀ t ∈ Ioo t₁ (t₁ + T), bext Q f (γ t) = cay ((Real.tan (ψ t) : ℝ) : ℂ) := by
    intro t ht
    rw [cay_tan (hcos t ht), hθγ]
    have e : ((2 * ψ t : ℝ) : ℂ) * Complex.I = θ t * Complex.I - n * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
      simp only [hψ, hn]; push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, div_one, div_neg, div_one, neg_neg]
  refine ⟨fun t => Real.tan (ψ t), hX, ?_, ⟨fun _ _ => mem_univ _, hX.injOn, ?_⟩, fun t ht => ⟨hval t ht, ?_⟩⟩
  · intro t ht
    exact ((Real.continuousAt_tan.2 (hcos t ht)).comp hψc.continuousAt).continuousWithinAt
  · intro y _
    have a1 := Real.arctan_mem_Ioo y
    have a2 := hper t₁
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo (show t₁ ≤ t₁ + T by linarith [hγ.pos]) hψc.continuousOn
      (show Real.arctan y ∈ Ioo (ψ t₁) (ψ (t₁ + T)) by
        simp only [hψ, a2]
        constructor <;> linarith [a1.1, a1.2])
    exact ⟨t, ht, by show Real.tan (ψ t) = y; rw [ht', Real.tan_arctan]⟩
  · show binv Q f (cay ((Real.tan (ψ t) : ℝ) : ℂ)) = γ t
    rw [← hval t ht, h.binv_bext hD (hγ.mem t).1]

/-- the disk can be turned so that a given boundary point goes to 1 -/
theorem exists_normalized (h : DiskBij Q f) (hD : SectorDomain Q) {p : ℂ} (hp : p ∈ frontier Q) :
    ∃ f', DiskBij Q f' ∧ bext Q f' p = 1 := by
  have h1 := h.bext_norm hD hp
  set c := (bext Q f p)⁻¹ with hc
  have hb0 : bext Q f p ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
  have hc0 : c ≠ 0 := inv_ne_zero hb0
  have hcn : ‖c‖ = 1 := by rw [hc, norm_inv, h1, inv_one]
  refine ⟨fun z => c * f z, ⟨h.isOpen, h.diff.const_mul c, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have := h.bij.mapsTo hz
    rw [mem_ball_zero_iff] at this ⊢
    rwa [norm_mul, hcn, one_mul]
  · intro z hz z' hz' heq
    exact h.bij.injOn hz hz' (mul_left_cancel₀ hc0 heq)
  · intro y hy
    obtain ⟨z, hz, hz'⟩ := h.bij.surjOn (show c⁻¹ * y ∈ ball (0:ℂ) 1 by
      rw [mem_ball_zero_iff] at hy ⊢
      rwa [norm_mul, norm_inv, hcn, inv_one, one_mul])
    exact ⟨z, hz, by show c * f z = y; rw [hz', mul_inv_cancel_left₀ hc0]⟩
  · obtain ⟨l, e, ρ, hs⟩ := hD.sector p hp
    obtain ⟨a, G, _, hG⟩ := h.exists_chart hs
    have h2 := tendsto_boundary hs hG
    rw [← bext_chart hp hs hG] at h2
    have h3 := extendFrom_eq hp.1 (h2.const_mul c)
    rw [bext, h3, hc, inv_mul_cancel₀ hb0]

end DiskBij

end RoundLean
