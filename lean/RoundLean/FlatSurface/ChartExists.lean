/-
There is a flat chart around every point of the closed disk (`ChartStmt` in `Assembly/Steps.lean`).
-/
import RoundLean.Assembly.Steps
import RoundLean.FlatSurface.WedgeModel

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean.Assembly

variable {K : ℕ}

/-! ### the sextic -/

/-- the sextic without some of the poles -/
noncomputable def sexticOn (p : Par K) (s : Finset (Fin (K + 6 + 1))) (ξ : ℂ) : ℂ :=
  (p.2.2 : ℂ) ^ 6 * (∏ j ∈ s, ((ξ - p.1 j) ^ 2)⁻¹) * ∏ l, (ξ - p.2.1 l) * (ξ - conj (p.2.1 l))

theorem sextic_eq (p : Par K) : sextic p = sexticOn p Finset.univ := rfl

theorem sexticOn_analytic (p : Par K) {s : Finset (Fin (K + 6 + 1))} {ξ : ℂ} (h : ∀ j ∈ s, ξ ≠ p.1 j) :
    AnalyticAt ℂ (fun t => sexticOn p s (ξ + t)) 0 := by
  have ha : AnalyticAt ℂ (fun t : ℂ => ξ + t) 0 := analyticAt_const.add analyticAt_id
  unfold sexticOn
  refine (analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j hj => ?_)).mul (Finset.analyticAt_fun_prod _ fun l _ => ?_)
  · refine ((ha.sub analyticAt_const).pow 2).inv ?_
    show (ξ + 0 - (p.1 j : ℂ)) ^ 2 ≠ 0
    rw [add_zero]; exact pow_ne_zero 2 (sub_ne_zero.2 (h j hj))
  · exact (ha.sub analyticAt_const).mul (ha.sub analyticAt_const)

theorem sexticOn_ne (p : Par K) (hp : Surface.IsParam p) {s : Finset (Fin (K + 6 + 1))} {ξ : ℂ} (h : ∀ j ∈ s, ξ ≠ p.1 j)
    (h1 : ∀ l, ξ ≠ p.2.1 l) (h2 : 0 ≤ ξ.im) : sexticOn p s ξ ≠ 0 := by
  have hc : (p.2.2 : ℂ) ≠ 0 := by exact_mod_cast hp.c.ne'
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hc) (Finset.prod_ne_zero_iff.2 fun j hj =>
    inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 (h j hj))))) (Finset.prod_ne_zero_iff.2 fun l _ =>
      mul_ne_zero (sub_ne_zero.2 (h1 l)) (sub_ne_zero.2 fun e => ?_))
  have := congrArg Complex.im e
  rw [Complex.conj_im] at this
  linarith [hp.pos l]

/-- on the axis the sextic is real and positive -/
theorem sexticOn_real (p : Par K) (hp : Surface.IsParam p) (s : Finset (Fin (K + 6 + 1))) (x : ℝ) :
    ∃ y : ℝ, sexticOn p s x = y ∧ ((∀ j ∈ s, x ≠ p.1 j) → 0 < y) := by
  refine ⟨p.2.2 ^ 6 * (∏ j ∈ s, ((x - p.1 j) ^ 2)⁻¹) * ∏ l, Complex.normSq (x - p.2.1 l), ?_, fun h => ?_⟩
  · unfold sexticOn
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Complex.mul_conj, map_sub, Complex.conj_ofReal]
  · refine mul_pos (mul_pos (pow_pos hp.c 6) (Finset.prod_pos fun j hj => ?_)) (Finset.prod_pos fun l _ => ?_)
    · have := sub_ne_zero.2 (h j hj); positivity
    · refine Complex.normSq_pos.2 (sub_ne_zero.2 fun e => ?_)
      have := congrArg Complex.im e
      rw [Complex.ofReal_im] at this
      exact (hp.pos l).ne this

/-- the sextic at infinity, in the coordinate `u = -1/ξ` -/
noncomputable def sexticInf (p : Par K) (u : ℂ) : ℂ :=
  (p.2.2 : ℂ) ^ 6 * (∏ j, ((1 + u * p.1 j) ^ 2)⁻¹) * ∏ l, (1 + u * p.2.1 l) * (1 + u * conj (p.2.1 l))

theorem sexticInf_eq (p : Par K) {u : ℂ} (hu : u ≠ 0) : u⁻¹ ^ 12 * sextic p (-u⁻¹) = sexticInf p u := by
  have e1 : ∀ j, ((-u⁻¹ - (p.1 j : ℂ)) ^ 2)⁻¹ = u ^ 2 * ((1 + u * p.1 j) ^ 2)⁻¹ := by
    intro j
    have : -u⁻¹ - (p.1 j : ℂ) = -(u⁻¹ * (1 + u * p.1 j)) := by field_simp; ring
    rw [this, neg_sq, mul_pow, mul_inv, inv_pow, inv_inv]
  have e2 : ∀ l, (-u⁻¹ - p.2.1 l) * (-u⁻¹ - conj (p.2.1 l)) = u⁻¹ ^ 2 * ((1 + u * p.2.1 l) * (1 + u * conj (p.2.1 l))) := by
    intro l; field_simp; ring
  unfold sextic sexticInf
  rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_congr rfl fun l _ => e2 l, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have e3 : u⁻¹ ^ 12 * ((u ^ 2) ^ (K + 6 + 1) * (u⁻¹ ^ 2) ^ (K + 1)) = 1 := by
    rw [← pow_mul, ← pow_mul, show 2 * (K + 6 + 1) = 12 + 2 * (K + 1) by ring, pow_add, inv_pow, inv_pow]
    have h1 : u ^ 12 ≠ 0 := pow_ne_zero _ hu
    have h2 : u ^ (2 * (K + 1)) ≠ 0 := pow_ne_zero _ hu
    field_simp
  generalize (∏ j, ((1 + u * (p.1 j : ℂ)) ^ 2)⁻¹) = P
  generalize (∏ l, (1 + u * p.2.1 l) * (1 + u * conj (p.2.1 l))) = Q
  linear_combination ((p.2.2 : ℂ) ^ 6 * P * Q) * e3

theorem sexticInf_analytic (p : Par K) : AnalyticAt ℂ (sexticInf p) 0 := by
  have hlin : ∀ a : ℂ, AnalyticAt ℂ (fun u : ℂ => 1 + u * a) 0 := fun a => by
    have h1 : AnalyticAt ℂ (fun u : ℂ => u * a) 0 := AnalyticAt.mul analyticAt_id analyticAt_const
    exact AnalyticAt.add analyticAt_const h1
  have h1 : AnalyticAt ℂ (fun u : ℂ => ∏ j, ((1 + u * p.1 j) ^ 2)⁻¹) 0 := by
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    have h2 : AnalyticAt ℂ (fun u : ℂ => (1 + u * p.1 j) ^ 2) 0 := (hlin _).pow 2
    exact h2.inv (by simp)
  have h2 : AnalyticAt ℂ (fun u : ℂ => ∏ l, (1 + u * p.2.1 l) * (1 + u * conj (p.2.1 l))) 0 :=
    Finset.analyticAt_fun_prod _ fun l _ => (hlin _).mul (hlin _)
  have h3 : AnalyticAt ℂ (fun u : ℂ => (p.2.2 : ℂ) ^ 6 * ∏ j, ((1 + u * p.1 j) ^ 2)⁻¹) 0 := analyticAt_const.mul h1
  exact h3.mul h2

theorem sexticInf_zero (p : Par K) : sexticInf p 0 = ((p.2.2 ^ 6 : ℝ) : ℂ) := by
  unfold sexticInf; simp

theorem sexticInf_real (p : Par K) (x : ℝ) : (sexticInf p x).im = 0 := by
  have : sexticInf p x = ((p.2.2 ^ 6 * (∏ j, ((1 + x * p.1 j) ^ 2)⁻¹) * ∏ l, Complex.normSq (1 + x * p.2.1 l) : ℝ) : ℂ) := by
    unfold sexticInf
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← Complex.mul_conj]; simp
  rw [this, Complex.ofReal_im]

/-! ### from local data to a chart -/

theorem wedgeM_eq : wedgeM = wedgeO := rfl

theorem _root_.RoundLean.ModelChart.shrink {R : ℂ → ℂ} {M : Set ℂ} {χ : ℂ → ℂ} {r r' : ℝ} (h : ModelChart R M (ball 0 r) χ) (hr : r' ≤ r) :
    ModelChart R M (ball 0 r') χ := by
  have hs : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball hr
  exact ⟨h.openM, h.convM, isOpen_ball, convex_ball _ _, h.cont.mono (inter_subset_inter_right _ hs), h.diff.mono (inter_subset_inter_right _ hs),
    fun z hz => h.flat z ⟨hz.1, hs hz.2⟩, fun z hz => h.inner z ⟨hz.1, hs hz.2⟩, fun z hz => h.wall z ⟨hz.1, hs hz.2⟩⟩

theorem Kind.Spec.shrink {p : Par K} {κ : Kind K} {χ : ℂ → ℂ} {r r' : ℝ} (h : κ.Spec p r χ) (hr : r' ≤ r) : κ.Spec p r' χ := by
  have hs : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball hr
  cases κ with
  | plane => exact ModelChart.shrink h hr
  | half => exact ⟨h.1.shrink hr, h.2⟩
  | wedge i => exact ⟨h.1.shrink hr, h.2⟩
  | cone l => exact ⟨h.1.mono hs, h.2.1.mono_left hs, h.2.2.1, h.2.2.2.1, fun w hw => h.2.2.2.2 w (hs hw)⟩

theorem Kind.zero_mem (κ : Kind K) : (0 : ℂ) ∈ closure κ.M := by
  cases κ with
  | plane => exact subset_closure (mem_univ _)
  | half => rw [Kind.M, Complex.closure_setOfPred_lt_im]; simp
  | wedge i => rw [Kind.M, wedgeM_eq, closure_wedgeO]; exact zero_mem_wedgeC
  | cone l => exact subset_closure (mem_univ _)

/-- a map with the right local form is a chart, after its radius is made smaller -/
theorem exists_chart_of {p : Par K} {κ : Kind K} {χ : ℂ → ℂ} {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hS : κ.Spec p r₀ χ)
    (hi : InjOn χ (closure κ.M ∩ ball 0 r₁)) (hc : ContinuousWithinAt χ (closure κ.M) 0)
    (hn : ∀ r > 0, χ '' (closure κ.M ∩ ball 0 r) ∈ 𝓝[closedBall 0 1] (χ 0))
    (hj : ∀ j, χ 0 = cay (p.1 j) → κ = .wedge j) (hl : ∀ l, χ 0 = cay (p.2.1 l) → κ = .cone l) :
    ∃ c : LocalChart p, c.χ = χ ∧ c.kind = κ := by
  have e1 : ∀ᶠ z in 𝓝[closure κ.M] 0, ∀ j, χ z = cay (p.1 j) → χ 0 = cay (p.1 j) := by
    refine eventually_all.2 fun j => ?_
    by_cases h : χ 0 = cay (p.1 j)
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [hc.eventually_ne h] with z hz h' using absurd h' hz
  have e2 : ∀ᶠ z in 𝓝[closure κ.M] 0, ∀ l, χ z = cay (p.2.1 l) → χ 0 = cay (p.2.1 l) := by
    refine eventually_all.2 fun j => ?_
    by_cases h : χ 0 = cay (p.2.1 j)
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [hc.eventually_ne h] with z hz h' using absurd h' hz
  obtain ⟨r₂, hr₂, hB⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (e1.and e2))
  set r := min r₀ (min r₁ r₂) with hr
  have hr0 : 0 < r := lt_min h0 (lt_min h1 hr₂)
  have s1 : ball (0 : ℂ) r ⊆ ball 0 r₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have s2 : ball (0 : ℂ) r ⊆ ball 0 r₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hz0 : ∀ z ∈ closure κ.M ∩ ball 0 r, χ z = χ 0 → z = 0 := fun z hz h =>
    hi ⟨hz.1, s1 hz.2⟩ ⟨κ.zero_mem, mem_ball_self h1⟩ h
  refine ⟨⟨κ, χ, r, hr0, hS.shrink (min_le_left _ _), hi.mono (inter_subset_inter_right _ s1), fun r' h _ => hn r' h, fun z hz j h => ?_,
    fun z hz l h => ?_⟩, rfl, rfl⟩
  · have h3 := (hB z (s2 hz.2) hz.1).1 j h
    exact ⟨hz0 z hz (h.trans h3.symm), hj j h3⟩
  · have h3 := (hB z (s2 hz.2) hz.1).2 l h
    exact ⟨hz0 z hz (h.trans h3.symm), hl l h3⟩

/-! ### the four kinds -/

theorem cay_corner_ne_cone {p : Par K} (hp : Surface.IsParam p) (x : ℝ) (l : Fin (K + 1)) : cay x ≠ cay (p.2.1 l) := by
  intro h
  have h1 := norm_cay_real x
  rw [h] at h1
  exact (norm_cay_lt (hp.pos l)).ne h1

/-- the coordinate `ξ₀ + w j(w)` and its image in the disk, at a point of the open upper half plane -/
theorem inner_map {ξ₀ : ℂ} (h0 : 0 < ξ₀.im) {j : ℂ → ℂ} (hj : AnalyticAt ℂ j 0) (hj0 : j 0 ≠ 0) :
    AnalyticAt ℂ (fun w => cay (ξ₀ + w * j w)) 0 ∧ deriv (fun w => cay (ξ₀ + w * j w)) 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun w => w * j w) w ∧ 0 < (ξ₀ + w * j w).im := by
  have hGa : AnalyticAt ℂ (fun w => w * j w) 0 := analyticAt_id.mul hj
  have hGd : HasDerivAt (fun w => w * j w) (j 0) 0 := by
    have h1 : HasDerivAt (fun z => z * j z) (1 * j 0 + 0 * deriv j 0) 0 := (hasDerivAt_id' (0 : ℂ)).mul hj.differentiableAt.hasDerivAt
    simpa using h1
  have hc : ContinuousAt (fun w => (ξ₀ + w * j w).im) 0 :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.add hGa.continuousAt)
  have hpos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (ξ₀ + w * j w).im := hc.eventually (lt_mem_nhds (by simpa using h0))
  have hx : ξ₀ + 0 * j 0 + Complex.I ≠ 0 := by rw [zero_mul, add_zero]; exact add_I_ne h0.le
  have hd : HasDerivAt (fun w => cay (ξ₀ + w * j w)) (2 * Complex.I / (ξ₀ + 0 * j 0 + Complex.I) ^ 2 * j 0) 0 :=
    HasDerivAt.comp (h₂ := cay) (h := fun w => ξ₀ + w * j w) (0 : ℂ) (hasDerivAt_cay hx) (hGd.const_add ξ₀)
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun w => w * j w) w ∧ 0 < (ξ₀ + w * j w).im := by
    filter_upwards [hGa.eventually_analyticAt, hpos] with w h1 h2 using ⟨h1.differentiableAt, h2⟩
  refine ⟨?_, ?_, hev⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with w hw
    exact ((hasDerivAt_cay (add_I_ne hw.2.le)).comp w (hw.1.hasDerivAt.const_add ξ₀)).differentiableAt
  · rw [hd.deriv]; exact mul_ne_zero (div_ne_zero (by simp) (pow_ne_zero 2 hx)) hj0

theorem inner_near {χ : ℂ → ℂ} (ha : AnalyticAt ℂ χ 0) (hd : deriv χ 0 ≠ 0) (r : ℝ) (hr : 0 < r) :
    χ '' (closure univ ∩ ball 0 r) ∈ 𝓝[closedBall 0 1] (χ 0) := by
  rw [closure_univ, univ_inter]
  refine mem_nhdsWithin_of_mem_nhds ?_
  rw [← map_nhds_near ha hd]; exact image_mem_map (ball_mem_nhds 0 hr)

set_option maxHeartbeats 1000000 in
theorem exists_plane {p : Par K} (hp : Surface.IsParam p) {ξ₀ : ℂ} (h0 : 0 < ξ₀.im) (hne : ∀ l, ξ₀ ≠ p.2.1 l) :
    ∃ c : LocalChart p, c.χ 0 = cay ξ₀ := by
  have hx : ∀ j ∈ (Finset.univ : Finset (Fin (K + 6 + 1))), ξ₀ ≠ p.1 j := by
    intro j _ h; rw [h, Complex.ofReal_im] at h0; exact lt_irrefl _ h0
  obtain ⟨j, hja, hj0, hj, -⟩ := flat_coordinate (sexticOn_analytic p hx)
    (by rw [add_zero]; exact sexticOn_ne p hp hx hne h0.le) (N := 6) (by norm_num)
  obtain ⟨ha, hd, hev⟩ := inner_map h0 hja hj0
  obtain ⟨r₁, hr₁, hinj⟩ := inj_near ha hd
  obtain ⟨r₀, hr₀, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hj.and hev).and ha.eventually_analyticAt)
  have hχ0 : cay (ξ₀ + 0 * j 0) = cay ξ₀ := by simp
  obtain ⟨c, hc, -⟩ := exists_chart_of (p := p) (κ := .plane) (χ := fun w => cay (ξ₀ + w * j w)) hr₀ hr₁
    (by
      refine ⟨isOpen_univ, convex_univ, isOpen_ball, convex_ball _ _, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun z hz => (hB z hz.2).2.continuousAt.continuousWithinAt
      · exact fun z hz => (hB z hz.2).2.differentiableAt.differentiableWithinAt
      · intro z hz
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hB z hz.2
        have h5 := disk_flat (sextic p) (Ξ := fun w => ξ₀ + w * j w) (h3.hasDerivAt.const_add ξ₀) h4
        rw [h5, sextic_eq]
        have h6 : j z ^ 6 ≠ 0 := pow_ne_zero 6 h1
        refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℂ) ^ 6 ≠ 0) h6) ?_
        push_cast at h2
        linear_combination h2
      · intro z hz; exact norm_cay_lt (hB z hz.2).1.2.2
      · intro z hz; rw [frontier_univ] at hz; exact absurd hz.1 (notMem_empty z))
    (hinj.mono inter_subset_right) ha.continuousAt.continuousWithinAt (fun r hr => inner_near ha hd r hr)
    (fun i h => by
      rw [hχ0] at h
      have := norm_cay_lt h0
      rw [h, norm_cay_real] at this; exact absurd this (lt_irrefl _))
    (fun l h => by
      rw [hχ0] at h
      exact absurd (cay_inj (add_I_ne h0.le) (add_I_ne (hp.pos l).le) h) (hne l))
  exact ⟨c, by rw [hc]; exact hχ0⟩

set_option maxHeartbeats 1000000 in
theorem exists_cone {p : Par K} (hp : Surface.IsParam p) (l : Fin (K + 1)) : ∃ c : LocalChart p, c.χ 0 = cay (p.2.1 l) := by
  set a := p.2.1 l with ha'
  have h0 : 0 < a.im := hp.pos l
  -- the sextic without the factor `ξ - a`
  set H : ℂ → ℂ := fun t => (p.2.2 : ℂ) ^ 6 * (∏ j, ((a + t - p.1 j) ^ 2)⁻¹) *
    ((a + t - conj a) * ∏ l' ∈ Finset.univ.erase l, (a + t - p.2.1 l') * (a + t - conj (p.2.1 l'))) with hH
  have hS : ∀ t, sextic p (a + t) = t * H t := by
    intro t
    unfold sextic
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [hH, ← ha']
    ring
  have hHa : AnalyticAt ℂ H 0 := by
    have ht : AnalyticAt ℂ (fun t : ℂ => a + t) 0 := analyticAt_const.add analyticAt_id
    refine (analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => ?_)).mul ((ht.sub analyticAt_const).mul
      (Finset.analyticAt_fun_prod _ fun l' _ => (ht.sub analyticAt_const).mul (ht.sub analyticAt_const)))
    refine ((ht.sub analyticAt_const).pow 2).inv ?_
    show (a + 0 - (p.1 j : ℂ)) ^ 2 ≠ 0
    rw [add_zero]
    refine pow_ne_zero 2 (sub_ne_zero.2 fun e => ?_)
    rw [e, Complex.ofReal_im] at h0; exact lt_irrefl _ h0
  have hconj : ∀ l', a ≠ conj (p.2.1 l') := by
    intro l' e
    have := congrArg Complex.im e
    rw [Complex.conj_im] at this
    linarith [hp.pos l']
  have hH0 : H 0 ≠ 0 := by
    have hc : (p.2.2 : ℂ) ≠ 0 := by exact_mod_cast hp.c.ne'
    simp only [hH, add_zero]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hc) (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 fun e => ?_))))
      (mul_ne_zero (sub_ne_zero.2 (hconj l)) (Finset.prod_ne_zero_iff.2 fun l' hl' => mul_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_ne_zero.2 (hconj l'))))
    · rw [e, Complex.ofReal_im] at h0; exact lt_irrefl _ h0
    · exact (Finset.mem_erase.1 hl').1 (hp.a.injective (congrArg Complex.im e)).symm
  obtain ⟨j, hja, hj0, hj, -⟩ := flat_coordinate hHa hH0 (N := 7) (by norm_num)
  obtain ⟨ha, hd, hev⟩ := inner_map h0 hja hj0
  obtain ⟨r₁, hr₁, hinj⟩ := inj_near ha hd
  obtain ⟨r₀, hr₀, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hj.and hev).and ha.eventually_analyticAt)
  have hχ0 : cay (a + 0 * j 0) = cay a := by simp
  obtain ⟨c, hc, -⟩ := exists_chart_of (p := p) (κ := .cone l) (χ := fun w => cay (a + w * j w)) hr₀ hr₁
    (by
      refine ⟨fun z hz => (hB z hz).2.differentiableAt.differentiableWithinAt, fun z hz => ?_, hχ0, hd, fun z hz => ?_⟩
      · rw [mem_ball_zero_iff]; exact norm_cay_lt (hB z hz).1.2.2
      · obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hB z hz
        have h5 := disk_flat (sextic p) (Ξ := fun w => a + w * j w) (h3.hasDerivAt.const_add a) h4
        rw [h5, hS]
        have h6 : j z ^ 6 ≠ 0 := pow_ne_zero 6 h1
        refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℂ) ^ 6 ≠ 0) h6) ?_
        push_cast at h2
        linear_combination z * h2)
    (hinj.mono inter_subset_right) ha.continuousAt.continuousWithinAt (fun r hr => inner_near ha hd r hr)
    (fun i h => by
      rw [hχ0] at h; exact absurd h.symm (cay_corner_ne_cone hp _ l))
    (fun l' h => by
      rw [hχ0] at h
      have := cay_inj (add_I_ne h0.le) (add_I_ne (hp.pos l').le) h
      rw [hp.a.injective (congrArg Complex.im this)])
  exact ⟨c, by rw [hc]; exact hχ0⟩

set_option maxHeartbeats 1000000 in
/-- a wall chart from the coordinate; `hflat` is the flat equation -/
theorem exists_half {p : Par K} {c₀ : ℂ} {x₀ : ℝ} (hc₀ : c₀ = 1 ∨ c₀ = -1 ∧ x₀ = 0) {j : ℂ → ℂ} (hj : AxisCoord j)
    (hflat : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → deriv (fun z => c₀ * cay (x₀ + z * j z)) z ^ 6 * diskR (sextic p) (c₀ * cay (x₀ + z * j z)) = 1)
    (hcorner : ∀ i, c₀ * cay x₀ ≠ cay (p.1 i)) (hcone : ∀ l, c₀ * cay x₀ ≠ cay (p.2.1 l)) : ∃ c : LocalChart p, c.χ 0 = c₀ * cay x₀ := by
  have hn : ‖c₀‖ = 1 := by rcases hc₀ with h | ⟨h, -⟩ <;> rw [h] <;> simp
  obtain ⟨r, hr, hinj, hdiff, hB, hnear⟩ := wall_map hn x₀ hj
  obtain ⟨r', hr', hB'⟩ := Metric.eventually_nhds_iff_ball.1 hflat
  have hχ0 : c₀ * cay (x₀ + 0 * j 0) = c₀ * cay x₀ := by simp
  have hcl : closure {z : ℂ | 0 < z.im} = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have s1 : ball (0 : ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have s2 : ball (0 : ℂ) (min r r') ⊆ ball 0 r' := ball_subset_ball (min_le_right _ _)
  obtain ⟨c, hc, -⟩ := exists_chart_of (p := p) (κ := .half) (χ := fun w => c₀ * cay (x₀ + w * j w)) (lt_min hr hr') hr
    (by
      refine ⟨⟨isOpen_lt continuous_const Complex.continuous_im, convex_halfSpace_im_gt 0, isOpen_ball, convex_ball _ _, ?_, ?_, ?_, ?_, ?_⟩,
        c₀, x₀, j, hc₀, hj, Eventually.of_forall fun _ => rfl⟩
      · exact hdiff.continuousOn.mono fun z hz => s1 hz.2
      · exact hdiff.mono fun z hz => s1 hz.2
      · exact fun z hz => hB' z (s2 hz.2) hz.1
      · exact fun z hz => ((hB z (s1 hz.2)).2.1 hz.1).2
      · intro z hz
        rw [Complex.frontier_setOfPred_lt_im] at hz
        exact (hB z (s1 hz.2)).2.2 hz.1)
    (hinj.mono inter_subset_right)
    ((hdiff.continuousOn.continuousAt (ball_mem_nhds 0 hr)).continuousWithinAt)
    (fun s hs => by
      have := hnear s hs
      rw [Kind.M, hcl]
      simpa using this)
    (fun i h => absurd (hχ0.symm.trans h) (hcorner i)) (fun l h => absurd (hχ0.symm.trans h) (hcone l))
  exact ⟨c, by rw [hc]; exact hχ0⟩

set_option maxHeartbeats 1000000 in
theorem exists_wall {p : Par K} (hp : Surface.IsParam p) {x₀ : ℝ} (hne : ∀ i, x₀ ≠ p.1 i) : ∃ c : LocalChart p, c.χ 0 = cay x₀ := by
  have hx : ∀ j ∈ (Finset.univ : Finset (Fin (K + 6 + 1))), (x₀ : ℂ) ≠ p.1 j := fun j _ h => hne j (by exact_mod_cast h)
  have hx' : ∀ l, (x₀ : ℂ) ≠ p.2.1 l := by
    intro l h
    have := congrArg Complex.im h
    rw [Complex.ofReal_im] at this; exact (hp.pos l).ne this
  obtain ⟨j, -, -, hj, hjr⟩ := flat_coordinate (sexticOn_analytic p hx)
    (by rw [add_zero]; exact sexticOn_ne p hp hx hx' (by simp)) (N := 6) (by norm_num)
  have hj' : AxisCoord j := by
    refine hjr (Eventually.of_forall fun x => ?_) ?_
    · obtain ⟨y, hy, -⟩ := sexticOn_real p hp Finset.univ (x₀ + x)
      push_cast at hy
      rw [hy, Complex.ofReal_im]
    · obtain ⟨y, hy, hy'⟩ := sexticOn_real p hp Finset.univ x₀
      rw [add_zero, hy, Complex.ofReal_re]
      exact hy' fun i _ => hne i
  obtain ⟨c, hc⟩ := exists_half (p := p) (c₀ := 1) (x₀ := x₀) (Or.inl rfl) hj' (by
      filter_upwards [hj, hj'.sign, hj'.analytic_mul.eventually_analyticAt] with z h1 h2 h3 hz
      have h4 : 0 < ((x₀ : ℂ) + z * j z).im := by simpa using h2.1.1 hz
      have h5 := disk_flat (sextic p) (Ξ := fun w => (x₀ : ℂ) + w * j w) (h3.differentiableAt.hasDerivAt.const_add (x₀ : ℂ)) h4
      simp only [one_mul]
      rw [h5, sextic_eq]
      have h6 : j z ^ 6 ≠ 0 := pow_ne_zero 6 h1.1
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℂ) ^ 6 ≠ 0) h6) ?_
      have h7 := h1.2
      push_cast at h7
      linear_combination h7)
    (fun i h => hne i (by
      rw [one_mul] at h
      exact_mod_cast cay_inj (add_I_ne (by simp)) (add_I_ne (by simp)) h))
    (fun l h => by rw [one_mul] at h; exact cay_corner_ne_cone hp _ l h)
  exact ⟨c, by rw [hc, one_mul]⟩

set_option maxHeartbeats 1000000 in
theorem exists_inf {p : Par K} (hp : Surface.IsParam p) : ∃ c : LocalChart p, c.χ 0 = 1 := by
  have h0 : 0 < p.2.2 ^ 6 := pow_pos hp.c 6
  obtain ⟨j, -, -, hj, hjr⟩ := flat_coordinate (sexticInf_analytic p)
    (by rw [sexticInf_zero]; exact_mod_cast h0.ne') (N := 6) (by norm_num)
  have hj' : AxisCoord j := by
    refine hjr (Eventually.of_forall fun x => sexticInf_real p x) ?_
    rw [sexticInf_zero, Complex.ofReal_re]; exact h0
  have e : (-1 : ℂ) * cay ((0 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_zero, cay_zero]; ring
  obtain ⟨c, hc⟩ := exists_half (p := p) (c₀ := -1) (x₀ := 0) (Or.inr ⟨rfl, rfl⟩) hj' (by
      filter_upwards [hj, hj'.sign, hj'.analytic_mul.eventually_analyticAt] with z h1 h2 h3 hz
      have h4 : 0 < (z * j z).im := h2.1.1 hz
      have hne : z * j z ≠ 0 := by intro h; rw [h] at h4; exact lt_irrefl _ h4
      have h5 := disk_flat_inf (sextic p) (U := fun w => w * j w) h3.differentiableAt.hasDerivAt h4
      simp only [neg_one_mul, Complex.ofReal_zero, zero_add]
      rw [h5, sexticInf_eq p hne]
      have h6 : j z ^ 6 ≠ 0 := pow_ne_zero 6 h1.1
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℂ) ^ 6 ≠ 0) h6) ?_
      have h7 := h1.2
      push_cast at h7
      linear_combination h7)
    (fun i h => cay_ne_one _ (h.symm.trans e)) (fun l h => cay_ne_one _ (h.symm.trans e))
  exact ⟨c, hc.trans e⟩

set_option maxHeartbeats 1000000 in
theorem exists_corner {p : Par K} (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) : ∃ c : LocalChart p, c.χ 0 = cay (p.1 i) := by
  set s : Finset (Fin (K + 6 + 1)) := Finset.univ.erase i with hs
  have hxr : ∀ j ∈ s, p.1 i ≠ p.1 j := fun j hj h => (Finset.mem_erase.1 hj).1 (hp.x.injective h).symm
  have hx : ∀ j ∈ s, (p.1 i : ℂ) ≠ p.1 j := fun j hj h => hxr j hj (by exact_mod_cast h)
  have hx' : ∀ l, (p.1 i : ℂ) ≠ p.2.1 l := by
    intro l h
    have := congrArg Complex.im h
    rw [Complex.ofReal_im] at this; exact (hp.pos l).ne this
  have hS : ∀ t, sextic p (p.1 i + t) = (t ^ 2)⁻¹ * sexticOn p s (p.1 i + t) := by
    intro t
    rw [sextic_eq]; unfold sexticOn
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left]
    ring
  obtain ⟨j, -, -, hj, hjr⟩ := flat_coordinate (sexticOn_analytic p hx)
    (by rw [add_zero]; exact sexticOn_ne p hp hx hx' (by simp)) (N := 4) (by norm_num)
  have hj' : AxisCoord j := by
    refine hjr (Eventually.of_forall fun x => ?_) ?_
    · obtain ⟨y, hy, -⟩ := sexticOn_real p hp s (p.1 i + x)
      push_cast at hy
      rw [hy, Complex.ofReal_im]
    · obtain ⟨y, hy, hy'⟩ := sexticOn_real p hp s (p.1 i)
      rw [add_zero, hy, Complex.ofReal_re]
      exact hy' hxr
  obtain ⟨r, hr, hinj, hdiff, hB, hnear⟩ := wall_map (c := 1) (by simp) (p.1 i) hj'
  simp only [one_mul] at hinj hdiff hB hnear
  obtain ⟨r', hr', hB'⟩ := Metric.eventually_nhds_iff_ball.1 hj
  -- the ball that `p32` maps into the good ball
  have hpc : ContinuousAt p32 0 := p32_continuousAt zero_mem_wedgeC
  have hpt : Tendsto p32 (𝓝 0) (𝓝 0) := by have := hpc.tendsto; rwa [p32_zero] at this
  obtain ⟨r₀, hr₀, hP⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.eventually (ball_mem_nhds (0 : ℂ) (lt_min hr hr')))
  have s1 : ∀ z ∈ ball (0 : ℂ) r₀, p32 z ∈ ball (0 : ℂ) r := fun z hz => ball_subset_ball (min_le_left _ _) (hP z hz)
  have s2 : ∀ z ∈ ball (0 : ℂ) r₀, p32 z ∈ ball (0 : ℂ) r' := fun z hz => ball_subset_ball (min_le_right _ _) (hP z hz)
  have hcl : closure wedgeM = wedgeC := closure_wedgeO
  have hχ0 : cay (p.1 i + p32 0 * j (p32 0)) = cay (p.1 i) := by rw [p32_zero]; simp
  have hcont : ∀ z ∈ wedgeC ∩ ball 0 r₀, ContinuousAt (fun z => cay (p.1 i + p32 z * j (p32 z))) z := by
    intro z hz
    have h1 : ContinuousAt (fun w => cay (p.1 i + w * j w)) (p32 z) := hdiff.continuousOn.continuousAt (isOpen_ball.mem_nhds (s1 z hz.2))
    exact ContinuousAt.comp (g := fun w => cay (p.1 i + w * j w)) (f := p32) h1 (p32_continuousAt hz.1)
  have hder : ∀ z ∈ wedgeO ∩ ball 0 r₀, ∃ d, HasDerivAt (fun z => (p.1 i : ℂ) + p32 z * j (p32 z)) (deriv (fun w => w * j w) (p32 z) * d) z ∧
      d ^ 6 = (3 / 2) ^ 6 * p32 z ^ 2 := by
    intro z hz
    obtain ⟨d, h1, h2⟩ := p32_hasDerivAt hz.1.1
    have h3 : HasDerivAt (fun w => w * j w) (deriv (fun w => w * j w) (p32 z)) (p32 z) := (hB _ (s1 z hz.2)).1.hasDerivAt
    exact ⟨d, (HasDerivAt.comp (h₂ := fun w => w * j w) (h := p32) z h3 h1).const_add _, h2⟩
  have him : ∀ z ∈ wedgeO ∩ ball 0 r₀, 0 < ((p.1 i : ℂ) + p32 z * j (p32 z)).im := by
    intro z hz
    have := ((hB _ (s1 z hz.2)).2.1 (p32_im_pos hz.1)).1
    simpa using this
  obtain ⟨c, hc, -⟩ := exists_chart_of (p := p) (κ := .wedge i) (χ := fun z => cay (p.1 i + p32 z * j (p32 z))) hr₀ hr₀
    (by
      refine ⟨⟨isOpen_wedgeO, convex_wedgeO, isOpen_ball, convex_ball _ _, ?_, ?_, ?_, ?_, ?_⟩, j, hj', Eventually.of_forall fun _ => rfl⟩
      · rw [hcl]; exact fun z hz => (hcont z hz).continuousWithinAt
      · intro z hz
        obtain ⟨d, h1, -⟩ := hder z hz
        exact ((hasDerivAt_cay (add_I_ne (him z hz).le)).comp z h1).differentiableAt.differentiableWithinAt
      · intro z hz
        obtain ⟨d, h1, h2⟩ := hder z hz
        have h5 := disk_flat (sextic p) h1 (him z hz)
        rw [h5, hS]
        obtain ⟨h6, h7⟩ := hB' _ (s2 z hz.2)
        have hw : p32 z ≠ 0 := by intro h; have := p32_im_pos hz.1; rw [h] at this; exact lt_irrefl _ this
        rw [mul_pow, h2, mul_pow, mul_inv]
        push_cast at h7
        have h8 : deriv (fun w => w * j w) (p32 z) ^ 6 * sexticOn p s (p.1 i + p32 z * j (p32 z)) = (2 / 3) ^ 6 * j (p32 z) ^ 2 := by
          refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℂ) ^ 6 ≠ 0) (pow_ne_zero 4 h6)) ?_
          linear_combination h7
        have h9 : p32 z ^ 2 * (p32 z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hw)
        have h10 : j (p32 z) ^ 2 * (j (p32 z) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 h6)
        linear_combination ((3 / 2) ^ 6 * (p32 z ^ 2 * (p32 z ^ 2)⁻¹) * (j (p32 z) ^ 2)⁻¹) * h8 +
          (j (p32 z) ^ 2 * (j (p32 z) ^ 2)⁻¹) * h9 + h10
      · exact fun z hz => ((hB _ (s1 z hz.2)).2.1 (p32_im_pos hz.1)).2
      · intro z hz
        have h1 : z ∈ wedgeC := by rw [← hcl]; exact frontier_subset_closure hz.1
        have h2 : z ∉ wedgeO := fun h => by
          have := hz.1.2; rw [wedgeM_eq, isOpen_wedgeO.interior_eq] at this; exact this h
        exact (hB _ (s1 z hz.2)).2.2 (p32_im_zero h1 h2))
    (by
      rw [Kind.M, hcl]
      intro z hz w hw h
      have h1 := hinj (s1 z hz.2) (s1 w hw.2) h
      rw [← p23_p32 hz.1, h1, p23_p32 hw.1])
    (by
      rw [Kind.M, hcl]
      exact (hcont 0 ⟨zero_mem_wedgeC, mem_ball_self hr₀⟩).continuousWithinAt)
    (fun ρ hρ => by
      rw [Kind.M, hcl]
      have h1 : 0 < ρ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
      have h2 := hnear _ h1
      simp only [hχ0]
      refine mem_of_superset h2 ?_
      rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      obtain ⟨h3, h4⟩ := p23_mem hw
      refine ⟨p23 w, ⟨h3, ?_⟩, by simp only [h4]⟩
      rw [mem_ball_zero_iff] at hw' ⊢
      by_contra hcon
      have h5 : ρ ^ (3 / 2 : ℝ) ≤ ‖p23 w‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hρ.le (not_lt.1 hcon) (by norm_num)
      rw [← norm_p32, h4] at h5
      linarith)
    (fun i' h => by
      rw [hχ0] at h
      have := cay_inj (add_I_ne (by simp)) (add_I_ne (by simp)) h
      rw [hp.x.injective (by exact_mod_cast this : p.1 i = p.1 i')])
    (fun l h => by rw [hχ0] at h; exact absurd h (cay_corner_ne_cone hp _ l))
  exact ⟨c, by rw [hc]; exact hχ0⟩

/-- around every point of the closed disk there is a chart -/
theorem chartStmt : ChartStmt := by
  intro K p hp q hq
  rw [mem_closedBall_zero_iff] at hq
  by_cases h1 : q = 1
  · rw [h1]; exact exists_inf hp
  obtain ⟨h2, h3⟩ := cay_cayInv h1
  set ξ := cayInv q with hξ
  rw [← h3] at hq ⊢
  have h4 := (norm_cay_sign h2).2.1.1 hq
  rcases h4.eq_or_lt with h5 | h5
  · have e : ξ = (ξ.re : ℂ) := Complex.ext (by simp) (by simpa using h5.symm)
    rw [e]
    by_cases h6 : ∃ i, ξ.re = p.1 i
    · obtain ⟨i, hi⟩ := h6
      rw [hi]; exact exists_corner hp i
    · push Not at h6
      exact exists_wall hp h6
  · by_cases h6 : ∃ l, ξ = p.2.1 l
    · obtain ⟨l, hl⟩ := h6
      rw [hl]; exact exists_cone hp l
    · push Not at h6
      exact exists_plane hp h5 h6

end RoundLean.Assembly
