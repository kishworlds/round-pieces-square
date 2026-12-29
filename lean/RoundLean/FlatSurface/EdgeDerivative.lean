/-
The derivative of an edge integral in the parameters: `d/dε ∫_e f dz = ∫_e f h̃ dz`.
-/
import RoundLean.FlatSurface.EdgeIntegrals
import RoundLean.FlatSurface.Branches

open Set Filter Topology MeasureTheory

namespace RoundLean.Surface

section edge

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {u : Set E} {φ : ι → ℂ → ℂ} {α : ι → ℝ} {G : ι → Set ℂ} {ν : ι → E → ℂ} {s s' C : E → ℂ} {i₀ i₁ : ι}

/-- additional facts about an edge for the derivative at `p` in the direction `v`: logarithmic derivatives of the powers, nodes and scale
that are linear in the parameters -/
structure EdgeDir (φ : ι → ℂ → ℂ) (α : ι → ℝ) (G : ι → Set ℂ) (ν : ι → E → ℂ) (C : E → ℂ) (p v : E) : Prop where
  log : ∀ i, ∀ z ∈ G i, HasDerivAt (φ i) (φ i z * (α i / z)) z
  cone : ∀ i, ∀ t : ℝ, 0 < t → ∀ z ∈ G i, (t : ℂ) * z ∈ G i
  zero : ∀ i, (0 : ℂ) ∉ G i
  linν : ∀ i, ∀ ε : ℝ, ν i (p + ε • v) = ν i p + ε * ν i v
  linC : ∀ ε : ℝ, C (p + ε • v) = C p + ε * C v
  scale : C p ≠ 0

/-- the function `h̃` of the derivative formula -/
noncomputable def hTilde (α : ι → ℝ) (C : E → ℂ) (p v : E) (w : ℂ → ℂ) (q : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  C v / C p - ∑ i, (α i : ℂ) * q i z - deriv w z

variable {p v : E} {w : ℂ → ℂ} {q : ι → ℂ → ℂ}

theorem tendsto_wt_left {α β : ℝ} (hα : -1 < α) {y : ℝ → ℂ} {y' : ℂ} (hy : HasDerivAt y y' 0) (h0 : y 0 = 0) :
    Tendsto (fun t => wt α β t • y t) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (α + 1) * (1 - t) ^ β) (𝓝[>] 0) (𝓝 0) := by
    have a1 : ContinuousAt (fun t : ℝ => t ^ (α + 1) * (1 - t) ^ β) 0 :=
      (Real.continuousAt_rpow_const _ _ (.inr (by linarith))).mul
        (ContinuousAt.rpow_const (by fun_prop) (.inl (by norm_num)))
    have := a1.tendsto
    rw [Real.zero_rpow (by linarith : α + 1 ≠ 0), zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hy).mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))
  have h3 := h1.smul h2
  rw [zero_smul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_module, h0, sub_zero, sub_zero, wt, Real.rpow_add ht, Real.rpow_one, smul_smul]
  congr 1
  field_simp

theorem tendsto_wt_right {α β : ℝ} (hβ : -1 < β) {y : ℝ → ℂ} {y' : ℂ} (hy : HasDerivAt y y' 1) (h0 : y 1 = 0) :
    Tendsto (fun t => wt α β t • y t) (𝓝[<] 1) (𝓝 0) := by
  have hy2 : HasDerivAt (fun t : ℝ => y (1 - t)) (-y') 0 := by
    have h : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h' : HasDerivAt y y' (1 - 0) := by simpa using hy
    have h2 := HasDerivAt.scomp (0 : ℝ) h' h
    rw [neg_one_smul] at h2
    exact h2
  have h1 := tendsto_wt_left (β := α) hβ hy2 (by simpa using h0)
  have h2 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1) using sub_pos.2 ht
  refine (h1.comp h2).congr fun t => ?_
  simp only [Function.comp_apply, wt, sub_sub_cancel, mul_comm]

set_option maxHeartbeats 2000000 in
/-- **The derivative of an edge integral**, for one edge.  `w` is any entire function with `w = - ν̇_i` at the node `ν_i`; `q i` is the quotient
`(w + ν̇_i) / (z - ν_i)`. -/
theorem Edge.hasDerivAt (h : Edge u φ α G ν s s' C i₀ i₁) (hu : IsOpen u) (hp : p ∈ u) (hd : EdgeDir φ α G ν C p v)
    (hw : Differentiable ℂ w) (hq : ∀ i, Continuous (q i)) (hwq : ∀ i z, w z + ν i v = (z - ν i p) * q i z) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..1, integrand φ ν s s' C (p + ε • v) t)
      (∫ t in (0 : ℝ)..1, integrand φ ν s s' C p t * hTilde α C p v w q (s p + t * (s' p - s p))) 0 := by
  -- the ends move linearly
  have ls : ∀ ε : ℝ, s (p + ε • v) = s p + ε * s v := fun ε => by simp only [← h.start]; exact hd.linν _ ε
  have ls' : ∀ ε : ℝ, s' (p + ε • v) = s' p + ε * s' v := fun ε => by simp only [← h.stop]; exact hd.linν _ ε
  set Δ : ℂ := s' p - s p with hΔ
  set Δ' : ℂ := s' v - s v with hΔ'
  set z : ℝ → ℂ := fun t => s p + t * Δ with hz
  set ω : ℝ → ℂ := fun t => s v + t * Δ' with hω
  have hzc : Continuous z := by
    rw [hz]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hωc : Continuous ω := by
    rw [hω]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hΔ0 : Δ ≠ 0 := fun h0 => hd.zero i₀ (h0 ▸ h.dir₀ p hp)
  -- all factors are in the good sets along the open edge
  have hG : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, z t - ν i p ∈ G i := by
    intro t ht i
    by_cases h0 : i = i₀
    · subst h0
      have := hd.cone i t ht.1 _ (h.dir₀ p hp)
      convert this using 1
      rw [hz, h.start]; ring
    · by_cases h1 : i = i₁
      · subst h1
        have := hd.cone i (1 - t) (sub_pos.2 ht.2) _ (h.dir₁ p hp)
        convert this using 1
        rw [hz, h.stop, hΔ]; push_cast; ring
      · exact h.other i h0 h1 p hp t (Ioo_subset_Icc_self ht)
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, z t - ν i p ≠ 0 := fun t ht i h0 => hd.zero i (h0 ▸ hG t ht i)
  -- the bracket
  set B : ℝ → ℂ := fun t => C v / C p + (∑ i, (α i : ℂ) * if i = i₀ ∨ i = i₁ then Δ' / Δ else (ω t - ν i v) / (z t - ν i p)) + Δ' / Δ
    with hB
  have hBc : ContinuousOn B (Icc 0 1) := by
    refine ((continuousOn_const.add (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_)).add continuousOn_const)
    by_cases h0 : i = i₀ ∨ i = i₁
    · simp only [ite_eq_left h0]; exact continuousOn_const
    · simp only [ite_eq_right h0]
      push Not at h0
      refine ContinuousOn.div (hωc.sub continuous_const).continuousOn (hzc.sub continuous_const).continuousOn fun t ht h2 => ?_
      exact hd.zero i (h2 ▸ h.other i h0.1 h0.2 p hp t ht)
  have hBe : ∀ t ∈ Ioo (0 : ℝ) 1, B t = C v / C p + (∑ i, (α i : ℂ) * ((ω t - ν i v) / (z t - ν i p))) + Δ' / Δ := by
    intro t ht
    simp only [hB]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : i = i₀ ∨ i = i₁
    · rw [ite_eq_left h0]
      congr 1
      have h3 := hne t ht i
      rw [div_eq_div_iff hΔ0 h3]
      rcases h0 with h0 | h0
      · subst h0; simp only [hz, hω, h.start]; ring
      · subst h0; simp only [hz, hω, h.stop, hΔ, hΔ']; ring
    · rw [ite_eq_right h0]
  -- the derivative of the integrand in the direction `v`
  have hD : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun ε : ℝ => integrand φ ν s s' C (p + ε • v) t) (integrand φ ν s s' C p t * B t) 0 := by
    intro t ht
    have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have e1 : ∀ i, HasDerivAt (fun ε : ℝ => φ i (s (p + ε • v) + t * (s' (p + ε • v) - s (p + ε • v)) - ν i (p + ε • v)))
        (φ i (z t - ν i p) * ((α i : ℂ) * ((ω t - ν i v) / (z t - ν i p)))) 0 := by
      intro i
      have hy : HasDerivAt (fun ε : ℝ => s (p + ε • v) + t * (s' (p + ε • v) - s (p + ε • v)) - ν i (p + ε • v)) (ω t - ν i v) 0 := by
        have e : (fun ε : ℝ => s (p + ε • v) + t * (s' (p + ε • v) - s (p + ε • v)) - ν i (p + ε • v)) =
            fun ε : ℝ => (z t - ν i p) + (ε : ℂ) * (ω t - ν i v) := by
          funext ε
          rw [ls, ls', hd.linν]
          simp only [hz, hω, hΔ, hΔ']; ring
        rw [e]
        simpa using (hid.mul_const (ω t - ν i v)).const_add (z t - ν i p)
      have hφ := hd.log i _ (hG t ht i)
      have hv0 : s (p + (0 : ℝ) • v) + t * (s' (p + (0 : ℝ) • v) - s (p + (0 : ℝ) • v)) - ν i (p + (0 : ℝ) • v) = z t - ν i p := by
        rw [zero_smul, add_zero]
      rw [← hv0] at hφ
      refine (hφ.comp (0 : ℝ) hy).congr_deriv ?_
      rw [hv0]; ring
    have e2 := prod_hasDerivAt (𝕜 := ℝ) Finset.univ (g := fun i ε => φ i (s (p + ε • v) + t * (s' (p + ε • v) - s (p + ε • v)) - ν i (p + ε • v)))
      (l := fun i => (α i : ℂ) * ((ω t - ν i v) / (z t - ν i p))) (z := 0) fun i _ => by
        have := e1 i
        convert this using 2
        rw [zero_smul, add_zero]
    have e3 : HasDerivAt (fun ε : ℝ => C (p + ε • v)) (C v) 0 := by
      have e : (fun ε : ℝ => C (p + ε • v)) = fun ε : ℝ => C p + (ε : ℂ) * C v := funext hd.linC
      rw [e]; simpa using (hid.mul_const (C v)).const_add (C p)
    have e4 : HasDerivAt (fun ε : ℝ => s' (p + ε • v) - s (p + ε • v)) Δ' 0 := by
      have e : (fun ε : ℝ => s' (p + ε • v) - s (p + ε • v)) = fun ε : ℝ => Δ + (ε : ℂ) * Δ' := by
        funext ε; rw [ls, ls', hΔ, hΔ']; ring
      rw [e]; simpa using (hid.mul_const Δ').const_add Δ
    refine ((e3.fun_mul e2).fun_mul e4).congr_deriv ?_
    rw [hBe t ht]
    simp only [zero_smul, add_zero, integrand]
    have hC := hd.scale
    field_simp
    ring
  have hae : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have hint : IntervalIntegrable (fun t => integrand φ ν s s' C p t * B t) volume 0 1 :=
    (h.integrable hp).mul_continuousOn (by rwa [uIcc_of_le zero_le_one])
  -- step 1: differentiate under the integral
  have step1 : HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..1, integrand φ ν s s' C (p + ε • v) t)
      (∫ t in (0 : ℝ)..1, integrand φ ν s s' C p t * B t) 0 := by
    have hline : ContDiff ℝ 1 fun ε : ℝ => p + ε • v := by fun_prop
    have hu' : {ε : ℝ | p + ε • v ∈ u} ∈ 𝓝 (0 : ℝ) := hline.continuous.continuousAt.preimage_mem_nhds
      (by simpa using hu.mem_nhds hp)
    have hH : ContDiffOn ℝ 1 (fun (ε : ℝ) (t : ℝ) => core φ ν s s' C i₀ i₁ (p + ε • v) t).uncurry
        ({ε : ℝ | p + ε • v ∈ u} ×ˢ Icc 0 1) := by
      refine (h.core_contDiffOn 1).comp (f := fun x : ℝ × ℝ => (p + x.1 • v, x.2)) (by fun_prop) fun x hx => ⟨hx.1, hx.2⟩
    have h1 := weighted_hasFDerivAt h.exp₀ h.exp₁ hu' hH
    have h2 : (fun ε : ℝ => ∫ t in (0 : ℝ)..1, wt (α i₀) (α i₁) t • core φ ν s s' C i₀ i₁ (p + ε • v) t) =
        fun ε : ℝ => ∫ t in (0 : ℝ)..1, integrand φ ν s s' C (p + ε • v) t := by
      funext ε
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact (h.factor _ ht).symm
    rw [h2] at h1
    set L : ℂ →L[ℝ] (ℝ →L[ℝ] ℂ) := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ) : ℂ →L[ℝ] (ℝ →L[ℝ] ℂ)) with hL
    have h3 : ∫ t in (0 : ℝ)..1, wt (α i₀) (α i₁) t • fderiv ℝ (fun ε : ℝ => core φ ν s s' C i₀ i₁ (p + ε • v) t) 0 =
        L (∫ t in (0 : ℝ)..1, integrand φ ν s s' C p t * B t) := by
      rw [← L.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with t ht1 ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      have hdiff : DifferentiableAt ℝ (fun ε : ℝ => core φ ν s s' C i₀ i₁ (p + ε • v) t) 0 := by
        have h4 : ContDiffOn ℝ 1 (fun ε : ℝ => core φ ν s s' C i₀ i₁ (p + ε • v) t) {ε : ℝ | p + ε • v ∈ u} :=
          hH.comp (f := fun ε : ℝ => (ε, t)) (by fun_prop) fun ε hε => ⟨hε, Ioc_subset_Icc_self ht⟩
        exact (h4.contDiffAt hu').differentiableAt one_ne_zero
      have h5 := (hdiff.hasDerivAt.const_smul (wt (α i₀) (α i₁) t))
      have h6 : HasDerivAt (fun ε : ℝ => integrand φ ν s s' C (p + ε • v) t)
          (wt (α i₀) (α i₁) t • deriv (fun ε : ℝ => core φ ν s s' C i₀ i₁ (p + ε • v) t) 0) 0 := by
        refine h5.congr_of_eventuallyEq (.of_forall fun ε => ?_)
        exact h.factor _ (Ioc_subset_Icc_self ht)
      have h7 := h6.unique (hD t ht')
      ext
      simp only [hL, ← h7]
      simp
    rw [h3] at h1
    simpa [hL] using h1.hasDerivAt
  refine step1.congr_deriv ?_
  -- step 2: the difference is an exact derivative
  set y : ℝ → ℂ := fun t => ω t + w (z t) with hy
  have hzd : ∀ t : ℝ, HasDerivAt z Δ t := by
    intro t
    have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [hz] using (hid.mul_const Δ).const_add (s p)
  have hyd : ∀ t : ℝ, HasDerivAt y (Δ' + deriv w (z t) * Δ) t := by
    intro t
    have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt ω Δ' t := by simpa [hω] using (hid.mul_const Δ').const_add (s v)
    exact h1.add ((hw (z t)).hasDerivAt.comp t (hzd t))
  have hK : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => integrand φ ν s s' C p t * y t)
      (Δ * (integrand φ ν s s' C p t * B t - integrand φ ν s s' C p t * hTilde α C p v w q (z t))) t := by
    intro t ht
    have e1 := prod_hasDerivAt (𝕜 := ℝ) Finset.univ (g := fun i t => φ i (z t - ν i p))
      (l := fun i => (α i : ℂ) * (Δ / (z t - ν i p))) (z := t) fun i _ => by
        refine ((hd.log i _ (hG t ht i)).comp t ((hzd t).sub_const (ν i p))).congr_deriv ?_
        ring
    refine (((e1.const_mul (C p)).mul_const Δ).fun_mul (hyd t)).congr_deriv ?_
    have e2 : ∑ i, (α i : ℂ) * ((ω t - ν i v) / (z t - ν i p)) + ∑ i, (α i : ℂ) * q i (z t) =
        (∑ i, (α i : ℂ) * (Δ / (z t - ν i p))) * (y t / Δ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := hne t ht i
      have h4 : q i (z t) = (w (z t) + ν i v) / (z t - ν i p) := by rw [hwq, mul_div_cancel_left₀ _ h3]
      rw [h4]
      field_simp
      simp only [hy]; ring
    rw [hBe t ht, hTilde]
    have e3 : (∑ i, (α i : ℂ) * (Δ / (z t - ν i p))) * y t =
        Δ * (∑ i, (α i : ℂ) * ((ω t - ν i v) / (z t - ν i p)) + ∑ i, (α i : ℂ) * q i (z t)) := by
      have e6 : Δ * (y t / Δ) = y t := by field_simp
      rw [e2]
      linear_combination -(∑ i, (α i : ℂ) * (Δ / (z t - ν i p))) * e6
    simp only [integrand, ← hΔ]
    have e4 : ∀ i, s p + t * Δ - ν i p = z t - ν i p := fun i => rfl
    simp only [e4]
    set P := ∏ i, φ i (z t - ν i p)
    have e5 : Δ * (Δ' / Δ) = Δ' := by field_simp
    linear_combination (C p * P * Δ) * e3 - (C p * P * Δ) * e5
  have hhc : Continuous (hTilde α C p v w q) := by
    have hw' : Continuous (deriv w) := (hw.contDiff (n := 1)).continuous_deriv le_rfl
    unfold hTilde
    exact (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (hq i))).sub hw'
  have hint2 : IntervalIntegrable (fun t => integrand φ ν s s' C p t * hTilde α C p v w q (z t)) volume 0 1 :=
    (h.integrable hp).mul_continuousOn (hhc.comp hzc).continuousOn
  have hcore : ContinuousOn (core φ ν s s' C i₀ i₁ p) (Icc 0 1) :=
    (h.core_contDiffOn 0).continuousOn.comp (f := fun t : ℝ => (p, t)) (by fun_prop) fun t ht => ⟨hp, ht⟩
  have hlim : ∀ l : Filter ℝ, l ≤ 𝓝[Icc 0 1] 0 ∨ l ≤ 𝓝[Icc 0 1] 1 → Tendsto (fun t => wt (α i₀) (α i₁) t • y t) l (𝓝 0) →
      Tendsto (fun t => integrand φ ν s s' C p t * y t) l (𝓝 0) := by
    intro l hl h1
    have hmem : ∀ᶠ t in l, t ∈ Icc (0 : ℝ) 1 := by
      rcases hl with hl | hl <;> exact hl self_mem_nhdsWithin
    obtain ⟨c, hc⟩ : ∃ c, Tendsto (core φ ν s s' C i₀ i₁ p) l (𝓝 c) := by
      rcases hl with hl | hl
      · exact ⟨_, (hcore 0 (by simp)).mono_left hl⟩
      · exact ⟨_, (hcore 1 (by simp)).mono_left hl⟩
    have h2 := hc.mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hmem] with t ht
    rw [h.factor p ht]
    simp only [Complex.real_smul]; ring
  have hy0 : y 0 = 0 := by
    have := hwq i₀ (s p)
    rw [h.start, h.start, sub_self, zero_mul] at this
    simp only [hy, hω, hz, Complex.ofReal_zero, zero_mul, add_zero]
    rw [add_comm]; exact this
  have hy1 : y 1 = 0 := by
    have := hwq i₁ (s' p)
    rw [h.stop, h.stop, sub_self, zero_mul] at this
    simp only [hy, hω, hz, Complex.ofReal_one, one_mul, hΔ, hΔ', add_sub_cancel]
    rw [add_comm]; exact this
  have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hK ((hint.sub hint2).const_mul Δ)
    (hlim _ (.inl (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)))
      (tendsto_wt_left h.exp₀ (hyd 0) hy0))
    (hlim _ (.inr (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)))
      (tendsto_wt_right h.exp₁ (hyd 1) hy1))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint hint2, sub_zero] at h8
  exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left hΔ0)

end edge

end RoundLean.Surface
