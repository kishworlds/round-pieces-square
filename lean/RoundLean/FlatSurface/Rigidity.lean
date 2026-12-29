/-
The parameters are locally determined by the steps and the wall lengths, in terms of primitives: growth at infinity, Liouville's theorem,
and the end of the argument.
-/
import Mathlib.Analysis.Complex.Liouville
import RoundLean.FlatSurface.StripGluing

open Set Filter Topology ComplexConjugate Polynomial

namespace RoundLean.Surface

/-- integration along a ray of a derivative of the size `C / r^2` -/
theorem radial {Ψ ψ : ℂ → ℂ} {c z : ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hz : R ≤ ‖z - c‖)
    (hd : ∀ s ∈ Icc (R / ‖z - c‖) 1, HasDerivAt Ψ (ψ (c + s * (z - c))) (c + s * (z - c)))
    (hb : ∀ s ∈ Icc (R / ‖z - c‖) 1, ‖ψ (c + s * (z - c))‖ ≤ C / (s * ‖z - c‖) ^ 2) :
    ‖Ψ z - Ψ (c + (R / ‖z - c‖ : ℝ) * (z - c))‖ ≤ C / R := by
  set r := ‖z - c‖ with hr
  have hr0 : 0 < r := hR.trans_le hz
  set a := R / r with ha
  have ha0 : 0 < a := div_pos hR hr0
  have ha1 : a ≤ 1 := (div_le_one hr0).2 hz
  set f : ℝ → ℂ := fun s => Ψ (c + s * (z - c)) - Ψ (c + (a : ℝ) * (z - c)) with hf
  have hfd : ∀ s ∈ Icc a 1, HasDerivAt f (ψ (c + s * (z - c)) * (z - c)) s := by
    intro s hs
    have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => c + s * (z - c)) (z - c) s := by simpa using (hid.mul_const (z - c)).const_add c
    exact ((hd s hs).comp s h1).sub_const _
  have hBd : ∀ s ∈ Icc a 1, HasDerivAt (fun s : ℝ => C / r * (1 / a - s⁻¹)) (C / r * (s ^ 2)⁻¹) s := by
    intro s hs
    have h1 := (hasDerivAt_inv (ha0.trans_le hs.1).ne').const_sub (1 / a)
    simpa using h1.const_mul (C / r)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (f' := fun s => ψ (c + s * (z - c)) * (z - c))
    (B := fun s : ℝ => C / r * (1 / a - s⁻¹)) (B' := fun s => C / r * (s ^ 2)⁻¹) (a := a) (b := 1)
    (fun s hs => (hfd s hs).continuousAt.continuousWithinAt) (fun s hs => (hfd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hf]) (fun s hs => (hBd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hBd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun s hs => by
      have hs0 : 0 < s := ha0.trans_le hs.1
      rw [norm_mul, ← hr]
      calc _ ≤ C / (s * r) ^ 2 * r := by gcongr; exact hb s (Ico_subset_Icc_self hs)
        _ = _ := by field_simp) (right_mem_Icc.2 ha1)
  simp only [hf, Complex.ofReal_one, one_mul, add_sub_cancel, inv_one] at h
  refine h.trans ?_
  calc C / r * (1 / a - 1) ≤ C / r * (1 / a) := by gcongr; linarith
    _ = C / R := by rw [ha]; field_simp

section rigid

variable {M : ℕ} {p v : Param (M + 6) M} {W : ℂ[X]} {G : ℕ → ℂ → ℂ}

/-- the residue part of the derivative of `V = w + U` along `f_k` -/
noncomputable def resid (p v : Param (M + 6) M) (z : ℂ) : ℂ := (v.2.2 : ℂ) / p.2.2 - ∑ i, (expo i : ℂ) * (node i v / (z - node i p))

theorem ht_resid (hW : ∀ i, W.eval (node i p) = -node i v) {z : ℂ} (hz : z ∈ offNodes p) :
    ht p v W z = resid p v z - W.eval z * logD p z - W.derivative.eval z := by
  have h1 : ∀ i, (expo i : ℂ) * (quo W (node i p)).eval z = W.eval z * ((expo i : ℂ) / (z - node i p)) +
      (expo i : ℂ) * (node i v / (z - node i p)) := by
    intro i
    have h2 := quo_spec W (node i p) z
    rw [hW, sub_neg_eq_add] at h2
    have h3 : z - node i p ≠ 0 := sub_ne_zero.2 (hz i)
    rw [eq_div_of_mul_eq h3 (by rw [mul_comm]; exact h2.symm : (quo W (node i p)).eval z * (z - node i p) = W.eval z + node i v)]
    ring
  rw [ht_eq, resid, logD, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem psi_hasDerivAt (h : Glue p (ht p v W) G) (hW : ∀ i, W.eval (node i p) = -node i v) {k : ℕ} (hk : k ≤ M) {z : ℂ}
    (hz : z ∈ stripS p k) : HasDerivAt (fun z => W.eval z * fk p k z + G k z) (fk p k z * resid p v z) z := by
  refine (((W.hasDerivAt z).fun_mul (fk_hasDerivAt h.par hz)).fun_add ((h.prim k hk).interior hz)).congr_deriv ?_
  rw [ht_resid hW (strip_offNodes h.par hz)]
  ring

theorem resid_bound (p v : Param (M + 6) M) {R : ℝ} (hR : 1 ≤ R) (hnode : ∀ i, 2 * ‖node i p‖ ≤ R) :
    ∃ H, 0 ≤ H ∧ ∀ z, R ≤ ‖z‖ → ‖resid p v z‖ ≤ H := by
  refine ⟨‖(v.2.2 : ℂ) / p.2.2‖ + ∑ i, ‖(expo i : ℂ)‖ * (‖node i v‖ * 2), by positivity, fun z hz => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  have h1 : 1 / 2 ≤ ‖z - node i p‖ := by linarith [norm_sub_norm_le z (node i p), hnode i]
  rw [norm_mul, norm_div]
  gcongr
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (node i v)]

/-- growth at infinity, on one strip -/
theorem strip_growth (h : Glue p (ht p v W) G) (hW : ∀ i, W.eval (node i p) = -node i v) {k : ℕ} (hk : k ≤ M) :
    ∃ R C : ℝ, ∀ z ∈ stripS p k, R ≤ ‖z‖ → ‖W.eval z + G k z / fk p k z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨R, C, hR, hC, hnode, hinf⟩ := fk_infinity h.par
  obtain ⟨H, hH, hres⟩ := resid_bound p v hR hnode
  -- a node on the closed strip
  obtain ⟨i, hi⟩ : ∃ i, node i p ∈ stripT p k := by
    rcases k with _ | k
    · exact ⟨.inl ⟨0, by omega⟩, real_mem h.par _⟩
    · exact ⟨.inr (.inl ⟨k, by omega⟩), a_mem h.par _ (.inr rfl)⟩
  have hcR : 2 * ‖node i p‖ ≤ R := hnode i
  set c := node i p with hc
  set R₁ : ℝ := 2 * R with hR₁
  have hR₁0 : 0 < R₁ := by linarith
  obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall c R₁).inter_left (stripT_isClosed p k)).exists_bound_of_continuousOn
    (((h.prim k hk).cont).mono inter_subset_left)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall c R₁).exists_bound_of_continuousOn (f := fun z => W.eval z)
    W.differentiable.continuous.continuousOn
  set K : ℝ := B₂ * C + B₁ + 4 * C * H / R₁ with hK
  refine ⟨3 * R, K * C, fun z hz hzR => ?_⟩
  have hf0 : fk p k z ≠ 0 := fk_ne_zero h.par (strip_offNodes h.par hz)
  have hzc : R₁ ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c, norm_nonneg c]
  have hr0 : 0 < ‖z - c‖ := by linarith
  have hray : ∀ s ∈ Icc (R₁ / ‖z - c‖) 1, c + s * (z - c) ∈ stripS p k ∧ R₁ ≤ ‖(c + s * (z - c)) - c‖ ∧
      ‖(c + s * (z - c)) - c‖ = s * ‖z - c‖ := by
    intro s hs
    have hs0 : 0 < s := (div_pos hR₁0 hr0).trans_le hs.1
    have e1 : ‖(c + s * (z - c)) - c‖ = s * ‖z - c‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    refine ⟨?_, by rw [e1]; exact (div_le_iff₀ hr0).1 hs.1, e1⟩
    have h1 := strip_combo hi hz (t := 1 - s) (by linarith [hs.2]) (by linarith)
    convert h1 using 1
    push_cast; ring
  have hfar : ∀ y : ℂ, R₁ ≤ ‖y - c‖ → R ≤ ‖y‖ ∧ ‖y - c‖ ≤ 2 * ‖y‖ := by
    intro y hy
    have h1 := norm_sub_le y c
    exact ⟨by linarith, by linarith⟩
  have hrad := radial (Ψ := fun z => W.eval z * fk p k z + G k z) (ψ := fun z => fk p k z * resid p v z) (c := c) (z := z)
    (C := 4 * C * H) hR₁0 (by positivity) hzc (fun s hs => psi_hasDerivAt h hW hk (hray s hs).1) (fun s hs => by
      obtain ⟨-, h2, h3⟩ := hray s hs
      obtain ⟨h4, h5⟩ := hfar _ h2
      rw [← h3, norm_mul]
      have h6 := (hinf k _ h4).1
      have h7 := hres _ h4
      set y := c + s * (z - c)
      have hy0 : 0 < ‖y‖ := by linarith
      have hy1 : 0 < ‖y - c‖ := by linarith
      calc ‖fk p k y‖ * ‖resid p v y‖ ≤ C / ‖y‖ ^ 2 * H := by gcongr
        _ ≤ C / (‖y - c‖ / 2) ^ 2 * H := by
          gcongr
          linarith
        _ = 4 * C * H / ‖y - c‖ ^ 2 := by field_simp; ring)
  obtain ⟨h1, h2, h3⟩ := hray (R₁ / ‖z - c‖) (left_mem_Icc.2 ((div_le_one hr0).2 hzc))
  set y₀ := c + (R₁ / ‖z - c‖ : ℝ) * (z - c) with hy₀
  have h4 : ‖y₀ - c‖ = R₁ := by rw [h3]; field_simp
  have hyb : y₀ ∈ Metric.closedBall c R₁ := by rw [mem_closedBall_iff_norm, h4]
  have h5 : ‖fk p k y₀‖ ≤ C := by
    have h6 := (hfar _ h2).1
    refine ((hinf k _ h6).1).trans (div_le_self hC.le ?_)
    exact one_le_pow₀ (hR.trans h6)
  have h6 : ‖W.eval y₀ * fk p k y₀ + G k y₀‖ ≤ B₂ * C + B₁ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB₁ _ ⟨stripS_subset h1, hyb⟩))
    rw [norm_mul]
    exact mul_le_mul (hB₂ _ hyb) h5 (norm_nonneg _) ((norm_nonneg _).trans (hB₂ _ hyb))
  have h7 : ‖W.eval z * fk p k z + G k z‖ ≤ K := by
    have := norm_le_norm_add_norm_sub' (W.eval z * fk p k z + G k z) (W.eval y₀ * fk p k y₀ + G k y₀)
    linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans h7
  have h8 : W.eval z + G k z / fk p k z = (W.eval z * fk p k z + G k z) / fk p k z := by field_simp
  have hz0 : 0 < ‖z‖ := by linarith
  rw [h8, norm_div, div_le_iff₀ (norm_pos_iff.2 hf0)]
  have h9 := (hinf k z (by linarith)).2
  have h10 : 1 ≤ ‖z‖ ^ 2 * (C * ‖fk p k z‖) := by
    rw [div_le_iff₀ (by positivity)] at h9
    linarith
  calc _ ≤ K * 1 := by rw [mul_one]; exact h7
    _ ≤ K * (‖z‖ ^ 2 * (C * ‖fk p k z‖)) := by gcongr
    _ = _ := by ring

/-- an entire function that satisfies the differential equation on the strips vanishes at the nodes -/
theorem node_zero (h : Glue p (ht p v W) G) {U : ℂ → ℂ} (hU : Differentiable ℂ U)
    (hUG : ∀ k ≤ M, ∀ z ∈ stripS p k, U z = G k z / fk p k z) {i : Fin (M + 6) ⊕ Fin M ⊕ Fin M} {k : ℕ} (hk : k ≤ M)
    (hi : node i p ∈ stripT p k) : U (node i p) = 0 := by
  classical
  set N : ℂ → ℂ := fun z => (z - node i p) * (deriv U z - ht p v W z) +
    ((expo i : ℂ) + (z - node i p) * ∑ j ∈ Finset.univ.erase i, (expo j : ℂ) / (z - node j p)) * U z with hN
  have hNc : ContinuousAt N (node i p) := by
    have c1 : Continuous (deriv U) := (hU.contDiff (n := 1)).continuous_deriv le_rfl
    have c2 := (ht_differentiable p v W).continuous
    have c3 : ∀ j, Continuous fun z : ℂ => z - node j p := fun j => continuous_id.sub continuous_const
    have c4 : ∀ j ∈ Finset.univ.erase i, ContinuousAt (fun z => (expo j : ℂ) / (z - node j p)) (node i p) := fun j hj =>
      continuousAt_const.div (c3 j).continuousAt (sub_ne_zero.2 fun h' => (Finset.ne_of_mem_erase hj) (node_inj h.par h').symm)
    have c5 : ContinuousAt (fun z => ∑ j ∈ Finset.univ.erase i, (expo j : ℂ) / (z - node j p)) (node i p) := tendsto_finsetSum _ c4
    exact ((c3 i).mul (c1.sub c2)).continuousAt.add ((continuousAt_const.add ((c3 i).continuousAt.mul c5)).mul hU.continuous.continuousAt)
  have hN0 : ∀ z ∈ stripS p k, N z = 0 := by
    intro z hz
    have hd : HasDerivAt U (ht p v W z - logD p z * U z) z := by
      have h1 := h.quot_hasDerivAt hk hz
      rw [← hUG k hk z hz] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(stripS_isOpen p k).mem_nhds hz] with y hy using hUG k hk y hy
    have hne : z - node i p ≠ 0 := sub_ne_zero.2 (strip_offNodes h.par hz i)
    have hL : (z - node i p) * logD p z = (expo i : ℂ) + (z - node i p) * ∑ j ∈ Finset.univ.erase i, (expo j : ℂ) / (z - node j p) := by
      rw [logD, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, mul_div_cancel₀ _ hne]
    simp only [hN, hd.deriv, ← hL]
    ring
  have : (𝓝[stripS p k] (node i p)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (stripT_subset_closure h.par k hi)
  have h1 : N (node i p) = 0 := by
    refine tendsto_nhds_unique (hNc.mono_left (nhdsWithin_le_nhds (s := stripS p k))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hN0 z hz).symm
  simp only [hN, sub_self, zero_mul, zero_add, add_zero] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  rcases i with j | l | l <;> simp [expo]

/-- **the kernel is 0**, in terms of primitives -/
theorem Glue.rigid (h : Glue p (ht p v W) G) (hWc : W.map (starRingEnd ℂ) = W) (hW : ∀ i, W.eval (node i p) = -node i v)
    (h3 : ∀ j : Fin (M + 6), (j : ℕ) < 3 → v.1 j = 0) : v = 0 := by
  obtain ⟨U, hU, hUc, hUG⟩ := h.exists_entire
  set V : ℂ → ℂ := fun z => W.eval z + U z with hV
  have hVd : Differentiable ℂ V := W.differentiable.add hU
  -- growth on the open strips
  choose R C hRC using fun k : Fin (M + 1) => strip_growth h hW (Nat.lt_succ_iff.1 k.2)
  set R₀ : ℝ := ∑ k, |R k| with hR₀
  set C₀ : ℝ := ∑ k, |C k| with hC₀
  have up : ∀ z : ℂ, 0 < z.im → (∀ l, z.im ≠ (p.2.1 l).im) → R₀ ≤ ‖z‖ → ‖V z‖ ≤ C₀ * ‖z‖ ^ 2 := by
    intro z hz hl hzR
    obtain ⟨k, hk, hzk⟩ := exists_open_strip h.par hz hl
    have h1 : |R ⟨k, by omega⟩| ≤ R₀ := Finset.single_le_sum (f := fun k => |R k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 : |C ⟨k, by omega⟩| ≤ C₀ := Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _)
    have h4 := hRC ⟨k, by omega⟩ z hzk ((le_abs_self _).trans (h1.trans hzR))
    simp only [hV, hUG k hk z hzk]
    refine h4.trans ?_
    gcongr
    exact (le_abs_self _).trans h2
  have good : ∀ z : ℂ, z.im ≠ 0 → (∀ l, z.im ≠ (p.2.1 l).im) → (∀ l, z.im ≠ -(p.2.1 l).im) → R₀ ≤ ‖z‖ → ‖V z‖ ≤ C₀ * ‖z‖ ^ 2 := by
    intro z h0 h1 h2 hzR
    rcases lt_or_gt_of_ne h0 with hz | hz
    · have hc : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
      have hl : ∀ l, (conj z).im ≠ (p.2.1 l).im := fun l hl => h2 l (by rw [Complex.conj_im] at hl; linarith)
      have h4 := up (conj z) hc hl (by rwa [RCLike.norm_conj])
      obtain ⟨k, hk, hzk⟩ := exists_open_strip h.par hc hl
      have h5 : V z = conj (V (conj z)) := by
        have h6 := hUc _ (strip_offNodes h.par hzk)
        rw [Complex.conj_conj] at h6
        simp only [hV, map_add, h6, conj_eval, hWc, Complex.conj_conj]
      rwa [h5, RCLike.norm_conj, ← RCLike.norm_conj z]
    · exact up z hz h1 hzR
  have all : ∀ z : ℂ, R₀ + 1 ≤ ‖z‖ → ‖V z‖ ≤ C₀ * ‖z‖ ^ 2 := by
    intro z hzR
    have hcurve : Tendsto (fun ε : ℝ => z + ε * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun ε : ℝ => z + ε * Complex.I := by fun_prop
      have := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hne : ∀ b : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, (z + ε * Complex.I).im ≠ b := by
      intro b
      have him : ∀ ε : ℝ, (z + ε * Complex.I).im = z.im + ε := fun ε => by simp
      rcases le_or_gt (b - z.im) 0 with hb | hb
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) h'
        rw [him] at h'; linarith
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb)] with ε (hε : ε < b - z.im) h'
        rw [him] at h'; linarith
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖V (z + ε * Complex.I)‖ ≤ C₀ * ‖z + ε * Complex.I‖ ^ 2 := by
      have hbig : ∀ᶠ ε : ℝ in 𝓝[>] 0, R₀ < ‖z + ε * Complex.I‖ := hcurve.norm.eventually (lt_mem_nhds (by linarith))
      filter_upwards [hne 0, eventually_all.2 fun l => hne (p.2.1 l).im, eventually_all.2 fun l => hne (-(p.2.1 l).im), hbig] with ε a b c d
      exact good _ a b c d.le
    exact le_of_tendsto_of_tendsto ((hVd.continuous.tendsto z).comp hcurve).norm (tendsto_const_nhds.mul (hcurve.norm.pow 2)) hev
  -- Liouville
  obtain ⟨P, hPdeg, hP⟩ := hVd.exists_eq_polynomial_eval_of_isBigO_pow (n := 2) (by
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    filter_upwards [eventually_cobounded_le_norm (R₀ + 1)] with z hz
    rw [norm_pow]; exact all z hz)
  have hnode : ∀ i k, k ≤ M → node i p ∈ stripT p k → V (node i p) = -node i v := by
    intro i k hk hi
    simp only [hV, hW, node_zero h hU hUG hk hi, add_zero]
  have hcor : ∀ j, V (p.1 j) = -(v.1 j : ℂ) := fun j => hnode (.inl j) 0 (Nat.zero_le _) (real_mem h.par _)
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun j : Fin 3 => (p.1 ⟨j, by omega⟩ : ℂ)) ?_ ?_ (by
      rw [Fintype.card_fin]; omega)
    · intro a b hab
      have h1 := h.par.x.injective (Complex.ofReal_injective hab)
      exact Fin.ext (by simpa using h1)
    · intro j
      have h1 := hcor ⟨j, by omega⟩
      rw [h3 ⟨j, by omega⟩ j.2, hP] at h1
      simpa using h1
  have hV0 : ∀ z, V z = 0 := fun z => by rw [hP, hP0]; simp
  have hx : ∀ j, v.1 j = 0 := fun j => by
    have := hcor j
    rw [hV0] at this
    exact_mod_cast (neg_eq_zero.1 this.symm)
  have ha : ∀ l, v.2.1 l = 0 := fun l => by
    have := hnode (.inr (.inl l)) l l.2.le (a_mem h.par l (.inl rfl))
    rw [hV0] at this
    exact neg_eq_zero.1 this.symm
  have hnv : ∀ i, node i v = 0 := by
    rintro (j | l | l) <;> simp [node, hx, ha]
  have hc : v.2.2 = 0 := by
    obtain ⟨z, hz⟩ := stripS_nonempty h.par 0
    have h1 := psi_hasDerivAt h hW (Nat.zero_le M) hz
    have h2 : HasDerivAt (fun z => W.eval z * fk p 0 z + G 0 z) 0 z := by
      refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(stripS_isOpen p 0).mem_nhds hz] with y hy
      have h4 := hV0 y
      have h5 : fk p 0 y ≠ 0 := fk_ne_zero h.par (strip_offNodes h.par hy)
      simp only [hV, hUG 0 (Nat.zero_le M) y hy] at h4
      have h6 : W.eval y * fk p 0 y + G 0 y = (W.eval y + G 0 y / fk p 0 y) * fk p 0 y := by field_simp
      show W.eval y * fk p 0 y + G 0 y = 0
      rw [h6, h4, zero_mul]
    have h6 := h1.unique h2
    have h7 : resid p v z = 0 := (mul_eq_zero.1 h6).resolve_left (fk_ne_zero h.par (strip_offNodes h.par hz))
    simp only [resid, hnv, zero_div, mul_zero, Finset.sum_const_zero, sub_zero] at h7
    have h8 : (p.2.2 : ℂ) ≠ 0 := by exact_mod_cast h.par.c.ne'
    exact_mod_cast (div_eq_zero_iff.1 h7).resolve_right h8
  exact Prod.ext (funext hx) (Prod.ext (funext ha) hc)

end rigid

end RoundLean.Surface
