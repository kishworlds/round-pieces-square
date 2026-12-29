/-
The closing relation between the steps and the wall lengths, the length `ℓ_1` of the wall through infinity, and its smoothness.
Here there are `M + 1` cone points and `M + 7` corners (`M + 1 = m - 6 ≥ 1`).
-/
import RoundLean.FlatSurface.StripPoints

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Surface

/-- `ℓ_1`: the length of the wall through infinity -/
noncomputable def wallInf {m M : ℕ} (p : Param (m + 1) M) : ℝ :=
  (∫ r in Ioi (p.1 (Fin.last m)), ‖fk p 0 r‖) + ∫ r in Iic (p.1 0), ‖fk p 0 r‖

/-- `J_0, …, J_M` in one list -/
noncomputable def stepN {m M : ℕ} (p : Param (m + 1) (M + 1)) : ℕ → ℂ
  | 0 => stepJ0 p
  | k + 1 => if h : k < M then stepJ ⟨k, h⟩ p else 0

/-- the vertices `x_m, a_1, …, a_{M+1}` of the broken line in one list -/
noncomputable def vert {m M : ℕ} (p : Param (m + 1) (M + 1)) : ℕ → ℂ
  | 0 => p.1 (Fin.last m)
  | k + 1 => if h : k < M + 1 then p.2.1 ⟨k, h⟩ else 0

section closing

variable {M : ℕ} {p : Param (M + 6 + 1) (M + 1)}

theorem vert_mem (hp : IsParam p) {k : ℕ} (hk : k ≤ M + 1) : vert p k ∈ stripT p k := by
  rcases k with _ | k
  · exact real_mem hp _
  · have h : k < M + 1 := by omega
    simp only [vert, dite_eq_left h]
    exact a_mem hp _ (.inr rfl)

theorem vert_mem' (hp : IsParam p) {k : ℕ} (hk : k ≤ M) : vert p (k + 1) ∈ stripT p k := by
  have h : k < M + 1 := by omega
  simp only [vert, dite_eq_left h]
  exact a_mem hp _ (.inl rfl)

theorem stepN_prim (hp : IsParam p) {k : ℕ} (hk : k ≤ M) {Φ : ℂ → ℂ} (h : Prim p k (fun z => fk p k z * 1) Φ) :
    stepN p k = Φ (vert p (k + 1)) - Φ (vert p k) := by
  rcases k with _ | k
  · have := stepJ0_prim hp (g := fun _ => 1) continuous_const h
    simp only [mul_one] at this
    simp only [stepN, vert, stepJ0, this, Nat.zero_lt_succ, dite_true]
    rfl
  · have h1 : k < M := by omega
    have h2 : k < M + 1 := by omega
    have h3 : k + 1 < M + 1 := by omega
    have := stepJ_prim hp ⟨k, h1⟩ (g := fun _ => 1) continuous_const h
    simp only [mul_one] at this
    simp only [stepN, vert, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, stepJ, this]
    rfl

/-- increments of a primitive of `f_k` between two points far away tend to 0 -/
theorem far_small (hp : IsParam p) {k : ℕ} {Φ : ℂ → ℂ} (h : Prim p k (fun z => fk p k z * 1) Φ) {z w : ℝ → ℂ}
    (hz : ∀ t, 0 ≤ t → z t ∈ stripT p k) (hw : ∀ t, 0 ≤ t → w t ∈ stripT p k) (ρ : ℝ)
    (hs : ∀ t, 0 ≤ t → ∀ y ∈ segment ℝ (z t) (w t), t / 2 - ρ ≤ ‖y‖) (hl : ∀ t, 0 ≤ t → ‖w t - z t‖ ≤ 2 * t + ρ) :
    Tendsto (fun t => Φ (w t) - Φ (z t)) atTop (𝓝 0) := by
  obtain ⟨R, C, hR, hC, hnode, hinf⟩ := fk_infinity (M := M + 1) hp
  have hlim : Tendsto (fun t : ℝ => 48 * C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (4 * ρ), eventually_ge_atTop (4 * R)] with t h1 h2
  have ht : 0 < t := by linarith
  have key : ‖Φ (w t) - Φ (z t)‖ ≤ 16 * C / t ^ 2 * ‖w t - z t‖ := by
    refine h.norm_sub_le (hz t ht.le) (hw t ht.le) fun y hy => ?_
    have h3 : t / 4 ≤ ‖y‖ := by linarith [hs t ht.le y hy]
    refine ⟨fun j hj => ?_, ?_⟩
    · have h4 := hnode (.inl j)
      have h5 : node (.inl j) p = y := hj.symm
      rw [h5] at h4
      linarith
    · rw [mul_one]
      refine ((hinf k y (by linarith)).1).trans ?_
      calc C / ‖y‖ ^ 2 ≤ C / (t / 4) ^ 2 := by gcongr
        _ = 16 * C / t ^ 2 := by field_simp; ring
  refine key.trans ?_
  calc 16 * C / t ^ 2 * ‖w t - z t‖ ≤ 16 * C / t ^ 2 * (3 * t) := by
        gcongr
        linarith [hl t ht.le]
    _ = 48 * C / t := by field_simp; ring

theorem seg_shift {b b' c y : ℂ} (hy : y ∈ segment ℝ (b + c) (b' + c)) : ‖c‖ - (‖b‖ + ‖b'‖) ≤ ‖y‖ := by
  obtain ⟨α, β, hα, hβ, h, rfl⟩ := hy
  have e : α • (b + c) + β • (b' + c) = c + (α • b + β • b') := by
    have : β = 1 - α := by linarith
    subst this
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]
  have h1 : ‖α • b + β • b'‖ ≤ ‖b‖ + ‖b'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    nlinarith [norm_nonneg b, norm_nonneg b']
  have h2 := norm_sub_norm_le c (-(α • b + β • b'))
  rw [norm_neg, sub_neg_eq_add] at h2
  linarith

theorem seg_top {b y : ℂ} {t σ : ℝ} (ht : 0 ≤ t) (hσ : |σ| = 1) (hy : y ∈ segment ℝ (b + σ * t) (b + t * Complex.I)) :
    t / 2 - ‖b‖ ≤ ‖y‖ := by
  obtain ⟨α, β, hα, hβ, h, rfl⟩ := hy
  have e : α • (b + σ * t) + β • (b + t * Complex.I) = b + ((α * (σ * t) : ℝ) + (β * t : ℝ) * Complex.I) := by
    have : β = 1 - α := by linarith
    subst this
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]
  set c : ℂ := (α * (σ * t) : ℝ) + (β * t : ℝ) * Complex.I with hc
  have h1 : |c.re| = α * t := by rw [hc]; simp [abs_mul, hσ, abs_of_nonneg hα, abs_of_nonneg ht]
  have h2 : |c.im| = β * t := by rw [hc]; simp [abs_mul, abs_of_nonneg hβ, abs_of_nonneg ht]
  have h3 := Complex.abs_re_le_norm c
  have h4 := Complex.abs_im_le_norm c
  have h5 : α * t + β * t = t := by rw [← add_mul, h, one_mul]
  have h6 := norm_sub_norm_le c (-b)
  rw [norm_neg, sub_neg_eq_add, add_comm c b] at h6
  linarith

/-- the increments to the right and to the left from the vertex number `k` -/
theorem step_lim (hp : IsParam p) {k : ℕ} (hk : k ≤ M) {Φ Φ' : ℂ → ℂ} (h : Prim p k (fun z => fk p k z * 1) Φ)
    (h' : Prim p (k + 1) (fun z => fk p (k + 1) z * 1) Φ') :
    Tendsto (fun t : ℝ => (Φ (vert p k + t) - Φ (vert p k)) - (Φ' (vert p (k + 1) + t) - Φ' (vert p (k + 1)))) atTop (𝓝 (stepN p k)) ∧
    Tendsto (fun t : ℝ => (Φ (vert p k - t) - Φ (vert p k)) - zeta⁻¹ * (Φ' (vert p (k + 1) - t) - Φ' (vert p (k + 1)))) atTop
      (𝓝 (stepN p k)) := by
  have hv : vert p (k + 1) = p.2.1 ⟨k, by omega⟩ := by simp only [vert, dite_eq_left (show k < M + 1 by omega)]
  have m1 := vert_mem hp (show k ≤ M + 1 by omega)
  have m2 := vert_mem' hp hk
  have hJ := stepN_prim hp hk h
  set b := vert p k
  set b' := vert p (k + 1)
  constructor
  · have h1 := far_small hp h (z := fun t => b' + t) (w := fun t => b + t) (fun t _ => mem_strip_of_im m2 (by simp))
      (fun t _ => mem_strip_of_im m1 (by simp)) (‖b‖ + ‖b'‖) (fun t ht y hy => by
        have := seg_shift hy
        rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
        linarith) (fun t ht => by
        rw [add_sub_add_right_eq_sub]
        linarith [norm_sub_le b b'])
    have h2 := h1.add_const (stepN p k)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h3 := line_right hp ⟨k, by omega⟩ (g := fun _ => 1) h h' ht
    rw [← hv] at h3
    rw [h3, hJ]; ring
  · have h1 := far_small hp h (z := fun t => b' - t) (w := fun t => b - t) (fun t _ => mem_strip_of_im m2 (by simp))
      (fun t _ => mem_strip_of_im m1 (by simp)) (‖b‖ + ‖b'‖) (fun t ht y hy => by
        rw [sub_eq_add_neg, sub_eq_add_neg] at hy
        have := seg_shift hy
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at this
        linarith) (fun t ht => by
        rw [sub_sub_sub_cancel_right]
        linarith [norm_sub_le b b'])
    have h2 := h1.add_const (stepN p k)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h3 := line_left hp ⟨k, by omega⟩ (g := fun _ => 1) h h' ht
    rw [← hv] at h3
    rw [h3, hJ, inv_mul_cancel_left₀ zeta_ne]; ring

theorem top_lim (hp : IsParam p) {Φ : ℂ → ℂ} (h : Prim p (M + 1) (fun z => fk p (M + 1) z * 1) Φ) :
    Tendsto (fun t : ℝ => Φ (vert p (M + 1) + t) - Φ (vert p (M + 1) - t)) atTop (𝓝 0) := by
  have m1 := vert_mem hp le_rfl
  set b := vert p (M + 1)
  have mt : ∀ t : ℝ, 0 ≤ t → b + t * Complex.I ∈ stripT p (M + 1) := by
    intro t ht
    have e : (b + t * Complex.I).im = b.im + t := by simp
    exact ⟨by rw [e]; linarith [m1.1], fun l => ⟨fun h => by rw [e]; linarith [(m1.2 l).1 h], fun h => absurd l.2 (by omega)⟩⟩
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * Complex.I‖ = t := fun t ht => by simp [abs_of_nonneg ht]
  have h1 := far_small hp h (z := fun t => b + (1 : ℝ) * t) (w := fun t => b + t * Complex.I)
    (fun t _ => mem_strip_of_im m1 (by simp)) mt ‖b‖ (fun t ht y hy => seg_top ht (by simp) hy) (fun t ht => by
      have e : b + t * Complex.I - (b + (1 : ℝ) * t) = t * Complex.I - t := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [hn t ht, Complex.norm_real, Real.norm_of_nonneg ht]
      linarith [norm_nonneg b])
  have h2 := far_small hp h (z := fun t => b + (-1 : ℝ) * t) (w := fun t => b + t * Complex.I)
    (fun t _ => mem_strip_of_im m1 (by simp)) mt ‖b‖ (fun t ht y hy => seg_top ht (by simp) hy) (fun t ht => by
      have e : b + t * Complex.I - (b + (-1 : ℝ) * t) = t * Complex.I - (-t) := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [hn t ht, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
      linarith [norm_nonneg b])
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  refine h3.congr fun t => ?_
  have e1 : b + ((1 : ℝ) : ℂ) * t = b + t := by push_cast; ring
  have e2 : b + ((-1 : ℝ) : ℂ) * t = b - t := by push_cast; ring
  rw [e1, e2]; ring

/-- the limit of the increments along the real axis -/
theorem axis_lim (hp : IsParam p) {Φ : ℂ → ℂ} (h : Prim p 0 (fun z => fk p 0 z * 1) Φ) :
    Tendsto (fun t : ℝ => (Φ (vert p 0 + t) - Φ (vert p 0)) - zeta ^ (M + 1) * (Φ (vert p 0 - t) - Φ (vert p 0))) atTop
      (𝓝 (∑ k ∈ Finset.range (M + 1), (1 - zeta ^ (M + 1 - k)) * stepN p k)) := by
  choose Ψ hΨ using fun k => exists_prim hp k (g := fun _ => 1) (differentiable_const _)
  -- by induction on the number of strips
  have key : ∀ k ≤ M + 1, Tendsto (fun t : ℝ => (Ψ 0 (vert p 0 + t) - Ψ 0 (vert p 0)) - (Ψ k (vert p k + t) - Ψ k (vert p k))) atTop
        (𝓝 (∑ i ∈ Finset.range k, stepN p i)) ∧
      Tendsto (fun t : ℝ => (Ψ 0 (vert p 0 - t) - Ψ 0 (vert p 0)) - zeta⁻¹ ^ k * (Ψ k (vert p k - t) - Ψ k (vert p k))) atTop
        (𝓝 (∑ i ∈ Finset.range k, zeta⁻¹ ^ i * stepN p i)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j1, j2⟩ := step_lim hp (show k ≤ M by omega) (hΨ k) (hΨ (k + 1))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨(i1.add j1).congr fun t => by ring, (i2.add (j2.const_mul (zeta⁻¹ ^ k))).congr fun t => by rw [pow_succ]; ring⟩
  obtain ⟨k1, k2⟩ := key (M + 1) le_rfl
  have k3 := top_lim hp (hΨ (M + 1))
  have hz : zeta ^ (M + 1) ≠ 0 := pow_ne_zero _ zeta_ne
  have h4 := (k1.sub (k2.const_mul (zeta ^ (M + 1)))).add k3
  have e : ∑ i ∈ Finset.range (M + 1), stepN p i - zeta ^ (M + 1) * ∑ i ∈ Finset.range (M + 1), zeta⁻¹ ^ i * stepN p i + 0 =
      ∑ k ∈ Finset.range (M + 1), (1 - zeta ^ (M + 1 - k)) * stepN p k := by
    rw [add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ M + 1 := (Finset.mem_range.1 hk).le
    rw [pow_sub₀ _ zeta_ne hk', inv_pow]; ring
  rw [e] at h4
  refine h4.congr fun t => ?_
  have m0 := vert_mem hp (Nat.zero_le (M + 1))
  have s1 := h.unique hp (hΨ 0) (mem_strip_of_im m0 (by simp) : vert p 0 + t ∈ stripT p 0) m0
  have s2 := h.unique hp (hΨ 0) (mem_strip_of_im m0 (by simp) : vert p 0 - t ∈ stripT p 0) m0
  have hzz : zeta ^ (M + 1) * zeta⁻¹ ^ (M + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ zeta_ne, one_pow]
  rw [s1, s2]
  linear_combination (Ψ (M + 1) (vert p (M + 1) - t) - Ψ (M + 1) (vert p (M + 1))) * hzz

theorem sum_steps {n : ℕ} (f : Fin (n + 1) → ℂ) : ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih fun j => f j.castSucc
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]
    simp

theorem zeta_pow_six : zeta ^ 6 = 1 := by
  rw [zeta_exp, ← Complex.exp_natCast_mul]
  have : ((6 : ℕ) : ℂ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

/-- **the closing relation**, together with the convergence of the integral `ℓ_1` -/
theorem closing (hp : IsParam p) :
    IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Ioi (p.1 (Fin.last (M + 6)))) ∧ IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Iic (p.1 0)) ∧
    (wallInf p : ℂ) + ∑ j : Fin (M + 6), zeta ^ ((j : ℕ) + 1) * wallLen j p =
      ∑ k ∈ Finset.range (M + 1), (1 - zeta ^ (M + 1 - k)) * stepN p k := by
  obtain ⟨Φ, hΦ⟩ := exists_prim hp 0 (g := fun _ => 1) (differentiable_const _)
  have hlim := axis_lim hp hΦ
  set xm := p.1 (Fin.last (M + 6)) with hxm
  set S := ∑ k ∈ Finset.range (M + 1), (1 - zeta ^ (M + 1 - k)) * stepN p k
  set W : ℂ := ∑ j : Fin (M + 6), zeta ^ ((j : ℕ) + 1) * wallLen j p with hW
  -- the three parts of the axis
  have hR : ∀ s, xm ≤ s → IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Ioc xm s) ∧
      Φ s - Φ xm = ((∫ r in xm..s, ‖fk p 0 r‖ : ℝ) : ℂ) := by
    intro s hs
    have h := real_increment hp hΦ hs (fun t ht j h => absurd (hp.x.monotone (Fin.le_last j)) (not_le.2 (h ▸ ht.1))) 0 (by
      intro t ht
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ => not_lt.2 ((hp.x.monotone (Fin.le_last j)).trans ht.1.le))
    simpa using h
  have hL : ∀ s, s ≤ p.1 0 → IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Ioc s (p.1 0)) ∧
      Φ (p.1 0) - Φ s = zeta⁻¹ ^ (M + 7) * ((∫ r in s..(p.1 0), ‖fk p 0 r‖ : ℝ) : ℂ) := by
    intro s hs
    refine real_increment hp hΦ hs (fun t ht j h => absurd (hp.x.monotone (Fin.zero_le j)) (not_le.2 (h ▸ ht.2))) (M + 7) ?_
    intro t ht
    rw [Finset.filter_true_of_mem fun j _ => ht.2.trans_le (hp.x.monotone (Fin.zero_le j)), Finset.card_univ, Fintype.card_fin]
  have hM : ∀ j : Fin (M + 6), Φ (p.1 j.succ) - Φ (p.1 j.castSucc) = zeta⁻¹ ^ (M + 6 - (j : ℕ)) * wallLen j p := fun j =>
    (real_increment hp hΦ (hp.x Fin.castSucc_lt_succ).le (fun t ht i => wall_no_corner hp.x j ht i) (M + 6 - j)
      fun t ht => card_wall hp.x j ht).2
  have hz1 : zeta ^ (M + 1) * zeta⁻¹ ^ (M + 7) = 1 := by
    rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ zeta_ne), show zeta ^ (M + 7) = zeta ^ (M + 1) * zeta ^ 6 from pow_add _ (M + 1) 6, zeta_pow_six, mul_one]
  have hz2 : ∀ j : Fin (M + 6), zeta ^ (M + 1) * zeta⁻¹ ^ (M + 6 - (j : ℕ)) = zeta ^ ((j : ℕ) + 1) := by
    intro j
    have hj := j.2
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ zeta_ne), ← pow_add, show (j : ℕ) + 1 + (M + 6 - j) = M + 1 + 6 by omega,
      show zeta ^ (M + 1 + 6) = zeta ^ (M + 1) * zeta ^ 6 from pow_add _ (M + 1) 6, zeta_pow_six, mul_one]
  have hmid : zeta ^ (M + 1) * (Φ xm - Φ (p.1 0)) = W := by
    rw [hxm, ← sum_steps fun j => Φ (p.1 j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM j, ← mul_assoc, hz2]
  -- the expression in the limit
  have hexp : ∀ t : ℝ, 0 ≤ t → xm - t ≤ p.1 0 → (Φ (vert p 0 + t) - Φ (vert p 0)) - zeta ^ (M + 1) * (Φ (vert p 0 - t) - Φ (vert p 0)) =
      ((∫ r in xm..(xm + t), ‖fk p 0 r‖ : ℝ) : ℂ) + ((∫ r in (xm - t)..(p.1 0), ‖fk p 0 r‖ : ℝ) : ℂ) + W := by
    intro t ht ht'
    have h1 := (hR (xm + t) (by linarith)).2
    have h2 := (hL (xm - t) ht').2
    have e0 : vert p 0 = xm := rfl
    have e1 : ((xm + t : ℝ) : ℂ) = xm + t := by push_cast; rfl
    have e2 : ((xm - t : ℝ) : ℂ) = xm - t := by push_cast; rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [e0, ← h1, ← hmid]
    linear_combination zeta ^ (M + 1) * h2 + ((∫ r in (xm - t)..(p.1 0), ‖fk p 0 r‖ : ℝ) : ℂ) * hz1
  have hlim2 : Tendsto (fun t : ℝ => (((∫ r in xm..(xm + t), ‖fk p 0 r‖) + ∫ r in (xm - t)..(p.1 0), ‖fk p 0 r‖ : ℝ) : ℂ)) atTop
      (𝓝 (S - W)) := by
    refine (hlim.sub_const W).congr' ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (xm - p.1 0)] with t h1 h2
    rw [hexp t h1 (by linarith), Complex.ofReal_add]
    ring
  have hlim3 := (Complex.continuous_re.tendsto _).comp hlim2
  simp only [Function.comp_def, Complex.ofReal_re] at hlim3
  have hbd : ∀ᶠ t : ℝ in atTop, (∫ r in xm..(xm + t), ‖fk p 0 r‖) + ∫ r in (xm - t)..(p.1 0), ‖fk p 0 r‖ ≤ (S - W).re + 1 :=
    (hlim3.eventually (gt_mem_nhds (lt_add_one _))).mono fun t h => h.le
  have hbig : ∀ᶠ t : ℝ in atTop, 0 ≤ t ∧ xm - t ≤ p.1 0 := by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (xm - p.1 0)] with t h1 h2 using ⟨h1, by linarith⟩
  have hb1 : Tendsto (fun t : ℝ => xm + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hb2 : Tendsto (fun t : ℝ => xm - t) atTop atBot := tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  have i1 : IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Ioi xm) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((S - W).re + 1) xm (b := fun t : ℝ => xm + t) (l := atTop) (fun t => ?_)
      hb1 ?_
    · rcases le_total 0 t with h | h
      · exact (hR _ (by linarith)).1
      · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty
    · filter_upwards [hbd, hbig] with t h1 h2
      simp only [norm_norm]
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun r : ℝ => ‖fk p 0 r‖) h2.2 fun r _ => norm_nonneg _
      linarith
  have i2 : IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) (Iic (p.1 0)) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded ((S - W).re + 1) (p.1 0) (a := fun t : ℝ => xm - t) (l := atTop) (fun t => ?_)
      hb2 ?_
    · rcases le_total (xm - t) (p.1 0) with h | h
      · exact (hL _ h).1
      · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty
    · filter_upwards [hbd, hbig] with t h1 h2
      simp only [norm_norm]
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun r : ℝ => ‖fk p 0 r‖) (by linarith [h2.1] : xm ≤ xm + t)
        fun r _ => norm_nonneg _
      linarith
  refine ⟨i1, i2, ?_⟩
  have h5 := (intervalIntegral_tendsto_integral_Ioi xm i1 hb1).add (intervalIntegral_tendsto_integral_Iic (p.1 0) i2 hb2)
  have h6 := tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp h5) hlim2
  have h7 : (wallInf p : ℂ) = S - W := h6
  rw [h7]; ring

end closing

/-! ### smoothness of `ℓ_1` -/

theorem stepN_contDiffOn (m M : ℕ) (k : ℕ) (n : ℕ∞) :
    ContDiffOn ℝ n (fun p : Param (m + 1) (M + 1) => stepN p k) {p | IsParam p} := by
  rcases k with _ | k
  · exact stepJ0_contDiffOn m M n
  · by_cases h : k < M
    · simp only [stepN, dite_eq_left h]
      exact stepJ_contDiffOn (m + 1) M ⟨k, h⟩ n
    · simp only [stepN, dite_eq_right h]
      exact contDiffOn_const

/-- `ℓ_1` is smooth in the parameters -/
theorem wallInf_contDiffOn (M : ℕ) (n : ℕ∞) :
    ContDiffOn ℝ n (fun p : Param (M + 6 + 1) (M + 1) => wallInf p) {p | IsParam p} := by
  have h : ContDiffOn ℝ n (fun p : Param (M + 6 + 1) (M + 1) => ((∑ k ∈ Finset.range (M + 1), (1 - zeta ^ (M + 1 - k)) * stepN p k) -
      ∑ j : Fin (M + 6), zeta ^ ((j : ℕ) + 1) * wallLen j p : ℂ).re) {p | IsParam p} := by
    refine Complex.reCLM.contDiff.comp_contDiffOn (ContDiffOn.sub ?_ ?_)
    · exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (stepN_contDiffOn _ _ k n)
    · exact ContDiffOn.sum fun j _ => contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (wallLen_contDiffOn _ _ j n))
  refine h.congr fun p hp => ?_
  have := (closing hp).2.2
  rw [← this, add_sub_cancel_right, Complex.ofReal_re]

end RoundLean.Surface
