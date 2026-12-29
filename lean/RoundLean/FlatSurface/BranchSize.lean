/-
The size of `f_k`: `|z|^{-2}` at infinity, an integrable bound near the real axis, and `1/f_k` near a node.
-/
import RoundLean.FlatSurface.Branches

open Set Filter Topology ComplexConjugate

namespace RoundLean.Surface

variable {m M : ℕ}

/-! ### infinity -/

theorem rpow_compare {x y α : ℝ} (hx : 0 < x) (h1 : x / 2 ≤ y) (h2 : y ≤ 2 * x) (hα : |α| ≤ 1) :
    y ^ α ≤ 2 * x ^ α ∧ x ^ α ≤ 2 * y ^ α := by
  have hy : 0 < y := by linarith
  have key : ∀ {x y β : ℝ}, 0 < x → 0 < y → y ≤ 2 * x → 0 ≤ β → β ≤ 1 → y ^ β ≤ 2 * x ^ β := by
    intro x y β hx hy h h0 h1
    calc y ^ β ≤ (2 * x) ^ β := Real.rpow_le_rpow hy.le h h0
      _ = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx.le
      _ ≤ 2 ^ (1 : ℝ) * x ^ β := by
        gcongr
        norm_num
      _ = 2 * x ^ β := by rw [Real.rpow_one]
  have h1' : x ≤ 2 * y := by linarith
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h] at hα
    exact ⟨key hx hy h2 h hα, key hy hx h1' h hα⟩
  · rw [abs_of_nonpos h] at hα
    have a1 := key hx hy h2 (neg_nonneg.2 h) hα
    have a2 := key hy hx h1' (neg_nonneg.2 h) hα
    rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le] at a1 a2
    have px := Real.rpow_pos_of_pos hx α
    have py := Real.rpow_pos_of_pos hy α
    constructor
    · rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ px py] at a2
      linarith
    · rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ py px] at a1
      linarith

theorem expo_abs (i : Fin m ⊕ Fin M ⊕ Fin M) : |expo i| ≤ 1 := by
  rcases i with j | l | l <;> simp only [expo] <;> rw [abs_le] <;> constructor <;> norm_num

theorem expo_sum (M : ℕ) : ∑ i : Fin (M + 6) ⊕ Fin M ⊕ Fin M, expo i = -2 := by
  rw [Fintype.sum_sum_type]
  simp only [expo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum, nsmul_eq_mul]
  push_cast; ring

/-- `|f_k(z)|` is of the size `|z|^{-2}` at infinity.  Here the number of corners is `M + 6`. -/
theorem fk_infinity {p : Param (M + 6) M} (hp : IsParam p) : ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ (∀ i, 2 * ‖node i p‖ ≤ R) ∧
    ∀ k z, R ≤ ‖z‖ → ‖fk p k z‖ ≤ C / ‖z‖ ^ 2 ∧ 1 / ‖z‖ ^ 2 ≤ C * ‖fk p k z‖ := by
  set R : ℝ := 1 + ∑ i, 2 * ‖node i p‖ with hR
  have hRi : ∀ i, 2 * ‖node i p‖ ≤ R := by
    intro i
    have : 2 * ‖node i p‖ ≤ ∑ i, 2 * ‖node i p‖ :=
      Finset.single_le_sum (f := fun i => 2 * ‖node i p‖) (fun i _ => by positivity) (Finset.mem_univ i)
    linarith
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ i, 2 * ‖node i p‖ := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hc := hp.c
  set K : ℝ := ∏ _i : Fin (M + 6) ⊕ Fin M ⊕ Fin M, (2 : ℝ) with hK
  have hK0 : 0 < K := Finset.prod_pos fun _ _ => by norm_num
  refine ⟨R, p.2.2 * K + K / p.2.2, hR1, by positivity, hRi, fun k z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hcmp : ∀ i, ‖z - node i p‖ ^ expo i ≤ 2 * ‖z‖ ^ expo i ∧ ‖z‖ ^ expo i ≤ 2 * ‖z - node i p‖ ^ expo i := by
    intro i
    refine rpow_compare hz0 ?_ ?_ (expo_abs i)
    · linarith [norm_sub_norm_le z (node i p), hRi i]
    · linarith [norm_sub_le z (node i p), hRi i]
  have hs : ∏ i : Fin (M + 6) ⊕ Fin M ⊕ Fin M, ‖z‖ ^ expo i = 1 / ‖z‖ ^ 2 := by
    rw [← Real.rpow_sum_of_pos hz0, expo_sum, Real.rpow_neg hz0.le, one_div]
    norm_num
  have h1 : ∏ i, ‖z - node i p‖ ^ expo i ≤ K * (1 / ‖z‖ ^ 2) := by
    rw [← hs, hK, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => (hcmp i).1
  have h2 : 1 / ‖z‖ ^ 2 ≤ K * ∏ i, ‖z - node i p‖ ^ expo i := by
    rw [← hs, hK, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => (hcmp i).2
  rw [norm_fk' hp]
  set P := ∏ i, ‖z - node i p‖ ^ expo i
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · calc p.2.2 * P ≤ p.2.2 * (K * (1 / ‖z‖ ^ 2)) := by gcongr
      _ = p.2.2 * K / ‖z‖ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ K / p.2.2 := by positivity
        linarith
  · calc 1 / ‖z‖ ^ 2 ≤ K * P := h2
      _ = K / p.2.2 * (p.2.2 * P) := by field_simp
      _ ≤ _ := by
        gcongr
        have : 0 ≤ p.2.2 * K := by positivity
        linarith

/-! ### a bounded part of the plane -/

theorem exists_gap {p : Param m M} (hp : IsParam p) : ∃ d > 0, ∀ i j, i ≠ j → d ≤ |p.1 i - p.1 j| := by
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → d ≤ |p.1 i - p.1 j| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun d h => (h hij).elim
    · have : 0 < |p.1 i - p.1 j| := abs_pos.2 (sub_ne_zero.2 fun h => hij (hp.x.injective h))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with d hd _ using (le_of_lt hd)
  obtain ⟨d, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨d, h2, h1⟩

/-- an integrable bound: on a bounded part of the upper half plane `|f_k| ≤ C (1 + (Im z)^{-1/3})` -/
theorem fk_bound {p : Param m M} (hp : IsParam p) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ k z, ‖z‖ ≤ R → 0 < z.im →
    ‖fk p k z‖ ≤ C * (1 + z.im ^ (-(1 / 3) : ℝ)) := by
  obtain ⟨d, hd, hgap⟩ := exists_gap hp
  have hc := hp.c
  set K : ℝ := max 1 ((d / 2) ^ (-(1 / 3) : ℝ)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  set A : ℝ := ∏ i : Fin M ⊕ Fin M, (|R| + ‖node (m := m) (.inr i) p‖) ^ (1 / 6 : ℝ) with hA
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun i _ => by positivity
  refine ⟨p.2.2 * (K ^ m * A), by positivity, fun k z hz him => ?_⟩
  set y : ℝ := z.im ^ (-(1 / 3) : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg him.le _
  have hx : ∏ j, ‖z - p.1 j‖ ^ (-(1 / 3) : ℝ) ≤ K ^ m * (1 + y) := by
    have hbig : ∀ j, d / 2 ≤ ‖z - p.1 j‖ → ‖z - p.1 j‖ ^ (-(1 / 3) : ℝ) ≤ K := fun j hj =>
      (Real.rpow_le_rpow_of_nonpos (by linarith) hj (by norm_num)).trans (le_max_right _ _)
    have hKm : ∀ n ≤ m, K ^ n ≤ K ^ m := fun n hn => pow_le_pow_right₀ hK1 hn
    by_cases h : ∃ j₀, ‖z - p.1 j₀‖ < d / 2
    · obtain ⟨j₀, h0⟩ := h
      have hoth : ∀ j ∈ Finset.univ.erase j₀, ‖z - p.1 j‖ ^ (-(1 / 3) : ℝ) ≤ K := by
        intro j hj
        apply hbig
        have h1 := hgap j j₀ (Finset.ne_of_mem_erase hj)
        have h2 : |p.1 j - p.1 j₀| ≤ ‖z - p.1 j₀‖ + ‖z - p.1 j‖ := by
          have e : ((p.1 j - p.1 j₀ : ℝ) : ℂ) = (z - p.1 j₀) - (z - p.1 j) := by push_cast; ring
          rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
          exact norm_sub_le _ _
        linarith
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have h3 : ‖z - p.1 j₀‖ ^ (-(1 / 3) : ℝ) ≤ y := by
        refine Real.rpow_le_rpow_of_nonpos him ?_ (by norm_num)
        have := Complex.abs_im_le_norm (z - p.1 j₀)
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact (le_abs_self _).trans this
      have h4 : ∏ j ∈ Finset.univ.erase j₀, ‖z - p.1 j‖ ^ (-(1 / 3) : ℝ) ≤ K ^ m := by
        refine (Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hoth).trans ?_
        rw [Finset.prod_const]
        exact hKm _ (by simpa using Finset.card_le_univ (Finset.univ.erase j₀))
      calc _ ≤ y * K ^ m := mul_le_mul h3 h4 (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hy0
        _ ≤ K ^ m * (1 + y) := by nlinarith [pow_pos (by linarith : 0 < K) m]
    · push Not at h
      refine (Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun j _ => hbig j (h j)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      nlinarith [pow_pos (by linarith : 0 < K) m]
  have ha : ∏ i : Fin M ⊕ Fin M, ‖z - node (m := m) (.inr i) p‖ ^ (1 / 6 : ℝ) ≤ A := by
    refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => ?_
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans ?_) (by norm_num)
    linarith [le_abs_self R]
  rw [norm_fk' hp, Fintype.prod_sum_type]
  have e1 : ∏ j, ‖z - node (M := M) (.inl j) p‖ ^ expo (M := M) (.inl j : Fin m ⊕ Fin M ⊕ Fin M) =
      ∏ j, ‖z - p.1 j‖ ^ (-(1 / 3) : ℝ) := rfl
  have e2 : ∏ i, ‖z - node (m := m) (.inr i) p‖ ^ expo (.inr i : Fin m ⊕ Fin M ⊕ Fin M) =
      ∏ i : Fin M ⊕ Fin M, ‖z - node (m := m) (.inr i) p‖ ^ (1 / 6 : ℝ) := rfl
  rw [e1, e2]
  calc _ ≤ p.2.2 * (K ^ m * (1 + y) * A) := by
        gcongr
    _ = _ := by ring

/-! ### a node -/

/-- near a node, `(z - s) / f_k(z) → 0` (for every `k`, without reference to a strip) -/
theorem node_small {p : Param m M} (hp : IsParam p) (i : Fin m ⊕ Fin M ⊕ Fin M) (k : ℕ) :
    Tendsto (fun z => (z - node i p) / fk p k z) (𝓝[≠] node i p) (𝓝 0) := by
  classical
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hα : 0 < 1 - expo i := by rcases i with j | l | l <;> simp only [expo] <;> norm_num
  have hc : ContinuousAt (fun z => ‖z - node i p‖ ^ (1 - expo i) *
      (p.2.2 * ∏ j ∈ Finset.univ.erase i, ‖z - node j p‖ ^ expo j)⁻¹) (node i p) := by
    have hne : ∀ j ∈ Finset.univ.erase i, node i p - node j p ≠ 0 := fun j hj =>
      sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (node_inj hp h).symm
    have c1 : ∀ j, Continuous fun z : ℂ => ‖z - node j p‖ := fun j => (continuous_id.sub continuous_const).norm
    have c2 : ∀ j ∈ Finset.univ.erase i, ContinuousAt (fun z => ‖z - node j p‖ ^ expo j) (node i p) := fun j hj =>
      (c1 j).continuousAt.rpow_const (.inl (norm_ne_zero_iff.2 (hne j hj)))
    have c3 : ContinuousAt (fun z => ∏ j ∈ Finset.univ.erase i, ‖z - node j p‖ ^ expo j) (node i p) := tendsto_finsetProd _ c2
    refine ContinuousAt.mul ((c1 i).rpow_const fun _ => .inr hα.le).continuousAt (ContinuousAt.inv₀ (continuousAt_const.mul c3) ?_)
    · exact (mul_pos hp.c (Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (norm_pos_iff.2 (hne j hj)) _)).ne'
  have h0 := hc.tendsto
  simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', zero_mul] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : 0 < ‖z - node i p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [norm_div, norm_fk' hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Real.rpow_sub hz0, Real.rpow_one, mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, mul_inv]
  ring

end RoundLean.Surface
