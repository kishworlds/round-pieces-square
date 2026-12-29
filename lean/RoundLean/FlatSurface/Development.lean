/-
The increments of the primitives along ALL segments of a closed strip, also along segments of the real axis that pass corners; the
sixth power of `f_k`.  These are the facts that `Devel` (`FlatSurface/FlatCharts.lean`) needs.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import RoundLean.FlatSurface.ClosingRelation

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Surface

/-! ### sixth powers -/

theorem powUp_six (z : ℂ) : powUp (1 / 6) z ^ 6 = z := by
  rw [powUp, ← Complex.cpow_nat_mul]
  have : ((6 : ℕ) : ℂ) * (((1 / 6 : ℝ)) : ℂ) = 1 := by push_cast; norm_num
  rw [this, Complex.cpow_one]

theorem powDn_six (z : ℂ) : powDn (1 / 6) z ^ 6 = z := by
  have h := powUp_six (conj z)
  rw [powUp] at h
  rw [powDn, ← map_pow, h, Complex.conj_conj]

theorem powUp_third_six (z : ℂ) : powUp (-(1 / 3)) z ^ 6 = (z ^ 2)⁻¹ := by
  rw [powUp, ← Complex.cpow_nat_mul]
  have : ((6 : ℕ) : ℂ) * (((-(1 / 3) : ℝ)) : ℂ) = -((2 : ℕ) : ℂ) := by push_cast; norm_num
  rw [this, Complex.cpow_neg, Complex.cpow_natCast]

theorem fk_six {m M : ℕ} (p : Param m M) (k : ℕ) (z : ℂ) : fk p k z ^ 6 =
    (p.2.2 : ℂ) ^ 6 * (∏ j, ((z - p.1 j) ^ 2)⁻¹) * ∏ l, (z - p.2.1 l) * (z - conj (p.2.1 l)) := by
  have h : ∀ l : Fin M, (if (l : ℕ) < k then powUp (1 / 6) (z - p.2.1 l) else powDn (1 / 6) (z - p.2.1 l)) ^ 6 = z - p.2.1 l := by
    intro l; split_ifs
    · exact powUp_six _
    · exact powDn_six _
  simp only [fk, mul_pow, ← Finset.prod_pow, powUp_third_six, powUp_six, h, Finset.prod_mul_distrib, mul_assoc]

/-! ### segments that touch the axis at most at an end -/

section seg

variable {m M : ℕ} {p : Param m M} {k : ℕ}

theorem seg_integrable_aux (hp : IsParam p) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) {q : ℝ → ℝ}
    (hq0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < q t) (hq : ∀ t ∈ Ioo (0 : ℝ) 1, q t ≤ (z + t * (w - z)).im)
    (hi : IntervalIntegrable (fun t => q t ^ (-(1 / 3) : ℝ)) volume 0 1) :
    IntervalIntegrable (fun t : ℝ => fk p k (z + t * (w - z)) * 1 * (w - z)) volume 0 1 := by
  obtain ⟨C, hC, hbd⟩ := fk_bound hp (2 * ‖z‖ + ‖w‖)
  have hae : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  refine IntervalIntegrable.mono_fun' (g := fun t => C * (1 + q t ^ (-(1 / 3) : ℝ)) * ‖w - z‖)
    (((intervalIntegrable_const.add hi).const_mul C).mul_const _) ?_ ?_
  · rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hc : Continuous fun t : ℝ => z + t * (w - z) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : ContinuousOn (fk p k) (stripT p k ∩ {y | 0 < y.im}) := fun y hy =>
      (fk_continuousWithinAt hp hy.1 (ne_corner_of_im (ne_of_gt hy.2))).mono inter_subset_left
    have h2 : ContinuousOn (fun t : ℝ => fk p k (z + t * (w - z))) (Ioo 0 1) :=
      ContinuousOn.comp (g := fk p k) (f := fun t : ℝ => z + t * (w - z)) h1 hc.continuousOn fun t ht =>
        ⟨strip_seg hz hw (Ioo_subset_Icc_self ht), (hq0 t ht).trans_le (hq t ht)⟩
    exact ((h2.mul continuousOn_const).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioo
  · rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hae] with t ht1 ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have h1 : ‖z + t * (w - z)‖ ≤ 2 * ‖z‖ + ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_sub_le w z, norm_nonneg (w - z), ht.2]
    have h2 := hbd k _ h1 ((hq0 t ht').trans_le (hq t ht'))
    have h3 := Real.rpow_le_rpow_of_nonpos (hq0 t ht') (hq t ht') (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
    rw [mul_one, norm_mul]
    gcongr
    exact h2.trans (by gcongr)

theorem third_integrable {y : ℝ} (hy : 0 < y) : IntervalIntegrable (fun t : ℝ => (t * y) ^ (-(1 / 3) : ℝ)) volume 0 1 := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 3)) (by norm_num)).mul_const
    (y ^ (-(1 / 3) : ℝ))).congr fun t ht => ?_
  rw [uIoc_of_le zero_le_one] at ht
  exact (Real.mul_rpow ht.1.le hy.le).symm

/-- a segment that is not contained in the real axis -/
theorem Prim.segment_off_axis (hp : IsParam p) {Φ : ℂ → ℂ} (h : Prim p k (fun z => fk p k z * 1) Φ) {z w : ℂ} (hz : z ∈ stripT p k)
    (hw : w ∈ stripT p k) (h0 : 0 < z.im ∨ 0 < w.im) :
    ∫ t in (0 : ℝ)..1, fk p k (z + t * (w - z)) * (w - z) = Φ w - Φ z := by
  have him : ∀ t : ℝ, (z + t * (w - z)).im = (1 - t) * z.im + t * w.im := fun t => by rw [seg_im]; ring
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (z + t * (w - z)).im := by
    intro t ht
    rw [him]
    have a1 := mul_nonneg (sub_pos.2 ht.2).le hz.1
    have a2 := mul_nonneg ht.1.le hw.1
    rcases h0 with h | h
    · linarith [mul_pos (sub_pos.2 ht.2) h]
    · linarith [mul_pos ht.1 h]
  have hi : IntervalIntegrable (fun t : ℝ => fk p k (z + t * (w - z)) * 1 * (w - z)) volume 0 1 := by
    rcases h0 with h | h
    · refine seg_integrable_aux hp hz hw (q := fun t => (1 - t) * z.im) (fun t ht => mul_pos (sub_pos.2 ht.2) h) (fun t ht => ?_) ?_
      · rw [him]; linarith [mul_nonneg ht.1.le hw.1]
      · have := (third_integrable h).comp_sub_left 1
        simp only [sub_zero, sub_self] at this
        exact this.symm
    · refine seg_integrable_aux hp hz hw (q := fun t => t * w.im) (fun t ht => mul_pos ht.1 h) (fun t ht => ?_) (third_integrable h)
      rw [him]; linarith [mul_nonneg (sub_pos.2 ht.2).le hz.1]
  have := h.segment hz hw (fun t ht => ne_corner_of_im (hpos t ht).ne') hi
  simpa only [mul_one] using this

end seg

/-! ### segments of the real axis -/

section real

variable {M : ℕ} {p : Param (M + 6 + 1) (M + 1)}

theorem fk_measurable {m M : ℕ} (p : Param m M) (k : ℕ) : Measurable (fk p k) := by
  have hu : ∀ α : ℝ, Measurable (powUp α) := fun α => by unfold powUp; exact measurable_id.pow_const _
  have hd : ∀ α : ℝ, Measurable (powDn α) := fun α =>
    Complex.continuous_conj.measurable.comp ((hu α).comp Complex.continuous_conj.measurable)
  have e : fk p k = fun z => p.2.2 * ∏ i, fac k i (z - node i p) := funext fun z => fk_eq p k z
  rw [e]
  refine measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => Measurable.comp ?_ (measurable_id.sub_const _))
  rcases i with j | l | l
  · exact hu _
  · simp only [fac]
    split_ifs
    · exact hu _
    · exact hd _
  · exact hu _

theorem fk_real_integrable (hp : IsParam p) : Integrable fun r : ℝ => fk p 0 r := by
  obtain ⟨Φ, hΦ⟩ := exists_prim hp 0 (g := fun _ => 1) (differentiable_const _)
  obtain ⟨i1, i2, -⟩ := closing hp
  have hw : ∀ j, IntervalIntegrable (fun r : ℝ => ‖fk p 0 r‖) volume (p.1 0) (p.1 j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact IntervalIntegrable.refl
    | succ j ih =>
      have hj := (hp.x (Fin.castSucc_lt_succ (i := j))).le
      exact ih.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le hj).2
        (real_increment hp hΦ hj (fun t ht i => wall_no_corner hp.x j ht i) (M + 6 - j) fun t ht => card_wall hp.x j ht).1)
  have h0 : p.1 0 ≤ p.1 (Fin.last (M + 6)) := hp.x.monotone (Fin.zero_le _)
  have i3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (hw (Fin.last (M + 6)))
  have hall : IntegrableOn (fun r : ℝ => ‖fk p 0 r‖) univ := by
    rw [← Iic_union_Ioi (a := p.1 (Fin.last (M + 6))), ← Iic_union_Ioc_eq_Iic h0]
    exact (i2.union i3).union i1
  rw [integrableOn_univ] at hall
  exact (integrable_norm_iff ((fk_measurable p 0).comp Complex.measurable_ofReal).aestronglyMeasurable).1 hall

theorem Prim.segment_axis (hp : IsParam p) {Φ : ℂ → ℂ} (h : Prim p 0 (fun z => fk p 0 z * 1) Φ) (r s : ℝ) :
    ∫ t in (0 : ℝ)..1, fk p 0 (r + t * (s - r)) * (s - r) = Φ s - Φ r := by
  have h1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun t : ℝ => Φ t) (fun t : ℝ => fk p 0 t) (a := r) (b := s)
    (s := range p.1) (countable_range _) (h.cont.comp Complex.continuous_ofReal.continuousOn fun t _ => real_mem hp t) (by
      rintro t ⟨-, ht⟩
      have h2 := (h.deriv t (real_mem hp t) fun j hj => ht ⟨j, (Complex.ofReal_injective hj).symm⟩).comp_hasDerivAt t
        (Complex.ofRealCLM.hasDerivAt (x := t)) (.of_forall fun x => real_mem hp x)
      exact h2.congr_deriv (by simp)) (fk_real_integrable hp).intervalIntegrable
  rw [← h1]
  have h2 := intervalIntegral.smul_integral_comp_add_mul (f := fun r : ℝ => fk p 0 r) (a := 0) (b := 1) (s - r) r
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h2
  rw [← h2, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Complex.real_smul]
  push_cast
  rw [mul_comm]
  congr 2
  ring

/-- the increments along every segment of a closed strip -/
theorem Prim.segment_all (hp : IsParam p) {k : ℕ} {Φ : ℂ → ℂ} (h : Prim p k (fun z => fk p k z * 1) Φ) {z w : ℂ}
    (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) : ∫ t in (0 : ℝ)..1, fk p k (z + t * (w - z)) * (w - z) = Φ w - Φ z := by
  by_cases h0 : 0 < z.im ∨ 0 < w.im
  · exact h.segment_off_axis hp hz hw h0
  · push Not at h0
    have hz0 : z.im = 0 := le_antisymm h0.1 hz.1
    have hw0 : w.im = 0 := le_antisymm h0.2 hw.1
    have hk : k = 0 := by
      by_contra hk
      have := (hz.2 0).1 (Nat.pos_of_ne_zero hk)
      linarith [hp.pos 0]
    subst hk
    have ez : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hz0]
    have ew : ((w.re : ℝ) : ℂ) = w := by apply Complex.ext <;> simp [hw0]
    have := h.segment_axis hp z.re w.re
    rwa [ez, ew] at this

end real

end RoundLean.Surface
