/-
Primitives on the closed strips: `f_k g` (`g` entire) has a primitive that is continuous on the closed strip,
although `f_0` is singular at the corners `x_j`.
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.RealDeriv
import RoundLean.FlatSurface.BranchSize

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Surface

variable {m M : ℕ}

/-- `G` is a primitive of `φ` on the closed strip number `k`: continuous everywhere, with derivative `φ` (relative to the closed strip)
except at the corners -/
structure Prim (p : Param m M) (k : ℕ) (φ G : ℂ → ℂ) : Prop where
  cont : ContinuousOn G (stripT p k)
  deriv : ∀ z ∈ stripT p k, (∀ j, z ≠ p.1 j) → HasDerivWithinAt G (φ z) (stripT p k) z

theorem strip_ne_corner {p : Param m M} {k : ℕ} {z : ℂ} (hz : z ∈ stripS p k) (j : Fin m) : z ≠ p.1 j := by
  intro h
  have := hz.1
  rw [h, Complex.ofReal_im] at this
  exact lt_irrefl _ this

theorem Prim.interior {p : Param m M} {k : ℕ} {φ G : ℂ → ℂ} (h : Prim p k φ G) {z : ℂ} (hz : z ∈ stripS p k) : HasDerivAt G (φ z) z :=
  (h.deriv z (stripS_subset hz) (strip_ne_corner hz)).hasDerivAt
    (mem_of_superset ((stripS_isOpen p k).mem_nhds hz) stripS_subset)

section exist

variable {p : Param m M} {k : ℕ}

theorem seg_hasDerivAt (z w : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => z + t * (w - z)) (w - z) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa using (h.mul_const (w - z)).const_add z

/-- the integral of `f_k g` from a point `w` of the open strip -/
noncomputable def segInt (φ : ℂ → ℂ) (w z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, φ (w + t * (z - w)) * (z - w)

theorem segInt_continuousOn (hp : IsParam p) {g : ℂ → ℂ} (hg : Continuous g) {w : ℂ} (hw : w ∈ stripS p k) :
    ContinuousOn (segInt (fun z => fk p k z * g z) w) (stripT p k) := by
  have hφ : ContinuousOn (fun z => fk p k z * g z) (stripS p k) := fun z hz =>
    ((fk_hasDerivAt hp hz).continuousAt.mul hg.continuousAt).continuousWithinAt
  intro z₀ hz₀
  set R : ℝ := 2 * ‖w‖ + ‖z₀‖ + 1 with hR
  obtain ⟨C, hC, hbd⟩ := fk_bound hp R
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
  have hη : 0 < w.im := hw.1
  have hR0 : 0 ≤ R := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self hR0))
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t => C * (1 + ((1 - t) * w.im) ^ (-(1 / 3) : ℝ)) * B * R) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (hφ.comp (by fun_prop) fun t ht => ?_) continuousOn_const)
      measurableSet_Ioo
    exact strip_combo hz hw ht.1.le ht.2
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ one_pos)] with z hz hz1
    filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht2 : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hmem := strip_combo hz hw ht.1.le ht2
    have h1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := mem_ball_iff_norm.1 hz1
      linarith [norm_le_norm_add_norm_sub' z z₀]
    have h2 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
    have h3 : ‖w + t * (z - w)‖ ≤ R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg (z - w)]
    have h4 : (1 - t) * w.im ≤ (w + t * (z - w)).im := by
      have e : (w + t * (z - w)).im = (1 - t) * w.im + t * z.im := by simp; ring
      rw [e]; have := mul_nonneg ht.1.le hz.1; linarith
    have h5 : 0 < (1 - t) * w.im := mul_pos (by linarith) hη
    have h6 := hbd k _ h3 hmem.1
    have h7 : (w + t * (z - w)).im ^ (-(1 / 3) : ℝ) ≤ ((1 - t) * w.im) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos h5 h4 (by norm_num)
    have h8 := hB _ (mem_closedBall_zero_iff.2 h3)
    have h9 : 0 ≤ ((1 - t) * w.im) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg h5.le _
    rw [norm_mul, norm_mul]
    have h10 : ‖z - w‖ ≤ R := by linarith [norm_nonneg w]
    gcongr
    exact h6.trans (by gcongr)
  · have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 3) : ℝ)) volume 0 1 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 3)) (by norm_num)).comp_sub_left 1
      simp only [sub_zero, sub_self] at h
      exact h.symm
    have h2 : IntervalIntegrable (fun t : ℝ => ((1 - t) * w.im) ^ (-(1 / 3) : ℝ)) volume 0 1 := by
      refine (h1.mul_const (w.im ^ (-(1 / 3) : ℝ))).congr fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact (Real.mul_rpow (by linarith [ht.2]) hη.le).symm
    exact (((intervalIntegrable_const.add h2).const_mul C).mul_const B).mul_const R
  · filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht2 : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hmem := strip_combo hz₀ hw ht.1.le ht2
    have h1 : ContinuousAt (fun z => fk p k z * g z) (w + t * (z₀ - w)) := hφ.continuousAt ((stripS_isOpen p k).mem_nhds hmem)
    have h2 : ContinuousAt (fun z : ℂ => w + t * (z - w)) z₀ := by fun_prop
    exact ((ContinuousAt.comp (f := fun z : ℂ => w + t * (z - w)) h1 h2).mul (by fun_prop)).continuousWithinAt

theorem segInt_hasDerivAt (hp : IsParam p) {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ} (hw : w ∈ stripS p k) {z : ℂ}
    (hz : z ∈ stripS p k) : HasDerivAt (segInt (fun z => fk p k z * g z) w) (fk p k z * g z) z := by
  have hd : DifferentiableOn ℂ (fun z => fk p k z * g z) (stripS p k) := fun z hz =>
    ((fk_hasDerivAt hp hz).differentiableAt.mul (hg z)).differentiableWithinAt
  obtain ⟨G, hG⟩ := (stripS_convex p k).exists_forall_hasDerivWithinAt hd
  have hG' : ∀ z ∈ stripS p k, HasDerivAt G (fk p k z * g z) z := fun z hz => (hG z hz).hasDerivAt ((stripS_isOpen p k).mem_nhds hz)
  have key : ∀ z ∈ stripS p k, segInt (fun z => fk p k z * g z) w z = G z - G w := by
    intro z hz
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, w + t * (z - w) ∈ stripS p k := by
      intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h]; simpa using hz
      · exact strip_combo (stripS_subset hz) hw ht.1 h
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (w + t * (z - w)))
        (fk p k (w + t * (z - w)) * g (w + t * (z - w)) * (z - w)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact (hG' _ (hmem t ht)).comp t (seg_hasDerivAt w z t)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (hd.continuousOn.comp (by fun_prop) hmem).mul continuousOn_const)
    rw [segInt, h2]
    simp
  refine ((hG' z hz).sub_const (G w)).congr_of_eventuallyEq ?_
  filter_upwards [(stripS_isOpen p k).mem_nhds hz] with y hy using key y hy

/-- **the primitive on a closed strip** -/
theorem exists_prim (hp : IsParam p) (k : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) : ∃ G, Prim p k (fun z => fk p k z * g z) G := by
  obtain ⟨w, hw⟩ := stripS_nonempty hp k
  set G := segInt (fun z => fk p k z * g z) w
  have hc : ContinuousOn G (stripT p k) := segInt_continuousOn hp hg.continuous hw
  have hd : ∀ z ∈ stripS p k, HasDerivAt G (fk p k z * g z) z := fun z hz => segInt_hasDerivAt hp hg hw hz
  refine ⟨G, hc, fun z hz hx => ?_⟩
  have h1 : Tendsto (fun y => fderiv ℝ G y) (𝓝[stripS p k] z) (𝓝 ((fk p k z * g z) • (1 : ℂ →L[ℝ] ℂ))) := by
    have h2 : Tendsto (fun y => (fk p k y * g y) • (1 : ℂ →L[ℝ] ℂ)) (𝓝[stripS p k] z) (𝓝 ((fk p k z * g z) • (1 : ℂ →L[ℝ] ℂ))) := by
      have h3 : Tendsto (fun y => fk p k y * g y) (𝓝[stripS p k] z) (𝓝 (fk p k z * g z)) :=
        ((fk_continuousWithinAt hp hz hx).mono stripS_subset).mul hg.continuous.continuousWithinAt
      exact h3.smul_const _
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hd y hy).complexToReal_fderiv.fderiv.symm
  have h4 := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => ((hd y hy).complexToReal_fderiv).differentiableAt.differentiableWithinAt) (stripS_convex p k) (stripS_isOpen p k)
    (fun y hy => (hc y (closure_stripS hp k ▸ hy)).mono stripS_subset) h1
  rw [closure_stripS hp k] at h4
  exact HasFDerivWithinAt.of_restrictScalars ℝ h4 (Complex.restrictScalars_toSpanSingleton _)

end exist

/-! ### use of a primitive along segments in the closed strip -/

section use

variable {p : Param m M} {k : ℕ} {φ G : ℂ → ℂ}

theorem strip_seg {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z + t * (w - z) ∈ stripT p k := by
  have := (stripT_convex p k) hz hw (sub_nonneg.2 ht.2) ht.1 (by ring)
  have e : (1 - t) • z + t • w = z + t * (w - z) := by simp only [Complex.real_smul]; push_cast; ring
  rwa [e] at this

theorem Prim.seg_cont (h : Prim p k φ G) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) :
    ContinuousOn (fun t : ℝ => G (z + t * (w - z))) (Icc 0 1) :=
  h.cont.comp (by fun_prop) fun _ ht => strip_seg hz hw ht

theorem Prim.seg_deriv (h : Prim p k φ G) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : ∀ j, z + t * (w - z) ≠ p.1 j) :
    HasDerivAt (fun t : ℝ => G (z + t * (w - z))) (φ (z + t * (w - z)) * (w - z)) t := by
  have h2 : HasDerivWithinAt G (φ (z + t * (w - z))) (stripT p k) (z + t * (w - z)) :=
    h.deriv _ (strip_seg hz hw (Ioo_subset_Icc_self ht)) hx
  have h3 := HasDerivWithinAt.scomp (h := fun t : ℝ => z + t * (w - z)) t h2
    ((seg_hasDerivAt z w t).hasDerivWithinAt (s := Icc 0 1)) fun s hs => strip_seg hz hw hs
  refine (h3.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
  rw [smul_eq_mul, mul_comm]

/-- the fundamental theorem along a segment whose interior contains no corner -/
theorem Prim.segment (h : Prim p k φ G) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k)
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, z + t * (w - z) ≠ p.1 j)
    (hi : IntervalIntegrable (fun t : ℝ => φ (z + t * (w - z)) * (w - z)) volume 0 1) :
    ∫ t in (0 : ℝ)..1, φ (z + t * (w - z)) * (w - z) = G w - G z := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (h.seg_cont hz hw) (fun t ht => h.seg_deriv hz hw ht (hx t ht)) hi]
  simp

/-- two primitives (perhaps on different strips) whose integrands agree up to a constant along a segment -/
theorem Prim.segment_eq {k' : ℕ} {φ' G' : ℂ → ℂ} (h : Prim p k φ G) (h' : Prim p k' φ' G') {z w : ℂ} (hz : z ∈ stripT p k)
    (hw : w ∈ stripT p k) (hz' : z ∈ stripT p k') (hw' : w ∈ stripT p k') (hx : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, z + t * (w - z) ≠ p.1 j)
    (c : ℂ) (he : ∀ t ∈ Ioo (0 : ℝ) 1, φ' (z + t * (w - z)) = c * φ (z + t * (w - z))) : G' w - G' z = c * (G w - G z) := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t : ℝ => G' (z + t * (w - z)) - c * G (z + t * (w - z))) (f' := fun _ => 0)
    ((h'.seg_cont hz' hw').sub (continuousOn_const.mul (h.seg_cont hz hw))) (fun t ht => by
      refine ((h'.seg_deriv hz' hw' ht (hx t ht)).sub ((h.seg_deriv hz hw ht (hx t ht)).const_mul c)).congr_deriv ?_
      rw [he t ht]; ring) intervalIntegrable_const
  simp at h1
  linear_combination -h1

/-- if the integrand has a constant direction along a segment, then so has the increment -/
theorem Prim.segment_im (h : Prim p k φ G) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k)
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, z + t * (w - z) ≠ p.1 j) (u : ℂ)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, (u * (φ (z + t * (w - z)) * (w - z))).im = 0) : (u * (G w - G z)).im = 0 := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t : ℝ => (u * G (z + t * (w - z))).im) (f' := fun _ => 0)
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul (h.seg_cont hz hw))) (fun t ht => by
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((h.seg_deriv hz hw ht (hx t ht)).const_mul u)
      refine h2.congr_deriv ?_
      exact he t ht) intervalIntegrable_const
  simp at h1
  rw [mul_sub, Complex.sub_im]
  simp only [Complex.mul_im]
  linarith

theorem Prim.norm_sub_le (h : Prim p k φ G) {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) {C : ℝ}
    (hx : ∀ y ∈ _root_.segment ℝ z w, (∀ j, y ≠ p.1 j) ∧ ‖φ y‖ ≤ C) : ‖G w - G z‖ ≤ C * ‖w - z‖ := by
  have hs : _root_.segment ℝ z w ⊆ stripT p k := (stripT_convex p k).segment_subset hz hw
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := _root_.segment ℝ z w) (f' := φ)
    (fun y hy => (h.deriv y (hs hy) (hx y hy).1).mono hs) (fun y hy => (hx y hy).2) (convex_segment z w)
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)

end use

end RoundLean.Surface
