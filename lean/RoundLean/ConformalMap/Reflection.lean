/-
Reflection for continuous functions: a continuous function that is holomorphic off the real axis is holomorphic (Morera), hence the
Schwarz reflection principle.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star

open Metric Set Filter Topology ComplexConjugate Interval

namespace RoundLean

/-- continuous on an open set and holomorphic off the real axis implies holomorphic -/
theorem differentiableOn_of_off_real {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  refine (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w hzw => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  have hzw' : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := hzw
  -- a rectangle that is not crossed by the axis
  have key : ∀ a b : ℝ, [[a, b]] ⊆ [[z.im, w.im]] → (0:ℝ) ∉ Ioo (min a b) (max a b) →
      (∫ x : ℝ in z.re..w.re, f (x + a * Complex.I)) - (∫ x : ℝ in z.re..w.re, f (x + b * Complex.I)) +
        Complex.I • (∫ y : ℝ in a..b, f (w.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in a..b, f (z.re + y * Complex.I)) = 0 := by
    intro a b hab h0
    have := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f ⟨z.re, a⟩ ⟨w.re, b⟩
      (hc.mono fun x hx => hzw' ⟨hx.1, hab hx.2⟩) (fun x hx => by
        refine (hd x (hzw' ⟨Ioo_subset_Icc_self hx.1, hab (Ioo_subset_Icc_self hx.2)⟩) ?_).differentiableWithinAt
        intro h
        apply h0
        have h2 : x.im ∈ Ioo (min a b) (max a b) := hx.2
        rwa [h] at h2)
    exact this
  by_cases h0 : (0:ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have hm : (0:ℝ) ∈ [[z.im, w.im]] := Ioo_subset_Icc_self h0
    have k1 := key z.im 0 (uIcc_subset_uIcc_left hm) (by
      rintro ⟨h1, h2⟩
      rcases le_total z.im 0 with h | h
      · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right h] at h1; exact lt_irrefl _ h1)
    have k2 := key 0 w.im (uIcc_subset_uIcc_right hm) (by
      rintro ⟨h1, h2⟩
      rcases le_total w.im 0 with h | h
      · rw [max_eq_left h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_left h] at h1; exact lt_irrefl _ h1)
    -- the two vertical sides are cut at the height 0
    have hint : ∀ c ∈ [[z.re, w.re]], ∀ a b : ℝ, [[a, b]] ⊆ [[z.im, w.im]] →
        IntervalIntegrable (fun y : ℝ => f (c + y * Complex.I)) MeasureTheory.volume a b := by
      intro c hcm a b hab
      apply ContinuousOn.intervalIntegrable
      refine hc.comp (by fun_prop) fun y hy => hzw' ⟨?_, ?_⟩
      · simpa using hcm
      · simpa using hab hy
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hint w.re right_mem_uIcc z.im 0 (uIcc_subset_uIcc_left hm)) (hint w.re right_mem_uIcc 0 w.im (uIcc_subset_uIcc_right hm))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hint z.re left_mem_uIcc z.im 0 (uIcc_subset_uIcc_left hm)) (hint z.re left_mem_uIcc 0 w.im (uIcc_subset_uIcc_right hm))
    rw [← s1, ← s2]
    simp only [smul_eq_mul] at k1 k2 ⊢
    linear_combination k1 + k2
  · exact key _ _ subset_rfl h0

/-- the reflected function -/
noncomputable def reflect (B : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then B z else conj (B (conj z))

theorem reflect_of_nonneg (B : ℂ → ℂ) {z : ℂ} (h : 0 ≤ z.im) : reflect B z = B z := ite_eq_left h

/-- **The reflection principle** for a function that is continuous up to the real axis and real there -/
theorem reflect_differentiableOn {U : Set ℂ} (hU : IsOpen U) (hs : ∀ z ∈ U, conj z ∈ U) {B : ℂ → ℂ}
    (hc : ContinuousOn B (U ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ B (U ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ U, z.im = 0 → (B z).im = 0) : DifferentiableOn ℂ (reflect B) U := by
  have hup : IsOpen (U ∩ {z : ℂ | 0 < z.im}) := hU.inter (isOpen_lt continuous_const Complex.continuous_im)
  apply differentiableOn_of_off_real hU
  · -- continuity
    have hcl1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have hcl2 : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z : ℂ | z.im ≤ 0} :=
      closure_minimal (fun z hz => (not_le.1 hz).le) (isClosed_le Complex.continuous_im continuous_const)
    refine ContinuousOn.if (p := fun z : ℂ => 0 ≤ z.im) ?_ ?_ ?_
    · rintro z ⟨hz, hz'⟩
      have h1 : z.im = 0 := by
        rw [Complex.frontier_setOfPred_le_im] at hz'
        exact hz'
      have h2 : conj z = z := Complex.conj_eq_iff_im.2 h1
      rw [h2, Complex.conj_eq_iff_im.2 (hr z hz h1)]
    · rwa [hcl1.closure_eq]
    · refine Complex.continuous_conj.comp_continuousOn (hc.comp Complex.continuous_conj.continuousOn ?_)
      rintro z ⟨hz, hz'⟩
      refine ⟨hs z hz, ?_⟩
      have : z.im ≤ 0 := hcl2 hz'
      show 0 ≤ (conj z).im
      rw [Complex.conj_im]; linarith
  · intro z hz hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : DifferentiableAt ℂ B (conj z) := hd.differentiableAt (hup.mem_nhds ⟨hs z hz, by
        show 0 < (conj z).im
        rw [Complex.conj_im]; linarith⟩)
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
      exact ite_eq_right (not_le.2 hw)
    · refine (hd.differentiableAt (hup.mem_nhds ⟨hz, h⟩)).congr_of_eventuallyEq ?_
      have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [ho.mem_nhds (show z ∈ {w : ℂ | 0 < w.im} from h)] with w hw
      exact ite_eq_left (le_of_lt hw)

/-- the reflected function is symmetric -/
theorem reflect_conj {B : ℂ → ℂ} {z : ℂ} (hr : z.im = 0 → (B z).im = 0) : reflect B (conj z) = conj (reflect B z) := by
  unfold reflect
  rw [Complex.conj_im, Complex.conj_conj]
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), Complex.conj_conj]
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), Complex.conj_eq_iff_im.2 h, Complex.conj_eq_iff_im.2 (hr h)]
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]

end RoundLean
