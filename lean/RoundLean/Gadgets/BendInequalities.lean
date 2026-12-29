/-
Three inequalities for powers of points of the closed unit disk, used for a bend of the boundary.
A point is written `x = r e^{iφ}`, and its power is `x^s = r^s e^{isφ}`.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

open Complex

namespace RoundLean

/-- the power `x^s = r^s e^{isφ}` of `x = r e^{iφ}` -/
noncomputable def polarPow (r φ s : ℝ) : ℂ := ((r ^ s : ℝ) : ℂ) * exp ((s * φ : ℝ) * I)

theorem polarPow_one (r φ : ℝ) : polarPow r φ 1 = r * exp (φ * I) := by
  unfold polarPow; rw [Real.rpow_one, one_mul]

theorem polarPow_eq_exp {r : ℝ} (hr : 0 < r) (φ s : ℝ) : polarPow r φ s = exp (s * (Real.log r + φ * I)) := by
  unfold polarPow
  rw [Real.rpow_def_of_pos hr, ofReal_exp, ← exp_add]
  congr 1; push_cast; ring

theorem sin_half_abs (a : ℝ) : Real.sin (|a| / 2) ^ 2 = Real.sin (a / 2) ^ 2 := by
  rcases abs_choice a with h | h <;> rw [h]
  rw [neg_div, Real.sin_neg]; ring

/-- `|1 - r e^{iψ}|² = (1-r)² + 4 r sin²(ψ/2)` -/
theorem normSq_one_sub_polar (r ψ : ℝ) : ‖1 - (r : ℂ) * exp (ψ * I)‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (ψ / 2) ^ 2 := by
  have h1 : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
    have h := Real.cos_two_mul (ψ / 2)
    rw [mul_div_cancel₀ ψ (two_ne_zero)] at h
    linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
  have h2 := Real.sin_sq_add_cos_sq ψ
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  linear_combination r ^ 2 * h2 - 2 * r * h1

theorem normSq_one_sub_polarPow (r φ s : ℝ) :
    ‖1 - polarPow r φ s‖ ^ 2 = (1 - r ^ s) ^ 2 + 4 * r ^ s * Real.sin (s * φ / 2) ^ 2 := by
  unfold polarPow; exact normSq_one_sub_polar _ _

/-- `|e^w - 1| ≤ |w| e^{max(0, Re w)}` -/
theorem norm_exp_sub_one_le_max (w : ℂ) : ‖exp w - 1‖ ≤ Real.exp (max 0 w.re) * ‖w‖ := by
  have h := (convex_halfSpace_re_le (max 0 w.re)).norm_image_sub_le_of_norm_deriv_le (f := exp) (C := Real.exp (max 0 w.re))
    (x := 0) (y := w) (fun z _ => differentiable_exp z) (fun z hz => by
      rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_exp.2 hz) (by simp) (by simp)
  simpa using h

/-- the common part of the two cases of `K1` -/
theorem polar_log_le {r φ c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hφ : |φ| ≤ Real.pi) (hc : 2 / 3 ≤ c) (hc1 : c ≤ 1) :
    r ^ c * ‖(Real.log r : ℂ) + φ * I‖ ≤ Real.pi / 2 * ‖1 - polarPow r φ 1‖ := by
  have hc0 : 0 < c := by linarith
  have hp := Real.rpow_pos_of_pos hr0 c
  have hpi := Real.pi_gt_three
  -- the real part
  have h1 : r ≤ r ^ c := by
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hc1
    rwa [Real.rpow_one] at this
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have h2 : r ^ c * (-Real.log r) ≤ 3 / 2 * (1 - r) := by
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
    rw [Real.log_inv, Real.log_rpow hr0] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at h4
    have h5 : 0 ≤ r ^ c * (-Real.log r) := mul_nonneg hp.le (by linarith)
    nlinarith
  have h2' : (r ^ c * Real.log r) ^ 2 ≤ (3 / 2 * (1 - r)) ^ 2 := by
    apply sq_le_sq'
    · linarith
    · nlinarith
  -- the imaginary part
  have h6 : (r ^ c) ^ 2 ≤ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (show (1:ℝ) ≤ c * (2:ℕ) by push_cast; linarith)
    rwa [Real.rpow_one] at this
  have h7 : φ ^ 2 ≤ Real.pi ^ 2 * Real.sin (φ / 2) ^ 2 := by
    have h8 := Real.mul_le_sin (x := |φ| / 2) (by positivity) (by linarith)
    have h9 : |φ| ≤ Real.pi * Real.sin (|φ| / 2) := by
      have := mul_le_mul_of_nonneg_left h8 Real.pi_pos.le
      have e : Real.pi * (2 / Real.pi * (|φ| / 2)) = |φ| := by field_simp
      linarith
    rw [← sin_half_abs, ← sq_abs φ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h9 2
  have h10 : (r ^ c) ^ 2 * φ ^ 2 ≤ r * (Real.pi ^ 2 * Real.sin (φ / 2) ^ 2) := mul_le_mul h6 h7 (sq_nonneg _) hr0.le
  have e1 : ‖(Real.log r : ℂ) + φ * I‖ ^ 2 = Real.log r ^ 2 + φ ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have e2 := normSq_one_sub_polarPow r φ 1
  rw [Real.rpow_one, one_mul] at e2
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, mul_pow, e1, e2]
  have h11 : (3 / 2 * (1 - r)) ^ 2 ≤ (Real.pi / 2) ^ 2 * (1 - r) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

/-- `|x| |x^b - 1| ≤ (π/2) |b| |x - 1|` for `b ≥ -1/3` and `0 < |x| ≤ 1` -/
theorem K1 {r φ b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hφ : |φ| ≤ Real.pi) (hb : -(1 / 3) ≤ b) :
    r * ‖polarPow r φ b - 1‖ ≤ Real.pi / 2 * |b| * ‖polarPow r φ 1 - 1‖ := by
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have h1 := norm_exp_sub_one_le_max ((b : ℂ) * (Real.log r + φ * I))
  have h2 : ((b : ℂ) * (Real.log r + φ * I)).re = b * Real.log r := by simp
  rw [← polarPow_eq_exp hr0, h2, norm_mul, norm_real, Real.norm_eq_abs] at h1
  -- `r e^{max(0, b log r)} = r^c`
  obtain ⟨c, hc, hc1, h3⟩ : ∃ c : ℝ, 2 / 3 ≤ c ∧ c ≤ 1 ∧ r * Real.exp (max 0 (b * Real.log r)) = r ^ c := by
    rcases le_total 0 b with h | h
    · refine ⟨1, by norm_num, le_rfl, ?_⟩
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos h hlog), Real.exp_zero, mul_one, Real.rpow_one]
    · refine ⟨1 + b, by linarith, by linarith, ?_⟩
      rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos h hlog), Real.rpow_add hr0, Real.rpow_one, Real.rpow_def_of_pos hr0,
        mul_comm b]
  have h4 := polar_log_le hr0 hr1 hφ hc hc1
  rw [norm_sub_rev (polarPow r φ 1)]
  calc r * ‖polarPow r φ b - 1‖
      ≤ r * (Real.exp (max 0 (b * Real.log r)) * (|b| * ‖(Real.log r : ℂ) + φ * I‖)) := mul_le_mul_of_nonneg_left h1 hr0.le
    _ = |b| * (r ^ c * ‖(Real.log r : ℂ) + φ * I‖) := by rw [← h3]; ring
    _ ≤ |b| * (Real.pi / 2 * ‖1 - polarPow r φ 1‖) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = _ := by ring

/-- `sin (e t) ≥ e sin t` for `0 ≤ e ≤ 1`, `0 ≤ t ≤ π` -/
theorem mul_sin_le_sin_mul {e t : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ Real.pi) :
    e * Real.sin t ≤ Real.sin (e * t) := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (Set.left_mem_Icc.2 Real.pi_pos.le) (Set.mem_Icc.2 ⟨ht0, ht⟩)
    (sub_nonneg.2 he1) he0 (sub_add_cancel 1 e)
  simpa using this

/-- `|1 - x^e| ≥ e |1 - x|` for `0 < e ≤ 1` and `|x| ≤ 1` (also for `x = 0`) -/
theorem K2 {r φ e : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hφ : |φ| ≤ Real.pi) (he0 : 0 < e) (he1 : e ≤ 1) :
    e * ‖1 - polarPow r φ 1‖ ≤ ‖1 - polarPow r φ e‖ := by
  have h1 : r ^ e ≤ 1 - e * (1 - r) := by
    have := rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) he0.le he1
    rw [add_sub_cancel] at this
    linarith
  have h2 : r ≤ r ^ e := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h]; exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h hr1 he1
      rwa [Real.rpow_one] at this
  have h3 : e ^ 2 * Real.sin (φ / 2) ^ 2 ≤ Real.sin (e * φ / 2) ^ 2 := by
    have h4 := mul_sin_le_sin_mul he0.le he1 (t := |φ| / 2) (by positivity) (by linarith [Real.pi_pos])
    have h5 : 0 ≤ Real.sin (|φ| / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have h6 := pow_le_pow_left₀ (mul_nonneg he0.le h5) h4 2
    rw [mul_pow, sin_half_abs] at h6
    rwa [← sin_half_abs (e * φ), abs_mul, abs_of_pos he0, mul_div_assoc]
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [mul_pow, normSq_one_sub_polarPow, normSq_one_sub_polarPow, Real.rpow_one, one_mul]
  have h7 : (e * (1 - r)) ^ 2 ≤ (1 - r ^ e) ^ 2 := pow_le_pow_left₀ (mul_nonneg he0.le (by linarith)) (by linarith) 2
  have h8 : r * (e ^ 2 * Real.sin (φ / 2) ^ 2) ≤ r ^ e * Real.sin (e * φ / 2) ^ 2 :=
    mul_le_mul h2 h3 (by positivity) (hr0.trans h2)
  nlinarith

/-- `|1 - x^{3/2}| ≤ (3/2) |1 - x|` for `|arg x| ≤ 120°` and `|x| ≤ 1` (also for `x = 0`) -/
theorem K3 {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hφ : |φ| ≤ 2 * Real.pi / 3) :
    ‖1 - polarPow r φ (3 / 2)‖ ≤ 3 / 2 * ‖1 - polarPow r φ 1‖ := by
  have h1 : 1 - 3 / 2 * (1 - r) ≤ r ^ (3 / 2 : ℝ) := by
    have := one_add_mul_self_le_rpow_one_add (s := r - 1) (by linarith) (p := 3 / 2) (by norm_num)
    rw [add_sub_cancel] at this
    linarith
  have h2 : r ^ (3 / 2 : ℝ) ≤ r := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_ge h hr1 (show (1:ℝ) ≤ 3 / 2 by norm_num)
      rwa [Real.rpow_one] at this
  have h0 : 0 ≤ r ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr0 _
  have h3 : Real.sin (3 / 2 * φ / 2) ^ 2 ≤ (3 / 2) ^ 2 * Real.sin (φ / 2) ^ 2 := by
    have h4 := mul_sin_le_sin_mul (e := 2 / 3) (t := 3 / 2 * |φ| / 2) (by norm_num) (by norm_num) (by positivity)
      (by linarith [Real.pi_pos])
    have h5 : 0 ≤ Real.sin (3 / 2 * |φ| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show 2 / 3 * (3 / 2 * |φ| / 2) = |φ| / 2 by ring] at h4
    have h6 := pow_le_pow_left₀ h5 (show Real.sin (3 / 2 * |φ| / 2) ≤ 3 / 2 * Real.sin (|φ| / 2) by linarith) 2
    rw [mul_pow, sin_half_abs] at h6
    rwa [← sin_half_abs (3 / 2 * φ), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3 / 2)]
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, normSq_one_sub_polarPow, normSq_one_sub_polarPow, Real.rpow_one, one_mul]
  have h7 : (1 - r ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 / 2 * (1 - r)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h8 : r ^ (3 / 2 : ℝ) * Real.sin (3 / 2 * φ / 2) ^ 2 ≤ r * ((3 / 2) ^ 2 * Real.sin (φ / 2) ^ 2) :=
    mul_le_mul h2 h3 (by positivity) hr0
  nlinarith

end RoundLean
