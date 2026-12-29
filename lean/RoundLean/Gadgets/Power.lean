/-
Certified approximations of `z^((q-1)/q)` (principal branch) by checking a residual.  No root counting is used: with
`L = log (z/w) - (log z)/q` one has `exp L = z^((q-1)/q) / w`, and `q L` is the principal logarithm of `z^(q-1)/w^q`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds

open Complex

namespace RoundLean

/-- a point of the upper half plane or of the positive axis has argument in `[0, π)` -/
theorem arg_mem_of_upper {z : ℂ} (him : 0 ≤ z.im) (hz : z ∈ slitPlane) : 0 ≤ z.arg ∧ z.arg < Real.pi := by
  refine ⟨arg_nonneg_iff.2 him, lt_of_le_of_ne (arg_le_pi z) ?_⟩
  exact (mem_slitPlane_iff_arg.1 hz).1

theorem arg_le_div {u : ℂ} (h1 : 0 ≤ u.im) (h2 : 0 < u.re) : u.arg ≤ u.im / u.re := by
  have h3 : u.arg = Real.arctan (u.im / u.re) := by
    rw [← Complex.tan_arg u, Real.arctan_tan]
    · linarith [arg_nonneg_iff.2 h1, Real.pi_pos]
    · exact (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))).2
  rw [h3]
  exact Real.arctan_le_self (div_nonneg h1 h2.le)

/-- **Certified power.** -/
theorem cpow_near {z w : ℂ} {q : ℕ} {δ : ℝ} (hq : 3 ≤ q) (hq' : q ≤ 10) (hz : z ∈ slitPlane) (hw : w ≠ 0)
    (him : 0 ≤ z.im) (h1 : 0 ≤ (z / w).im) (h2 : 0 < (z / w).re) (h3 : (z / w).im ≤ 3 / 10 * (z / w).re)
    (hδ : δ ≤ 1 / 2) (hres : ‖z ^ (q - 1) - w ^ q‖ ≤ δ * ‖w‖ ^ q) :
    ‖z ^ (((q : ℂ) - 1) / q) - w‖ ≤ δ * ‖w‖ := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hqR' : (q:ℝ) ≤ 10 := by exact_mod_cast hq'
  have hq0 : (0:ℝ) < q := by linarith
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hzw : z / w ≠ 0 := div_ne_zero hz0 hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set L : ℂ := log (z / w) - log z / q with hL
  -- exp L = z^((q-1)/q) / w
  have e1 : exp L = z ^ (((q : ℂ) - 1) / q) / w := by
    have h4 : log z / (q : ℂ) = log z - log z * (((q : ℂ) - 1) / q) := by field_simp; ring
    rw [hL, h4, exp_sub, exp_sub, exp_log hzw, exp_log hz0, cpow_def_of_ne_zero hz0]
    have := exp_ne_zero (log z * (((q : ℂ) - 1) / q))
    field_simp
  -- exp (q L) = z^(q-1)/w^q
  have e2 : exp ((q : ℂ) * L) = z ^ (q - 1) / w ^ q := by
    have h4 : (q : ℂ) * L = (q : ℂ) * log (z / w) - log z := by rw [hL]; field_simp
    rw [h4, exp_sub, exp_natCast_mul, exp_log hzw, exp_log hz0, div_pow]
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ z]
    field_simp
  -- the imaginary part of q L is in (-π, π)
  have him1 : L.im = (z / w).arg - z.arg / q := by
    rw [hL, sub_im, log_im]
    congr 1
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, log_im]
  obtain ⟨a1, a2⟩ := arg_mem_of_upper him hz
  have b1 : 0 ≤ (z / w).arg := arg_nonneg_iff.2 h1
  have b2 : (z / w).arg ≤ 3 / 10 := (arg_le_div h1 h2).trans ((div_le_iff₀ h2).2 h3)
  have him2 : ((q : ℂ) * L).im = q * (z / w).arg - z.arg := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, him1]
    field_simp
  have hlog : log (z ^ (q - 1) / w ^ q) = (q : ℂ) * L := by
    rw [← e2, log_exp]
    · rw [him2]; nlinarith
    · rw [him2]; nlinarith [Real.pi_gt_three]
  have hd : ‖z ^ (q - 1) / w ^ q - 1‖ ≤ δ := by
    have h5 : z ^ (q - 1) / w ^ q - 1 = (z ^ (q - 1) - w ^ q) / w ^ q := by
      have := pow_ne_zero q hw
      field_simp
    rw [h5, norm_div, norm_pow, div_le_iff₀ (pow_pos hw0 q)]
    exact hres
  have hlogn : ‖(q : ℂ) * L‖ ≤ 3 / 2 * δ := by
    rw [← hlog]
    have h6 := norm_log_one_add_half_le_self (z := z ^ (q - 1) / w ^ q - 1) (hd.trans hδ)
    rw [add_sub_cancel] at h6
    exact h6.trans (by linarith)
  have hLn : ‖L‖ ≤ δ / 2 := by
    rw [norm_mul, norm_natCast] at hlogn
    nlinarith [norm_nonneg L]
  have hfin : ‖exp L - 1‖ ≤ δ := by
    have := norm_exp_sub_one_le (x := L) (by linarith)
    linarith
  have h7 : z ^ (((q : ℂ) - 1) / q) - w = (exp L - 1) * w := by rw [e1]; field_simp
  rw [h7, norm_mul]
  exact mul_le_mul_of_nonneg_right hfin hw0.le

end RoundLean
