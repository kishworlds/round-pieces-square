/-
The constant `γ*`: numerical bounds and an algebraic form.  (`θ*` and `γ*` are defined in `Statement.lean`.)
`kStar = cot θ*`, `sStar = 1 / sin θ*`; then `tan (θ*/2) = sStar - kStar` and `γ* = 5/4 + kStar²`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import RoundLean.Statement

open Set Real

namespace RoundLean

theorem le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra h1
  nlinarith [not_le.1 h1]

theorem thetaStar_spec : thetaStar ∈ Ioc 0 (π / 2) ∧ (1 + tan (thetaStar / 2)) / √2 = F thetaStar :=
  existsUnique_thetaStar.choose_spec.1

noncomputable def kStar : ℝ := cos thetaStar / sin thetaStar
noncomputable def sStar : ℝ := 1 / sin thetaStar

theorem sin_thetaStar_pos : 0 < sin thetaStar :=
  sin_pos_of_pos_of_lt_pi thetaStar_spec.1.1 (by linarith [thetaStar_spec.1.2, pi_pos])

theorem sStar_pos : 0 < sStar := one_div_pos.2 sin_thetaStar_pos

theorem sStar_sq : sStar ^ 2 = 1 + kStar ^ 2 := by
  have h := sin_thetaStar_pos
  unfold sStar kStar
  field_simp
  linarith [sin_sq_add_cos_sq thetaStar]

theorem kStar_nonneg : 0 ≤ kStar :=
  div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [thetaStar_spec.1.1, pi_pos], thetaStar_spec.1.2⟩)
    sin_thetaStar_pos.le

theorem gammaStar_eq : gammaStar = 5 / 4 + kStar ^ 2 := by
  have h : gammaStar = 1 / 4 + sStar ^ 2 := by unfold gammaStar F sStar; rw [div_pow, one_pow]
  rw [h, sStar_sq]; ring

theorem tan_half_thetaStar : tan (thetaStar / 2) = sStar - kStar := by
  have hs := sin_thetaStar_pos
  have hc : 0 < cos (thetaStar / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [thetaStar_spec.1.1, pi_pos], by linarith [thetaStar_spec.1.2, pi_pos]⟩
  have e : thetaStar = 2 * (thetaStar / 2) := by ring
  have h1 : sin thetaStar = 2 * sin (thetaStar / 2) * cos (thetaStar / 2) := by
    conv_lhs => rw [e]
    exact sin_two_mul _
  have h2 : cos thetaStar = 1 - 2 * sin (thetaStar / 2) ^ 2 := by
    conv_lhs => rw [e]
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq (thetaStar / 2)]
  unfold sStar kStar
  rw [tan_eq_sin_div_cos, ← sub_div, div_eq_div_iff hc.ne' hs.ne', h2, h1]
  ring

/-- the defining equation in terms of `tan (θ*/2) = sStar - kStar` -/
theorem gammaStar_eq' : gammaStar * √2 = 1 + (sStar - kStar) := by
  have h : (0:ℝ) < √2 := by positivity
  rw [← tan_half_thetaStar]
  exact ((div_eq_iff h.ne').1 thetaStar_spec.2).symm

/-- `0.8224 < tan (θ*/2) < 0.82249` -/
theorem tStar_mem : sStar - kStar ∈ Ioo (0.8224 : ℝ) 0.82249 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have a2 : √2 < (1.414214:ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have a3 : (1.4142135:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hk := kStar_nonneg
  have hs := sStar_pos
  have hsq := sStar_sq
  have h1 := gammaStar_eq'
  have h3 := gammaStar_eq
  set t := sStar - kStar with ht
  have hsum : t * (sStar + kStar) = 1 := by rw [ht]; linear_combination hsq
  have ht0 : 0 < t := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hkt : 2 * kStar * t = 1 - t ^ 2 := by rw [ht]; linear_combination hsq
  constructor
  · by_contra h
    have h := not_lt.1 h
    have b1 : (0.19677:ℝ) ≤ kStar := by
      by_contra h9
      have h9 := not_le.1 h9
      nlinarith
    have b2 : (1.28871:ℝ) ≤ gammaStar := by rw [h3]; nlinarith
    nlinarith
  · by_contra h
    have h := not_lt.1 h
    have b1 : kStar ≤ (0.196667:ℝ) := by
      by_contra h9
      have h9 := not_le.1 h9
      nlinarith
    have b2 : gammaStar ≤ (1.28868:ℝ) := by rw [h3]; nlinarith
    nlinarith

theorem gammaStar_mem : gammaStar ∈ Ioo (1.2886 : ℝ) 1.2887 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have a2 : √2 < (1.414214:ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have a3 : (1.4142135:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h1 := gammaStar_eq'
  obtain ⟨h3, h4⟩ := tStar_mem
  constructor
  · by_contra h
    have h := not_lt.1 h
    nlinarith
  · by_contra h
    have h := not_lt.1 h
    nlinarith

theorem kStar_pos : 0 < kStar := by
  have h1 := gammaStar_mem.1
  rw [gammaStar_eq] at h1
  rcases kStar_nonneg.eq_or_lt with h | h
  · rw [← h] at h1; norm_num at h1
  · exact h

theorem kStar_lt : kStar < 0.2 := by
  have h1 := gammaStar_mem.2
  rw [gammaStar_eq] at h1
  by_contra h
  have h := not_lt.1 h
  nlinarith

end RoundLean
