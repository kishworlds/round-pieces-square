/-
The constant γ*: existence and uniqueness of θ*, and numerical bounds.
`kStar = cot θ*`, `sStar = 1 / sin θ*`; then `tan (θ*/2) = sStar - kStar` and `γ* = 5/4 + kStar²`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Real

namespace RoundLean

theorem le_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra h1
  nlinarith [not_le.1 h1]

/-- `F(θ) = 1/4 + csc² θ` -/
noncomputable def F (θ : ℝ) : ℝ := 1 / 4 + 1 / sin θ ^ 2

theorem F_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) : F b < F a := by
  have h1 : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have h2 : sin a < sin b := strictMonoOn_sin ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], hb⟩ hab
  unfold F
  have h3 : sin a ^ 2 < sin b ^ 2 := by nlinarith
  have := one_div_lt_one_div_of_lt (by positivity) h3
  linarith

theorem lhs_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π / 2) :
    (1 + tan (a / 2)) / √2 < (1 + tan (b / 2)) / √2 := by
  have h : tan (a / 2) < tan (b / 2) :=
    tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  have h2 : (0:ℝ) < √2 := by positivity
  exact div_lt_div_of_pos_right (by linarith) h2

theorem existsUnique_thetaStar : ∃! θ, θ ∈ Ioc 0 (π / 2) ∧ (1 + tan (θ / 2)) / √2 = F θ := by
  have hpi := pi_pos
  have hs2 : (0:ℝ) < √2 := by positivity
  have hs2' : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs3 : (0:ℝ) < √3 := by positivity
  have hs3' : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hcont : ContinuousOn (fun θ => (1 + tan (θ / 2)) / √2 - F θ) (Icc (π / 3) (π / 2)) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.div_const
      apply continuousOn_const.add
      apply continuousOn_tan_Ioo.comp (continuousOn_id.div_const 2)
      intro x hx
      simp only [id_eq, mem_Ioo]
      constructor <;> linarith [hx.1, hx.2]
    · change ContinuousOn (fun θ => 1 / 4 + 1 / sin θ ^ 2) _
      apply continuousOn_const.add
      apply continuousOn_const.div (continuous_sin.continuousOn.pow 2)
      intro x hx
      have : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
      exact pow_ne_zero 2 this.ne'
  have h1 : (1 + tan (π / 3 / 2)) / √2 - F (π / 3) ≤ 0 := by
    have e : π / 3 / 2 = π / 6 := by ring
    unfold F
    rw [e, tan_pi_div_six, sin_pi_div_three, div_pow, hs3']
    have a1 : (1:ℝ) / √3 ≤ 3 / 5 := by rw [div_le_iff₀ hs3]; nlinarith
    have a2 : (1 + 1 / √3) / √2 ≤ 8 / 5 / √2 := div_le_div_of_nonneg_right (by linarith) hs2.le
    have a3 : 8 / 5 / √2 ≤ 1.5 := by rw [div_le_iff₀ hs2]; nlinarith
    norm_num at a2 a3 ⊢
    linarith
  have h2 : 0 ≤ (1 + tan (π / 2 / 2)) / √2 - F (π / 2) := by
    have e : π / 2 / 2 = π / 4 := by ring
    unfold F
    rw [e, tan_pi_div_four, sin_pi_div_two]
    have a1 : 5 / 4 ≤ (1 + 1) / √2 := by rw [le_div_iff₀ hs2]; nlinarith
    norm_num at a1 ⊢
    linarith
  obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc (by linarith : π / 3 ≤ π / 2) hcont ⟨h1, h2⟩
  have hθ0 : 0 < θ := by linarith [hθ.1]
  simp only at h3
  refine ⟨θ, ⟨⟨hθ0, hθ.2⟩, by linarith⟩, ?_⟩
  rintro φ ⟨⟨hφ0, hφ⟩, h4⟩
  rcases lt_trichotomy φ θ with h | h | h
  · linarith [F_strictAnti hφ0 h hθ.2, lhs_strictMono hφ0 h hθ.2]
  · exact h
  · linarith [F_strictAnti hθ0 h hφ, lhs_strictMono hθ0 h hφ]

/-- the angle θ* -/
noncomputable def thetaStar : ℝ := existsUnique_thetaStar.choose

/-- the constant γ* -/
noncomputable def gammaStar : ℝ := F thetaStar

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
