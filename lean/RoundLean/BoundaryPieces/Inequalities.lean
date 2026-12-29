/-
The inequalities behind the chain of the boundary pieces (Lemmas "disk and circle", "valley angle" and "one step" of the paper).
One boundary piece with an inner disk of radius 1; `t = tan (θ/2)` for the left line, `t'` for the right line.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import RoundLean.LowerBound.Constant

open Real

namespace RoundLean.Chain

noncomputable def uT (t : ℝ) : ℝ := √(gammaStar ^ 2 * (2 * t / (1 + t ^ 2)) ^ 2 - 1)
noncomputable def dirT (t : ℝ) : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
noncomputable def ctrT (t : ℝ) : ℂ := ⟨(1 + t ^ 2) / (2 * t), √(gammaStar ^ 2 - ((1 + t ^ 2) / (2 * t)) ^ 2)⟩

theorem norm_le_of_sq {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : z.re ^ 2 + z.im ^ 2 ≤ a ^ 2) : ‖z‖ ≤ a := by
  apply le_of_sq _ ha
  rw [Complex.sq_norm, Complex.normSq_apply]; linarith

/-! ### one line: `t` between `t*` and 1 -/

theorem kS_eq : 2 * kStar * (sStar - kStar) = 1 - (sStar - kStar) ^ 2 := by linear_combination sStar_sq

section one
variable {t : ℝ} (h0 : sStar - kStar ≤ t) (h1 : t ≤ 1)
include h0

theorem t_lower : 0.8224 < t := tStar_mem.1.trans_le h0
theorem t_pos : 0 < t := by linarith [t_lower h0]

/-- `cot θ ≤ cot θ*` -/
theorem cot_le : (1 - t ^ 2) / (2 * t) ≤ kStar := by
  have hp := t_pos h0
  have := tStar_mem.1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [kS_eq, mul_le_mul_of_nonneg_left h0 kStar_nonneg]

include h1

theorem cot_nonneg : 0 ≤ (1 - t ^ 2) / (2 * t) := by
  have hp := t_pos h0
  exact div_nonneg (by nlinarith) (by linarith)

theorem iS_sq : ((1 + t ^ 2) / (2 * t)) ^ 2 = 1 + ((1 - t ^ 2) / (2 * t)) ^ 2 := by
  have hp := t_pos h0
  field_simp; ring

theorem iS_le : ((1 + t ^ 2) / (2 * t)) ^ 2 ≤ gammaStar - 1 / 4 := by
  rw [iS_sq h0 h1, gammaStar_eq]
  have := pow_le_pow_left₀ (cot_nonneg h0 h1) (cot_le h0) 2
  linarith

theorem ctr_im_sq : (ctrT t).im ^ 2 = gammaStar ^ 2 - ((1 + t ^ 2) / (2 * t)) ^ 2 := by
  unfold ctrT
  apply sq_sqrt
  have := iS_le h0 h1
  nlinarith [gammaStar_mem.1]

theorem ctr_im_ge : gammaStar - 1 / 2 ≤ (ctrT t).im := by
  apply le_of_sq _ (show 0 ≤ (ctrT t).im from sqrt_nonneg _)
  rw [ctr_im_sq h0 h1]
  linarith [iS_le h0 h1]

theorem ctr_im_le : (ctrT t).im ≤ 0.813 := by
  apply le_of_sq _ (by norm_num)
  rw [ctr_im_sq h0 h1, iS_sq h0 h1]
  nlinarith [gammaStar_mem.1, gammaStar_mem.2, sq_nonneg ((1 - t ^ 2) / (2 * t))]

/-- `u = k sin θ` -/
theorem uT_eq : uT t = (ctrT t).im * (2 * t / (1 + t ^ 2)) := by
  have hp := t_pos h0
  have h2 := ctr_im_ge h0 h1
  have h3 := gammaStar_mem.1
  have h4 := ctr_im_sq h0 h1
  have : gammaStar ^ 2 * (2 * t / (1 + t ^ 2)) ^ 2 - 1 = ((ctrT t).im * (2 * t / (1 + t ^ 2))) ^ 2 := by
    rw [mul_pow, h4]; field_simp
  unfold uT
  rw [this]
  exact sqrt_sq (mul_nonneg (by linarith) (by positivity))

theorem sin_le_one : 2 * t / (1 + t ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - t)]

theorem sin_ge : 0.98118 ≤ 2 * t / (1 + t ^ 2) := by
  have := t_lower h0
  rw [le_div_iff₀ (by positivity)]; nlinarith

theorem uT_sq : uT t ^ 2 = gammaStar ^ 2 * (2 * t / (1 + t ^ 2)) ^ 2 - 1 := by
  unfold uT
  apply sq_sqrt
  have h2 := sin_ge h0 h1
  have h3 := gammaStar_mem.1
  have h4 : 1.2886 * 0.98118 ≤ gammaStar * (2 * t / (1 + t ^ 2)) := mul_le_mul h3.le h2 (by norm_num) (by linarith)
  rw [← mul_pow]
  nlinarith

theorem uT_ge : 0.7736 ≤ uT t := by
  apply le_of_sq _ (show 0 ≤ uT t from sqrt_nonneg _)
  rw [uT_sq h0 h1]
  have h2 := sin_ge h0 h1
  have h3 := gammaStar_mem.1
  have h4 : 1.2886 * 0.98118 ≤ gammaStar * (2 * t / (1 + t ^ 2)) := mul_le_mul h3.le h2 (by norm_num) (by linarith)
  rw [← mul_pow]
  nlinarith

theorem uT_le : uT t ≤ 0.813 := by
  rw [uT_eq h0 h1]
  have h2 := ctr_im_le h0 h1
  have h3 := ctr_im_ge h0 h1
  have h4 := sin_le_one h0 h1
  have h5 := sin_ge h0 h1
  have h6 := gammaStar_mem.1
  calc _ ≤ 0.813 * 1 := mul_le_mul h2 h4 (by linarith) (by norm_num)
    _ = _ := by norm_num

theorem norm_ctrT : ‖ctrT t‖ = gammaStar := by
  have h := ctr_im_sq h0 h1
  have h3 := gammaStar_mem.1
  have : ‖ctrT t‖ ^ 2 = gammaStar ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, h]; simp only [ctrT]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 this

/-- Lemma "disk and circle" of the paper: the circle encloses the inner disk -/
theorem norm_disk : ‖(⟨1 / t, 1⟩ : ℂ) - ctrT t‖ ≤ gammaStar - 1 := by
  have hp := t_pos h0
  have h2 := ctr_im_sq h0 h1
  have h3 := ctr_im_ge h0 h1
  have h4 := iS_sq h0 h1
  apply norm_le_of_sq (by linarith [gammaStar_mem.1])
  have e : ((⟨1 / t, 1⟩ : ℂ) - ctrT t).re = (1 - t ^ 2) / (2 * t) := by
    simp only [ctrT, Complex.sub_re]; field_simp; ring
  rw [e, Complex.sub_im]
  simp only
  nlinarith

/-- `⟨e, c⟩ = cot θ + u`: both parts -/
theorem dir_ctr : (dirT t).re * (ctrT t).re + (dirT t).im * (ctrT t).im = (1 - t ^ 2) / (2 * t) + uT t := by
  have hp := t_pos h0
  rw [uT_eq h0 h1]
  simp only [dirT, ctrT]
  field_simp

theorem dir_sq : (dirT t).re ^ 2 + (dirT t).im ^ 2 = 1 := by
  simp only [dirT]; field_simp; ring

/-- Lemma "disk and circle" of the paper: the chord on the left line -/
theorem norm_left {m : ℝ} (hm : 0 ≤ m) (hm2 : m ≤ 2 * uT t + 1 / t - t) : ‖(m : ℂ) * dirT t - ctrT t‖ ≤ gammaStar := by
  have hp := t_pos h0
  have h2 := norm_ctrT h0 h1
  have h3 := dir_ctr h0 h1
  have h4 := dir_sq h0 h1
  have h5 : (ctrT t).re ^ 2 + (ctrT t).im ^ 2 = gammaStar ^ 2 := by
    rw [← h2, Complex.sq_norm, Complex.normSq_apply]; ring
  have h6 : 1 / t - t = 2 * ((1 - t ^ 2) / (2 * t)) := by field_simp
  apply norm_le_of_sq (by linarith [gammaStar_mem.1])
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have e : (m * (dirT t).re - (ctrT t).re) ^ 2 + (m * (dirT t).im - (ctrT t).im) ^ 2
      = gammaStar ^ 2 + m * (m - 2 * ((1 - t ^ 2) / (2 * t) + uT t)) := by
    linear_combination m ^ 2 * h4 + h5 - 2 * m * h3
  rw [e]
  nlinarith [mul_nonneg hm (by linarith : 0 ≤ 2 * ((1 - t ^ 2) / (2 * t) + uT t) - m)]

/-- Lemma "disk and circle" of the paper: the chord on the parallel line through `2 / sin θ` -/
theorem norm_right {m : ℝ} (hm : 0 ≤ m) (hm2 : m ≤ 2 * uT t + t - 1 / t) :
    ‖((1 / t + t : ℝ) : ℂ) + (m : ℂ) * dirT t - ctrT t‖ ≤ gammaStar := by
  have hp := t_pos h0
  have h2 := norm_ctrT h0 h1
  have h3 := dir_ctr h0 h1
  have h4 := dir_sq h0 h1
  have h5 : (ctrT t).re ^ 2 + (ctrT t).im ^ 2 = gammaStar ^ 2 := by
    rw [← h2, Complex.sq_norm, Complex.normSq_apply]; ring
  have h6 : 1 / t - t = 2 * ((1 - t ^ 2) / (2 * t)) := by field_simp
  have h7 : 1 / t + t = 2 * (ctrT t).re := by simp only [ctrT]; field_simp
  have h8 : (dirT t).re * (ctrT t).re = (1 - t ^ 2) / (2 * t) := by simp only [dirT, ctrT]; field_simp
  apply norm_le_of_sq (by linarith [gammaStar_mem.1])
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, h7]
  have e : (2 * (ctrT t).re + m * (dirT t).re - (ctrT t).re) ^ 2 + (0 + m * (dirT t).im - (ctrT t).im) ^ 2
      = gammaStar ^ 2 + m * (m - 2 * (uT t - (1 - t ^ 2) / (2 * t))) := by
    linear_combination m ^ 2 * h4 + h5 - 2 * m * h3 + 4 * m * h8
  rw [e]
  nlinarith [mul_nonneg hm (by linarith : 0 ≤ 2 * (uT t - (1 - t ^ 2) / (2 * t)) - m)]

end one

/-! ### two lines: `t ≤ t'` -/

section two
variable {t t' : ℝ} (h0 : sStar - kStar ≤ t) (h : t ≤ t') (h1 : t' ≤ 1)
include h0 h h1

theorem prod_ge : 2.81 ≤ (1 + t ^ 2) * (1 + t' ^ 2) := by
  have a := t_lower h0
  have b := t_lower (h0.trans h)
  have a2 : 1.6763 ≤ 1 + t ^ 2 := by nlinarith
  have b2 : 1.6763 ≤ 1 + t' ^ 2 := by nlinarith
  nlinarith [mul_le_mul a2 b2 (by norm_num) (by positivity)]

theorem sin_diff : 2 * t' / (1 + t' ^ 2) - 2 * t / (1 + t ^ 2) ≤ 0.231 * (t' - t) := by
  have a := t_lower h0
  have b := t_lower (h0.trans h)
  have p := prod_ge h0 h h1
  have e : 2 * t' / (1 + t' ^ 2) - 2 * t / (1 + t ^ 2) = 2 * (1 - t * t') / ((1 + t ^ 2) * (1 + t' ^ 2)) * (t' - t) := by
    field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem sin_mono : 2 * t / (1 + t ^ 2) ≤ 2 * t' / (1 + t' ^ 2) := by
  have a := t_lower h0
  have b := t_lower (h0.trans h)
  have e : 2 * t' / (1 + t' ^ 2) - 2 * t / (1 + t ^ 2) = 2 * (1 - t * t') / ((1 + t ^ 2) * (1 + t' ^ 2)) * (t' - t) := by
    field_simp; ring
  have : 0 ≤ 2 * (1 - t * t') / ((1 + t ^ 2) * (1 + t' ^ 2)) * (t' - t) :=
    mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by linarith)
  linarith

theorem uT_diff : uT t' - uT t ≤ 0.496 * (t' - t) := by
  have h2 := uT_sq h0 (h.trans h1)
  have h2' := uT_sq (h0.trans h) h1
  have h3 := uT_ge h0 (h.trans h1)
  have h3' := uT_ge (h0.trans h) h1
  have h4 := sin_diff h0 h h1
  have h5 := sin_mono h0 h h1
  have h6 := sin_le_one h0 (h.trans h1)
  have h6' := sin_le_one (h0.trans h) h1
  have h7 := sin_ge h0 (h.trans h1)
  have hg := gammaStar_mem
  set S := 2 * t / (1 + t ^ 2)
  set S' := 2 * t' / (1 + t' ^ 2)
  have e : (uT t' - uT t) * (uT t' + uT t) = gammaStar ^ 2 * ((S' - S) * (S' + S)) := by linear_combination h2' - h2
  have g2 : gammaStar ^ 2 ≤ 1.66075 := by nlinarith [hg.1, hg.2]
  have b1 : (S' - S) * (S' + S) ≤ 0.231 * (t' - t) * 2 :=
    mul_le_mul h4 (by linarith) (by linarith) (by nlinarith)
  have b2 : gammaStar ^ 2 * ((S' - S) * (S' + S)) ≤ 1.66075 * (0.231 * (t' - t) * 2) :=
    mul_le_mul g2 b1 (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  by_contra hc
  have hc := not_le.1 hc
  have b3 : 0.496 * (t' - t) * 1.5472 ≤ (uT t' - uT t) * (uT t' + uT t) :=
    mul_le_mul hc.le (by linarith) (by norm_num) (by nlinarith)
  have hd : t < t' := by
    rcases h.lt_or_eq with h | h
    · exact h
    · rw [h] at hc; norm_num at hc
  nlinarith

theorem dir_diff : ‖dirT t' - dirT t‖ ≤ 1.194 * (t' - t) := by
  have a := t_lower h0
  have b := t_lower (h0.trans h)
  have p := prod_ge h0 h h1
  apply norm_le_of_sq (by nlinarith)
  have e : (dirT t' - dirT t).re ^ 2 + (dirT t' - dirT t).im ^ 2 = 4 / ((1 + t ^ 2) * (1 + t' ^ 2)) * (t' - t) ^ 2 := by
    simp only [dirT, Complex.sub_re, Complex.sub_im]; field_simp; ring
  rw [e, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- the right foot -/
theorem norm_foot : ‖((1 / t + t' : ℝ) : ℂ) - ctrT t‖ ≤ gammaStar + 6.5 * (t' - t) := by
  have hp := t_pos h0
  have h2 := norm_right h0 (h.trans h1) le_rfl (by
    have h3 := uT_ge h0 (h.trans h1)
    have h4 := cot_le h0
    have h6 : 1 / t - t = 2 * ((1 - t ^ 2) / (2 * t)) := by field_simp
    linarith [kStar_lt])
  have e : ((1 / t + t' : ℝ) : ℂ) - ctrT t = (((1 / t + t : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * dirT t - ctrT t) + ((t' - t : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t' - t)]
  linarith

/-- the right valley -/
theorem norm_valley {m : ℝ} (hm : 0 ≤ m) (hm2 : m ≤ 2 * uT t' + t' - 1 / t') :
    ‖((1 / t + t' : ℝ) : ℂ) + (m : ℂ) * dirT t' - ctrT t‖ ≤ gammaStar + 6.5 * (t' - t) := by
  have hp := t_pos h0
  have hp' := t_pos (h0.trans h)
  have a := t_lower h0
  have a' := t_lower (h0.trans h)
  have h3 := uT_ge h0 (h.trans h1)
  have h3' := uT_le h0 (h.trans h1)
  have h4 := cot_le h0
  have h6 : 1 / t - t = 2 * ((1 - t ^ 2) / (2 * t)) := by field_simp
  have hk := kStar_lt
  have hd := uT_diff h0 h h1
  have hq := cot_nonneg h0 (h.trans h1)
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * uT t + t - 1 / t := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have g1 : g ≤ 1.626 := by linarith
  have hinv : 1 / t - 1 / t' ≤ 1.479 * (t' - t) := by
    have e : 1 / t - 1 / t' = 1 / (t * t') * (t' - t) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = min m g := ⟨_, rfl⟩
  have m1 : 0 ≤ m0 := by rw [hm0]; exact le_min hm g0
  have m2 : m0 ≤ g := by rw [hm0]; exact min_le_right _ _
  have m3 : m0 ≤ m := by rw [hm0]; exact min_le_left _ _
  have m4 : m - m0 ≤ 3.471 * (t' - t) := by
    rcases le_total m g with hh | hh
    · rw [hm0, min_eq_left hh]; linarith
    · rw [hm0, min_eq_right hh]; linarith
  have h2 := norm_right h0 (h.trans h1) m1 (by linarith)
  have e : ((1 / t + t' : ℝ) : ℂ) + (m : ℂ) * dirT t' - ctrT t = (((1 / t + t : ℝ) : ℂ) + (m0 : ℂ) * dirT t - ctrT t)
      + ((t' - t : ℝ) : ℂ) + ((m - m0 : ℝ) : ℂ) * dirT t' + (m0 : ℂ) * (dirT t' - dirT t) := by
    push_cast; ring
  have n1 : ‖dirT t'‖ ≤ 1 := norm_le_of_sq zero_le_one (by rw [dir_sq (h0.trans h) h1]; norm_num)
  have n2 := dir_diff h0 h h1
  have hh : 0 ≤ t' - t := by linarith
  rw [e]
  refine (norm_add₄_le ..).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hh, abs_of_nonneg (by linarith : 0 ≤ m - m0), abs_of_nonneg m1]
  have k1 : (m - m0) * ‖dirT t'‖ ≤ 3.471 * (t' - t) * 1 := mul_le_mul m4 n1 (norm_nonneg _) (by nlinarith)
  have k2 : m0 * ‖dirT t' - dirT t‖ ≤ 1.626 * (1.194 * (t' - t)) :=
    mul_le_mul (m2.trans g1) n2 (norm_nonneg _) (by norm_num)
  nlinarith

end two

/-- `TubeStmt` of `Assembly/Steps.lean`, written out -/
theorem tube : ∀ ε t t' : ℝ, 0 < ε → sStar - kStar ≤ t → t ≤ t' → t' ≤ 1 → 13 * (t' - t) ≤ ε →
  ‖(⟨1 / t, 1⟩ : ℂ) - ctrT t‖ ≤ gammaStar + ε / 2 - 1 ∧ ‖ctrT t‖ ≤ gammaStar + ε / 2 ∧
  (∀ l : ℝ, 0 ≤ l → l ≤ 2 * uT t - t → ‖((1 / t + l : ℝ) : ℂ) * dirT t - ctrT t‖ ≤ gammaStar + ε / 2) ∧
  ‖((1 / t + t' : ℝ) : ℂ) - ctrT t‖ ≤ gammaStar + ε / 2 ∧
  ∀ l : ℝ, 0 ≤ l → l ≤ 2 * uT t' - 1 / t' → ‖((1 / t + t' : ℝ) : ℂ) + ((t' + l : ℝ) : ℂ) * dirT t' - ctrT t‖ ≤ gammaStar + ε / 2 := by
  intro ε t t' hε h0 h h1 hs
  have hp := t_pos h0
  have hp' := t_pos (h0.trans h)
  refine ⟨by linarith [norm_disk h0 (h.trans h1)], by rw [norm_ctrT h0 (h.trans h1)]; linarith, fun l hl hl2 => ?_, ?_, fun l hl hl2 => ?_⟩
  · have := norm_left h0 (h.trans h1) (m := 1 / t + l) (by positivity) (by linarith)
    linarith
  · linarith [norm_foot h0 h h1]
  · have := norm_valley h0 h h1 (m := t' + l) (by linarith) (by linarith)
    linarith

/-! ### the angles (Lemma "valley angle" of the paper) -/

theorem tan_mono {x y : ℝ} (hx : 0 ≤ x) (hy : y < π / 2) (h : x ≤ y) : tan x ≤ tan y := by
  rcases h.lt_or_eq with h | rfl
  · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) hy h).le
  · exact le_rfl

theorem le_of_tan {x y : ℝ} (hx : x < π / 2) (hy : 0 ≤ y) (h : tan x ≤ tan y) : x ≤ y := by
  by_contra hc
  have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) hx (not_le.1 hc)
  linarith

/-- `tan 54° ≤ 1.3765` -/
theorem tan54_le : tan (3 * π / 10) ≤ 1.3765 := by
  have hpi := pi_pos
  have e : 3 * π / 10 = π / 2 - π / 5 := by ring
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc := cos_pi_div_five
  have h5 : √5 ≤ 2.2360680 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h50 : 0 ≤ √5 := sqrt_nonneg _
  have h55 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h1 := sin_sq_add_cos_sq (π / 5)
  rw [e, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, div_le_iff₀ hs]
  apply le_of_sq _ (by positivity)
  rw [mul_pow, (by linarith : sin (π / 5) ^ 2 = 1 - cos (π / 5) ^ 2), hc]
  nlinarith

theorem tan54_pos : 0 < tan (3 * π / 10) := tan_pos_of_pos_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])

/-- `tan 27° ≤ 0.52` -/
theorem tan27_le : tan (3 * π / 20) ≤ 0.52 := by
  have hpi := pi_pos
  have h1 : 0 < tan (3 * π / 20) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have h2 : tan (3 * π / 20) < 1 := by
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have h3 := tan54_le
  rw [(by ring : 3 * π / 10 = 2 * (3 * π / 20)), tan_two_mul, div_le_iff₀ (by nlinarith)] at h3
  nlinarith

/-- `tan 40° ≥ 0.82` -/
theorem tan40_ge : 0.82 ≤ tan (2 * π / 9) := by
  have hpi := pi_gt_d2
  have hpi2 := pi_lt_d2
  have a1 : 0.174 ≤ tan (π / 18) := by
    have := le_tan (x := π / 18) (by linarith) (by linarith); linarith
  have step : ∀ x a : ℝ, 0 < a → 0 < x → x < π / 4 → a ≤ tan x → 2 * a / (1 - a ^ 2) ≤ tan (2 * x) := by
    intro x a ha hx hx2 h
    have h2 : tan x < 1 := by
      rw [← tan_pi_div_four]
      exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hx2
    rw [tan_two_mul, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ tan x)]
  have a2 := step _ _ (by norm_num) (by linarith) (by linarith) a1
  have a2' : 0.358 ≤ tan (2 * (π / 18)) := le_trans (by norm_num) a2
  have a3 := step _ _ (by norm_num) (by linarith) (by linarith) a2'
  rw [(by ring : 2 * π / 9 = 2 * (2 * (π / 18)))]
  exact le_trans (by norm_num) a3

/-- the inequality of Lemma "valley angle" of the paper -/
theorem valley_core {t : ℝ} (h0 : sStar - kStar ≤ t) (h1 : t ≤ 1) :
    (2 * uT t - 1 / t) * (2 * uT t - t) < 1 ∧
    tan (3 * π / 10) ≤ ((2 * uT t - 1 / t) + (2 * uT t - t)) / (1 - (2 * uT t - 1 / t) * (2 * uT t - t)) := by
  have hp := t_pos h0
  have a := t_lower h0
  have hu := uT_ge h0 h1
  have hu' := uT_le h0 h1
  have hT := tan54_le
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 / t + t := ⟨_, rfl⟩
  have s1 : 2 ≤ σ := by
    have : σ - 2 = (1 - t) ^ 2 / t := by rw [hσ]; field_simp; ring
    have h2 : 0 ≤ (1 - t) ^ 2 / t := by positivity
    linarith
  have s2 : σ ≤ 2.0384 := by
    have : 1 / t ≤ 2.0384 - t := by rw [div_le_iff₀ hp]; nlinarith
    linarith
  set u := uT t
  have e : 1 - (2 * u - 1 / t) * (2 * u - t) = 2 * u * (σ - 2 * u) := by rw [hσ]; field_simp; ring
  have p : 0 < 2 * u * (σ - 2 * u) := mul_pos (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  rw [e, le_div_iff₀ p]
  have k1 := mul_le_mul_of_nonneg_right hT p.le
  have k2 : 1.3765 * (2 * u * (σ - 2 * u)) ≤ 1.3765 * (2 * u * (2.0384 - 2 * u)) - 2.753 * u * (2.0384 - σ) := by linarith
  have k3 : 0 ≤ 4 * u - 2.0384 - 1.3765 * (2 * u * (2.0384 - 2 * u)) := by nlinarith
  have k4 : 0 ≤ u * (2.0384 - σ) := mul_nonneg (by linarith) (by linarith)
  have e2 : (2 * u - 1 / t) + (2 * u - t) = 4 * u - σ := by rw [hσ]; ring
  rw [e2]
  nlinarith

/-- the angle `β̄` of a valley, seen from the inner disk on its right -/
noncomputable def betaT (t : ℝ) : ℝ := arctan (2 * uT t - t)

theorem betaT_spec {t : ℝ} (h0 : sStar - kStar ≤ t) (h1 : t ≤ 1) :
    3 * π / 20 ≤ betaT t ∧ betaT t ≤ 2 * π / 9 ∧ tan (betaT t) = 2 * uT t - t ∧ tan (3 * π / 10 - betaT t) ≤ 2 * uT t - 1 / t := by
  have hpi := pi_pos
  have a := t_lower h0
  have hu := uT_ge h0 h1
  have hu' := uT_le h0 h1
  have ht : tan (betaT t) = 2 * uT t - t := tan_arctan _
  have b1 : 3 * π / 20 ≤ betaT t := by
    apply le_of_tan (by linarith) (show 0 ≤ betaT t from arctan_nonneg.2 (by linarith))
    rw [ht]; linarith [tan27_le]
  refine ⟨b1, ?_, ht, ?_⟩
  · apply le_of_tan (show betaT t < π / 2 from arctan_lt_pi_div_two _) (by linarith)
    rw [ht]; linarith [tan40_ge]
  · obtain ⟨c1, c2⟩ := valley_core h0 h1
    have h3 := arctan_strictMono.monotone c2
    rw [← arctan_add c1, arctan_tan (by linarith) (by linarith)] at h3
    have h4 : 3 * π / 10 - betaT t ≤ arctan (2 * uT t - 1 / t) := by unfold betaT; linarith
    have hα : 0 ≤ 3 * π / 10 - betaT t := by
      have : betaT t ≤ 2 * π / 9 := by
        apply le_of_tan (show betaT t < π / 2 from arctan_lt_pi_div_two _) (by linarith)
        rw [ht]; linarith [tan40_ge]
      linarith
    have := tan_mono hα (arctan_lt_pi_div_two _) h4
    rwa [tan_arctan] at this

/-- at the middle of the side both angles are `27°` -/
theorem mid_spec : tan (3 * π / 20) ≤ 2 * uT 1 - 1 := by
  have h0 : sStar - kStar ≤ 1 := by linarith [tStar_mem.2]
  linarith [uT_ge h0 le_rfl, tan27_le]

/-! ### the angle `θ = 2 arctan t` -/

theorem exp_two_arctan (t : ℝ) : Complex.exp ((2 * arctan t : ℝ) * Complex.I) = dirT t := by
  have h : (0:ℝ) < 1 + t ^ 2 := by positivity
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt h.le
  have hs0 : √(1 + t ^ 2) ≠ 0 := (sqrt_pos.2 h).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]
    rw [cos_two_mul, cos_sq_arctan]; field_simp; ring
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]
    rw [sin_two_mul, sin_arctan, cos_arctan]; field_simp; rw [hs]; ring

/-- `78.5° < θ ≤ 90°` -/
theorem theta_mem {t : ℝ} (h0 : sStar - kStar ≤ t) (h1 : t ≤ 1) : 2 * arctan t ∈ Set.Icc (π / 2 - 0.2) (π / 2) := by
  have hp := t_pos h0
  have a := t_lower h0
  constructor
  · -- `arctan 1 - arctan t = arctan ((1-t)/(1+t)) ≤ (1-t)/(1+t)`
    have h2 := arctan_add (x := t) (y := (1 - t) / (1 + t)) (by
      rw [mul_div_assoc', div_lt_one (by linarith)]; nlinarith)
    have e : (t + (1 - t) / (1 + t)) / (1 - t * ((1 - t) / (1 + t))) = 1 := by
      have : (0:ℝ) < 1 + t ^ 2 := by positivity
      rw [div_eq_one_iff_eq]
      · field_simp; ring
      · have : 1 - t * ((1 - t) / (1 + t)) = (1 + t ^ 2) / (1 + t) := by field_simp; ring
        rw [this]; positivity
    rw [e, arctan_one] at h2
    have h3 := arctan_le_self (x := (1 - t) / (1 + t)) (div_nonneg (by linarith) (by linarith))
    have h4 : (1 - t) / (1 + t) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · have := arctan_strictMono.monotone h1
    rw [arctan_one] at this
    linarith

end RoundLean.Chain
