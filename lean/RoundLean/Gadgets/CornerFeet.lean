/-
The corner gadget: the feet and the bend of the boundary at wall 1 (Lemma "corner"(iii), (iv) of the paper).
-/
import RoundLean.Gadgets.CornerFar

open Set

namespace RoundLean

theorem foot_far {k : ℕ} (hk : 3 ≤ k) : (CV.foot .one k).pos = ((10 / 9 * (3 / 2 + 2 * k) ^ (9 / 10 : ℝ) : ℝ) : ℂ) := by
  have h : (CV.foot .one k).IsFar := by
    refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]; omega
  rw [h.pos_eq]
  have e : (3 / 2 + (CV.foot .one k).toSV.pos : ℂ) = ((3 / 2 + 2 * k : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [CV.toSV, SV.pos]
  rw [e, show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity)]
  push_cast; ring

/-- the distance of the feet from the origin -/
noncomputable def footR (k : ℕ) : ℝ := (CV.foot .one k).pos.re

theorem foot_tab : (CV.foot .one 0).pos = ⟨1.609423544, 0⟩ ∧ (CV.foot .one 1).pos = ⟨3.445516426, 0⟩ ∧
    (CV.foot .one 2).pos = ⟨5.142721556, 0⟩ := by
  have h0 : (CV.foot .one 0).tab = some (1609423544, 0) := by decide +kernel
  have h1 : (CV.foot .one 1).tab = some (3445516426, 0) := by decide +kernel
  have h2 : (CV.foot .one 2).tab = some (5142721556, 0) := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · unfold CV.pos; rw [ite_eq_right (by simp), h0]; simp only [ipt]; congr 1 <;> norm_num
  · unfold CV.pos; rw [ite_eq_right (by simp), h1]; simp only [ipt]; congr 1 <;> norm_num
  · unfold CV.pos; rw [ite_eq_right (by simp), h2]; simp only [ipt]; congr 1 <;> norm_num

/-- **Lemma "corner"(iii) of the paper**: the feet of wall 1 lie on the ray `arg z = 0`, in order of increasing distance from the origin, and those
of wall 2 in the same way on the ray `arg z = 108°` -/
theorem corner_feet : (∀ k, (CV.foot .one k).pos = (footR k : ℂ)) ∧ (∀ k, (CV.foot .two k).pos = footR k * e108) ∧
    0 < footR 0 ∧ StrictMono footR := by
  obtain ⟨h0, h1, h2⟩ := foot_tab
  have r0 : footR 0 = 1.609423544 := by unfold footR; rw [h0]
  have r1 : footR 1 = 3.445516426 := by unfold footR; rw [h1]
  have r2 : footR 2 = 5.142721556 := by unfold footR; rw [h2]
  have hr : ∀ k, (CV.foot .one k).pos = (footR k : ℂ) := by
    intro k
    rcases Nat.lt_or_ge k 3 with hk | hk
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [r0, h0]; apply Complex.ext <;> simp
      · rw [r1, h1]; apply Complex.ext <;> simp
      · rw [r2, h2]; apply Complex.ext <;> simp
    · unfold footR; rw [foot_far hk, Complex.ofReal_re]
  have r3 : 6 < footR 3 := by
    have h := CV.near_sound (v := .foot .one 3) (p := (6812595881, 0)) (by decide +kernel)
    have h' := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
    rw [Complex.sub_re] at h'
    unfold footR
    simp only [ipt] at h'
    push_cast at h'
    norm_num at h' ⊢
    linarith
  refine ⟨hr, fun k => ?_, by rw [r0]; norm_num, strictMono_nat_of_lt_succ fun k => ?_⟩
  · have h := pos_mirror (v := .foot .one k) trivial
    rw [show (CV.foot .one k).mirror = .foot .two k from rfl, hr k, mir108, Complex.conj_ofReal, mul_comm] at h
    exact h
  · rcases Nat.lt_or_ge k 3 with hk | hk
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [r0, show 0 + 1 = 1 from rfl, r1]; norm_num
      · rw [r1, show 1 + 1 = 2 from rfl, r2]; norm_num
      · rw [r2, show 2 + 1 = 3 from rfl]; linarith
    · unfold footR
      rw [foot_far hk, foot_far (show 3 ≤ k + 1 by omega), Complex.ofReal_re, Complex.ofReal_re]
      have : ((3:ℝ) / 2 + 2 * k) ^ (9 / 10 : ℝ) < (3 / 2 + 2 * ((k + 1 : ℕ) : ℝ)) ^ (9 / 10 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by push_cast; linarith) (by norm_num)
      linarith

/-- **Lemma "corner"(iv) of the paper**: at the first foot of wall 1 the boundary (corner vertex, first foot, second foot) turns to the right, so
that the angle of the gadget is greater than 180°; the edge before it makes an angle between 0 and 10° with the wall.
(Wall 2 is the mirror image, `pos_mirror`.) -/
theorem corner_bend :
    cross CV.tip.pos (CV.foot .one 0).pos (CV.foot .one 1).pos < 0 ∧
    ((CV.foot .one 0).pos - CV.tip.pos).arg ∈ Ioo 0 (Real.pi / 18) := by
  obtain ⟨h0, h1, _⟩ := foot_tab
  have ht := CV.near_sound (v := .tip) (p := (-216864233, -298488010)) (by decide +kernel)
  have a1 := abs_le.1 ((Complex.abs_re_le_norm _).trans ht)
  have a2 := abs_le.1 ((Complex.abs_im_le_norm _).trans ht)
  rw [Complex.sub_re] at a1
  rw [Complex.sub_im] at a2
  simp only [ipt] at a1 a2
  push_cast at a1 a2
  set x := CV.tip.pos.re
  set y := CV.tip.pos.im
  have b1 : -0.2169 < x ∧ x < -0.2168 := by constructor <;> norm_num at a1 ⊢ <;> linarith
  have b2 : -0.2985 < y ∧ y < -0.2984 := by constructor <;> norm_num at a2 ⊢ <;> linarith
  constructor
  · rw [h0, h1]; unfold cross; simp only
    norm_num
    nlinarith [b2.2]
  · set u := (CV.foot .one 0).pos - CV.tip.pos with hu
    have u1 : u.re = 1.609423544 - x := by rw [hu, Complex.sub_re, h0]
    have u2 : u.im = -y := by rw [hu, Complex.sub_im, h0]; ring
    have hre : 0 < u.re := by rw [u1]; norm_num; linarith
    have him : 0 < u.im := by rw [u2]; linarith
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_, ?_⟩
    · have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
    · refine (arg_le_div him.le hre).trans_lt ((div_lt_iff₀ hre).2 ?_)
      have := Real.pi_gt_three
      rw [u1, u2]
      norm_num
      nlinarith

end RoundLean
