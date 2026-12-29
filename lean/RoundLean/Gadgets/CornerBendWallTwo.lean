/-
The bend of the boundary of the corner gadget at the first foot of wall 2 (Lemma "corner"(iv) of the paper): the mirror image of `corner_bend`.
-/
import RoundLean.Gadgets.CornerFeet

open Set

namespace RoundLean

theorem tip_mirror : mir108 CV.tip.pos = CV.tip.pos := by
  have h : e108 * (starRingEnd ℂ) e54 = e54 := by
    rw [← e54_sq, mul_assoc, mul_conj_of_norm (show ‖e54‖ = 1 from Complex.norm_exp_ofReal_mul_I _), mul_one]
  have e : CV.tip.pos = ((-0.368951471 : ℝ) : ℂ) * e54 := by unfold CV.pos; rw [ite_eq_left rfl]; push_cast; ring
  rw [e, mir108, map_mul, Complex.conj_ofReal]
  linear_combination ((-0.368951471 : ℝ) : ℂ) * h

/-- a reflection changes the sign of the cross product -/
theorem cross_mir108 (a b c : ℂ) : cross (mir108 a) (mir108 b) (mir108 c) = -cross a b c := by
  have h : e108.re * e108.re + e108.im * e108.im = 1 := by
    have := Complex.sq_norm e108
    rw [norm_e108, Complex.normSq_apply] at this
    linarith
  unfold cross mir108
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination (-((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re))) * h

/-- **Lemma "corner"(iv) of the paper** for wall 2: at its first foot the boundary (second foot, first foot, corner vertex) turns to the right; the edge from
the corner vertex makes an angle between 0 and 10° with the wall, on the outer side -/
theorem corner_bend_two :
    cross (CV.foot .two 1).pos (CV.foot .two 0).pos CV.tip.pos < 0 ∧
    (((CV.foot .two 0).pos - CV.tip.pos) / e108).arg ∈ Ioo (-(Real.pi / 18)) 0 := by
  obtain ⟨h1, h2, h3⟩ := corner_bend
  have f : ∀ k, (CV.foot .two k).pos = mir108 (CV.foot .one k).pos := fun k => pos_mirror (v := .foot .one k) trivial
  constructor
  · have h4 := cross_mir108 CV.tip.pos (CV.foot .one 0).pos (CV.foot .one 1).pos
    rw [tip_mirror, ← f, ← f] at h4
    have h5 : cross (CV.foot .two 1).pos (CV.foot .two 0).pos CV.tip.pos
        = -cross CV.tip.pos (CV.foot .two 0).pos (CV.foot .two 1).pos := by unfold cross; ring
    rw [h5, h4]; linarith
  · have he : e108 ≠ 0 := norm_pos_iff.1 (by rw [norm_e108]; norm_num)
    have h4 : ((CV.foot .two 0).pos - CV.tip.pos) / e108 = (starRingEnd ℂ) ((CV.foot .one 0).pos - CV.tip.pos) := by
      conv_lhs => rw [← tip_mirror]
      rw [f, mir108, mir108, map_sub]
      field_simp
    have h5 : ((CV.foot .one 0).pos - CV.tip.pos).arg ≠ Real.pi := by linarith [Real.pi_pos]
    rw [h4, Complex.arg_conj, ite_eq_right h5]
    constructor <;> linarith

end RoundLean
