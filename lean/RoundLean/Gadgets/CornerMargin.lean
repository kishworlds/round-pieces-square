/-
The corner gadget: ratios and margins of all cells (Lemma "corner"(i) of the paper).
Near cells: certified powers and integer checks.  Far cells: the distortion lemma at distance at least 12.
-/
import RoundLean.Gadgets.CornerPositions

open Metric Set

namespace RoundLean

/-! ### approximate positions -/

/-- `e^{54° i}` in units of `10⁻¹⁸` -/
def E54 : ℤ × ℤ := (587785252292473129, 809016994374947424)

theorem e54_near : ‖e54 - ⟨587785252292473129 / 10 ^ 18, 809016994374947424 / 10 ^ 18⟩‖ ≤ 1 / 10 ^ 16 := by
  have h := powOk_sound (q := 10) (Or.inr rfl) (m := 3) (X := 1) (Y := 1) (N := 2) (k := 1) (l := 10 ^ 18) (K := 5 * 10 ^ 16)
    (p := E54) (by decide +kernel)
  have hz : (⟨((1:ℤ):ℝ) / ((2:ℤ):ℝ), ((1:ℤ):ℝ) * √((3:ℤ):ℝ) / ((2:ℤ):ℝ)⟩ : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  have hpi := Real.pi_pos
  have h1 : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) ^ ((((10:ℕ) : ℂ) - 1) / ((10:ℕ) : ℂ)) = e54 := by
    have him : ((Real.pi / 3 : ℝ) * Complex.I).im = Real.pi / 3 := by simp
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith), e54]
    congr 1; push_cast; ring
  rw [hz, h1] at h
  have h2 : (((((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) : ℝ)) : ℂ) * ⟨(E54.1 : ℝ), (E54.2 : ℝ)⟩
      = ⟨587785252292473129 / 10 ^ 18, 809016994374947424 / 10 ^ 18⟩ := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, E54]; push_cast; ring
    · simp only [Complex.im_ofReal_mul, E54]; push_cast; ring
  rw [h2] at h
  refine h.trans ?_
  have h3 : ‖(⟨(E54.1 : ℝ), (E54.2 : ℝ)⟩ : ℂ)‖ ≤ 2 * 10 ^ 18 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [E54]; norm_num
  have h4 : 1 / (((5 * 10 ^ 16 : ℤ)) : ℝ) * (((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) * ‖(⟨(E54.1 : ℝ), (E54.2 : ℝ)⟩ : ℂ)‖)
      ≤ 1 / (((5 * 10 ^ 16 : ℤ)) : ℝ) * (((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) * (2 * 10 ^ 18)) := by gcongr
  refine h4.trans ?_
  push_cast; norm_num

/-- `(m, X, Y, N)` with `flat position = (X + Y √m i)/N`; `m = 0` when the vertex has no flat position in this form -/
def CV.fi : CV → ℤ × ℤ × ℤ × ℤ
  | foot .one k => (1, 1500000000 + 2000000000 * k, 0, 1000000000)
  | ridge .one k => (1, 1500000000 + 2000000000 * k, 1543689013, 1000000000)
  | eaveL .one k => (1, 2204402257 + 2000000000 * k, 2000000000, 1000000000)
  | eaveR .one k => (1, 2795597743 + 2000000000 * k, 2000000000, 1000000000)
  | up a b =>
    if 5 ≤ a then
      if 5 ≤ b then (3, 6 * a - 3 * b + 3, 3 * b + 1, 6)
      else if b = 3 then (1, if a % 2 = 1 then 1000000000 * a - 985740576 else 1000000000 * a - 1014259424, 2627599354, 1000000000)
      else if b = 4 then (1, 1000000000 * a - 1500000000, if a % 2 = 1 then 3656120816 else 3628763578, 1000000000)
      else (0, 0, 0, 0)
    else (0, 0, 0, 0)
  | dn a b =>
    if 5 ≤ a then
      if 5 ≤ b then (3, 6 * a - 3 * b, 3 * b + 2, 6)
      else if b = 3 then (1, 1000000000 * a - 1500000000, if a % 2 = 1 then 2863098566 else 2955671401, 1000000000)
      else if b = 4 then (1, if a % 2 = 1 then 1000000000 * a - 1988114709 else 1000000000 * a - 2011885291, 3890369255, 1000000000)
      else (0, 0, 0, 0)
    else (0, 0, 0, 0)
  | _ => (0, 0, 0, 0)

theorem CV.fi_sound {v : CV} (h : v.fi.1 ≠ 0) :
    v.flat = ⟨(v.fi.2.1 : ℝ) / (v.fi.2.2.2 : ℝ), (v.fi.2.2.1 : ℝ) * √(v.fi.1 : ℝ) / (v.fi.2.2.2 : ℝ)⟩ := by
  rcases v with _ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp [fi] at h
  · apply Complex.ext <;> simp [flat, strip, SV.pos, fi]; ring
  · simp [fi] at h
  · apply Complex.ext <;> simp [flat, strip, SV.pos, fi]
    · ring
    · norm_num
  · simp [fi] at h
  · apply Complex.ext <;> simp [flat, strip, SV.pos, fi]
    · ring
    · norm_num
  · simp [fi] at h
  · apply Complex.ext <;> simp [flat, strip, SV.pos, fi]
    · ring
    · norm_num
  · simp [fi] at h
  · have ha : 5 ≤ a := by by_contra hc; simp [fi, hc] at h
    rw [flat_up ha]
    by_cases hb : 5 ≤ b
    · rw [strip_regular_up a b hb, inv_two_sqrt3]
      simp only [fi, ha, hb, ite_true]
      apply Complex.ext <;> simp [omega] <;> ring
    by_cases h3 : b = 3
    · subst h3
      have hp : ((a : ℤ) % 2 = 1) ↔ (a % 2 = 1) := by omega
      by_cases h5 : a % 2 = 1
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 3) by norm_num, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 3) by norm_num, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
    by_cases h4 : b = 4
    · subst h4
      have hp : ((a : ℤ) % 2 = 1) ↔ (a % 2 = 1) := by omega
      by_cases h5 : a % 2 = 1
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 4) by norm_num, h3, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 4) by norm_num, h3, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
    · simp [fi, ha, hb, h3, h4] at h
  · have ha : 5 ≤ a := by by_contra hc; simp [fi, hc] at h
    rw [flat_dn ha]
    by_cases hb : 5 ≤ b
    · rw [strip_regular_dn a b hb, inv_sqrt3]
      simp only [fi, ha, hb, ite_true]
      apply Complex.ext <;> simp [omega] <;> ring
    by_cases h3 : b = 3
    · subst h3
      have hp : ((a : ℤ) % 2 = 1) ↔ (a % 2 = 1) := by omega
      by_cases h5 : a % 2 = 1
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 3) by norm_num, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 3) by norm_num, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
    by_cases h4 : b = 4
    · subst h4
      have hp : ((a : ℤ) % 2 = 1) ↔ (a % 2 = 1) := by omega
      by_cases h5 : a % 2 = 1
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 4) by norm_num, h3, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
      · simp only [fi, ha, h5, ite_true, show ¬ (5 ≤ 4) by norm_num, h3, ite_false, strip, SV.pos, hp]
        apply Complex.ext <;> simp <;> norm_num; ring
    · simp [fi, ha, hb, h3, h4] at h

/-- `e^{108° i}` in units of `10⁻³⁶` -/
def E108 : ℤ × ℤ := (E54.1 * E54.1 - E54.2 * E54.2, 2 * (E54.1 * E54.2))

/-- integer check: `p` is within `50·10⁻⁹` of the position of `v` -/
def CV.near (v : CV) (p : ℤ × ℤ) : Bool :=
  if v = tip then decide ((p.1 * 10 ^ 18 + 368951471 * E54.1).natAbs + (p.2 * 10 ^ 18 + 368951471 * E54.2).natAbs ≤ 10 ^ 19)
  else match v.tab with
    | some q => decide (p = q)
    | none => match v.mirror.tab with
      | some q => decide ((p.1 * 10 ^ 36 - (E108.1 * q.1 + E108.2 * q.2)).natAbs
            + (p.2 * 10 ^ 36 - (E108.2 * q.1 - E108.1 * q.2)).natAbs ≤ 40 * 10 ^ 36)
          && decide (q.1.natAbs + q.2.natAbs ≤ 10 ^ 11)
      | none => powOk 10 v.fi.1 v.fi.2.1 v.fi.2.2.1 v.fi.2.2.2 9 10000000000 400000000 p && decide (p.1 + p.2 ≤ 20000000000)

theorem natAbs_real (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

theorem CV.near_sound {v : CV} {p : ℤ × ℤ} (h : v.near p = true) : ‖v.pos - ipt p‖ ≤ 50 / 10 ^ 9 := by
  have h54 := e54_near
  set E : ℂ := ⟨587785252292473129 / 10 ^ 18, 809016994374947424 / 10 ^ 18⟩ with hE
  have hEn : ‖E‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [hE]; norm_num
  unfold near at h
  unfold pos
  by_cases hv : v = tip
  · rw [ite_eq_left hv] at h ⊢
    simp only [decide_eq_true_eq] at h
    have h1 : (|(p.1 * 10 ^ 18 + 368951471 * E54.1 : ℝ)| + |(p.2 * 10 ^ 18 + 368951471 * E54.2 : ℝ)|) ≤ 10 ^ 19 := by
      have := (Nat.cast_le (α := ℝ)).2 h
      rw [Nat.cast_add, natAbs_real, natAbs_real] at this
      push_cast at this; norm_num at this ⊢; exact this
    have e : -0.368951471 * e54 - ipt p = -0.368951471 * (e54 - E) + (-0.368951471 * E - ipt p) := by ring
    have h2 : ‖(-0.368951471 : ℂ) * (e54 - E)‖ ≤ 1 / 10 ^ 9 := by
      rw [norm_mul, norm_neg, show (0.368951471 : ℂ) = ((0.368951471 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      have : ‖(0.368951471 : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs]; norm_num
      calc _ ≤ 1 * (1 / 10 ^ 16 : ℝ) := mul_le_mul this h54 (norm_nonneg _) one_pos.le
        _ ≤ _ := by norm_num
    have h3 : ‖-0.368951471 * E - ipt p‖ ≤ 10 / 10 ^ 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have k1 : (-0.368951471 * E - ipt p).re = -(p.1 * 10 ^ 18 + 368951471 * E54.1 : ℝ) / 10 ^ 27 := by
        rw [show (-0.368951471 : ℂ) = ((-0.368951471 : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.re_ofReal_mul]
        simp only [hE, ipt, E54]; push_cast; ring
      have k2 : (-0.368951471 * E - ipt p).im = -(p.2 * 10 ^ 18 + 368951471 * E54.2 : ℝ) / 10 ^ 27 := by
        rw [show (-0.368951471 : ℂ) = ((-0.368951471 : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.im_ofReal_mul]
        simp only [hE, ipt, E54]; push_cast; ring
      rw [k1, k2, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos (show (0:ℝ) < 10 ^ 27 by positivity), ← add_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans (by norm_num))
  rw [ite_eq_right hv] at h ⊢
  rcases h3 : v.tab with _ | q
  · rcases h4 : v.mirror.tab with _ | q
    · -- a certified power
      simp only [h3, h4, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h5, h6⟩ := h
      have hm : v.fi.1 ≠ 0 := by
        intro h0
        unfold powOk at h5
        simp [h0] at h5
      have h7 := powOk_sound (Or.inr rfl) h5
      rw [← CV.fi_sound hm] at h7
      have hp1 : 0 < p.1 ∧ 0 ≤ p.2 := by
        unfold powOk at h5
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
        exact ⟨h5.1.1.1.1.2, h5.1.1.1.2⟩
      have hP : ‖(⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ)‖ ≤ 20000000000 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have a1 : (0:ℝ) < p.1 := by exact_mod_cast hp1.1
        have a2 : (0:ℝ) ≤ p.2 := by exact_mod_cast hp1.2
        simp only
        rw [abs_of_pos a1, abs_of_nonneg a2]
        exact_mod_cast h6
      have e1 : ((((10:ℕ) : ℂ) - 1) / ((10:ℕ) : ℂ)) = 9 / 10 := by push_cast; norm_num
      rw [e1] at h7
      have e2 : (10 / 9 : ℂ) * v.flat ^ (9 / 10 : ℂ) - ipt p = ((10 / 9 : ℝ) : ℂ) * (v.flat ^ (9 / 10 : ℂ)
          - (((((9:ℤ):ℝ) / ((10000000000 : ℤ) : ℝ) : ℝ)) : ℂ) * ⟨(p.1 : ℝ), (p.2 : ℝ)⟩) := by
        have : ipt p = ((10 / 9 : ℝ) : ℂ) * ((((((9:ℤ):ℝ) / ((10000000000 : ℤ) : ℝ) : ℝ)) : ℂ) * ⟨(p.1 : ℝ), (p.2 : ℝ)⟩) := by
          apply Complex.ext
          · simp only [Complex.re_ofReal_mul, ipt]; push_cast; ring
          · simp only [Complex.im_ofReal_mul, ipt]; push_cast; ring
        rw [this]; push_cast; ring
      simp only
      rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      push_cast at h7 ⊢
      nlinarith
    · -- the mirror image of a row of the table
      simp only [h3, h4, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h5, h6⟩ := h
      have h5r : |(p.1 * 10 ^ 36 - (E108.1 * q.1 + E108.2 * q.2) : ℝ)| + |(p.2 * 10 ^ 36 - (E108.2 * q.1 - E108.1 * q.2) : ℝ)|
          ≤ 40 * 10 ^ 36 := by
        have := (Nat.cast_le (α := ℝ)).2 h5
        rw [Nat.cast_add, natAbs_real, natAbs_real] at this
        push_cast at this; norm_num at this ⊢; exact this
      have h6r : |(q.1 : ℝ)| + |(q.2 : ℝ)| ≤ 10 ^ 11 := by
        have := (Nat.cast_le (α := ℝ)).2 h6
        rw [Nat.cast_add, natAbs_real, natAbs_real] at this
        push_cast at this; norm_num at this ⊢; exact this
      have hq : ‖(starRingEnd ℂ) (ipt q)‖ ≤ 100 := by
        rw [Complex.norm_conj]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [ipt]
        rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 10 ^ 9 by positivity), ← add_div, div_le_iff₀ (by positivity)]
        linarith
      have h7 : ‖e108 - E * E‖ ≤ 3 / 10 ^ 16 := by
        have e : e108 - E * E = (e54 - E) * (e54 + E) := by rw [← e54_sq]; ring
        have h8 : ‖e54‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [e, norm_mul]
        calc _ ≤ (1 / 10 ^ 16 : ℝ) * 3 := mul_le_mul h54 ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h9 : ‖E * E * (starRingEnd ℂ) (ipt q) - ipt p‖ ≤ 40 / 10 ^ 9 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have k1 : (E * E * (starRingEnd ℂ) (ipt q) - ipt p).re
            = -(p.1 * 10 ^ 36 - (E108.1 * q.1 + E108.2 * q.2) : ℝ) / 10 ^ 45 := by
          simp only [hE, ipt, E54, E108, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          push_cast; ring
        have k2 : (E * E * (starRingEnd ℂ) (ipt q) - ipt p).im
            = -(p.2 * 10 ^ 36 - (E108.2 * q.1 - E108.1 * q.2) : ℝ) / 10 ^ 45 := by
          simp only [hE, ipt, E54, E108, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          push_cast; ring
        rw [k1, k2, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos (show (0:ℝ) < 10 ^ 45 by positivity), ← add_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e : mir108 (ipt q) - ipt p = (e108 - E * E) * (starRingEnd ℂ) (ipt q)
          + (E * E * (starRingEnd ℂ) (ipt q) - ipt p) := by unfold mir108; ring
      simp only
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul h7 hq (norm_nonneg _) (by positivity)
      calc _ ≤ 3 / 10 ^ 16 * 100 + 40 / 10 ^ 9 := add_le_add this h9
        _ ≤ _ := by norm_num
  · simp only [h3, decide_eq_true_eq] at h
    simp only [h, sub_self, norm_zero]
    positivity

/-! ### near cells -/

/-- the check of one near cell: approximate vertices, ratio `≤ 1.27273`, and ratio `≤ 1.2885` with the margin `1/1000` -/
def nearOk (x : CC × Shape) : Bool :=
  Nat.beq x.2.p.length x.1.verts.length && (x.1.verts.zip x.2.p).all (fun y => y.1.near y.2)
  && x.2.ok 127273 100000 50 && x.2.ok 12885 10000 (50 + (x.2.R + 50) / 1000 + 1)

theorem near_ok : GD.near.all nearOk = true := by decide +kernel

theorem near_margin {x : CC × Shape} (hx : x ∈ GD.near) :
    Margin 0 (127273 / 100000) x.1.poly ∧ Margin (1 / 1000) (12885 / 10000) x.1.poly := by
  have h := List.all_eq_true.1 near_ok x hx
  unfold nearOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hc : Close (50 / 10 ^ 9) x.2.pts x.1.poly := by
    apply close_of_forall₂ (by positivity)
    rw [List.forall₂_iff_get]
    refine ⟨by unfold CC.poly; rw [List.length_map, h1], fun i hi hi' => ?_⟩
    unfold CC.poly at hi' ⊢
    rw [List.length_map] at hi'
    simp only [List.get_eq_getElem, List.getElem_map]
    apply CV.near_sound
    refine h2 (x.1.verts[i], x.2.p[i]) ?_
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  constructor
  · have := Shape.margin h3 (μ := 0) le_rfl hc (by norm_num)
    exact this.mono (by norm_num)
  · have hR : (x.2.R : ℝ) + 50 ≤ 1000 * (((x.2.R + 50) / 1000 : ℤ) : ℝ) + 1000 := by
      have : x.2.R + 50 ≤ 1000 * ((x.2.R + 50) / 1000) + 1000 := by omega
      exact_mod_cast this
    have := Shape.margin h4 (μ := 1 / 1000) (by norm_num) hc (by
      push_cast
      rw [← add_div, div_mul_div_comm, one_mul, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    exact this.mono (by norm_num)

end RoundLean
