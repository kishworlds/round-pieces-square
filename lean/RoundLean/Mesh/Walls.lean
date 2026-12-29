/-
The walls, measured by length.  `Θ` is the angle on the circle as a function of the length along the axis, counted
from the point 1 (`ξ = ∞`); the walls are the intervals between the numbers `aw p j`.
-/
import RoundLean.BoundaryPieces.HeadParameter
import RoundLean.FlatSurface.WallLength
import RoundLean.FlatSurface.WallStatement

open Metric Set Filter Topology MeasureTheory

namespace RoundLean.Assembly.Walls

variable {K : ℕ}

/-! ### 1. points inside a wall -/

section len
variable {p : Par K}

/-- a point inside a wall is not a corner -/
theorem onWall_ne_corner (hp : Surface.IsParam p) {j : ℕ} {w : ℂ} {s : ℝ} (h : OnWall p j w s) (i : Fin (K + 6 + 1)) : w ≠ cay (p.1 i) := by
  intro hw
  rw [onWall_iff hp] at h
  have h0 : p.1 0 ≤ p.1 i := hp.x.monotone (Fin.zero_le _)
  have h1 : p.1 i ≤ p.1 (Fin.last (K + 6)) := hp.x.monotone (Fin.le_last _)
  rcases h with ⟨hj, x, a1, a2, a3, -⟩ | ⟨-, ⟨x, a1, a3, -⟩ | ⟨a3, -⟩ | ⟨x, a1, a3, -⟩⟩
  · have e := cay_real_inj (a3.symm.trans hw)
    subst e
    have b1 := hp.x.lt_iff_lt.1 a1
    have b2 := hp.x.lt_iff_lt.1 a2
    rw [Fin.lt_def] at b1 b2
    simp only [Fin.val_castSucc, Fin.val_succ] at b1 b2
    omega
  · have e := cay_real_inj (a3.symm.trans hw); subst e; linarith
  · exact cay_ne_one _ (hw.symm.trans a3)
  · have e := cay_real_inj (a3.symm.trans hw); subst e; linarith

/-! ### 2. the length is strictly increasing, from 0 to `lenT` -/

theorem len_pos (hp : Surface.IsParam p) {r : ℝ} (hr : ∀ j, r ≠ p.1 j) : 0 < len p r := by
  have h0 : 0 ≤ len p r := norm_nonneg _
  refine lt_of_le_of_ne h0 fun h => ?_
  have h1 := len_six p r
  rw [← h, zero_pow (by norm_num)] at h1
  have h2 : sextic p r = 0 := norm_eq_zero.1 h1.symm
  unfold sextic at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · have := pow_eq_zero_iff (by norm_num) |>.1 h4
      exact hp.c.ne' (by exact_mod_cast this)
    · obtain ⟨j, -, h5⟩ := Finset.prod_eq_zero_iff.1 h4
      rw [inv_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h5
      exact hr j (by exact_mod_cast h5)
  · obtain ⟨l, -, h5⟩ := Finset.prod_eq_zero_iff.1 h3
    have h6 := hp.pos l
    rcases mul_eq_zero.1 h5 with h7 | h7
    · have := congrArg Complex.im h7; simp at this; linarith
    · have := congrArg Complex.im h7; simp at this; linarith

theorem lenA_strictMono (hp : Surface.IsParam p) : StrictMono (lenA p) := by
  intro a b hab
  rw [← sub_pos, ← lenA_sub hp, intervalIntegral.integral_of_le hab.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := len p) (Eventually.of_forall fun r => norm_nonneg _) (len_integrable hp).integrableOn).2 ?_
  have h1 : Ioc a b \ range p.1 ⊆ Function.support (len p) ∩ Ioc a b := by
    rintro r ⟨h2, h3⟩
    exact ⟨(len_pos hp fun j hj => h3 ⟨j, hj.symm⟩).ne', h2⟩
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [measure_sdiff_null ((finite_range p.1).measure_zero _), Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

theorem lenA_pos (hp : Surface.IsParam p) (x : ℝ) : 0 < lenA p x :=
  lt_of_le_of_lt (setIntegral_nonneg measurableSet_Iic fun _ _ => norm_nonneg _) (lenA_strictMono hp (sub_one_lt x))

theorem lenA_lt (hp : Surface.IsParam p) (x : ℝ) : lenA p x < lenT p := by
  have h1 := lenA_Ioi hp (x + 1)
  have h2 : 0 ≤ ∫ r in Ioi (x + 1), len p r := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  linarith [lenA_strictMono hp (lt_add_one x)]

theorem lenA_surj (hp : Surface.IsParam p) {s : ℝ} (h0 : 0 < s) (h1 : s < lenT p) : ∃ x, lenA p x = s := by
  have a := (lenA_atBot hp (l := atBot) tendsto_id).eventually (gt_mem_nhds h0)
  have b := (lenA_atTop hp (l := atTop) tendsto_id).eventually (lt_mem_nhds h1)
  obtain ⟨u, hu⟩ := a.exists
  obtain ⟨v, hv⟩ := b.exists
  have huv : u < v := (lenA_strictMono hp).lt_iff_lt.1 (lt_trans hu hv)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc huv.le (lenA_continuous hp).continuousOn ⟨hu.le, hv.le⟩
  exact ⟨x, hx⟩

/-- **the angle as a function of the length** -/
theorem exists_theta (hp : Surface.IsParam p) : ∃ Θ : ℝ → ℝ, Continuous Θ ∧ StrictMono Θ ∧ (∀ s, Θ (s + lenT p) = Θ s + 2 * Real.pi) ∧
    Θ 0 = 0 ∧ ∀ x, Θ (lenA p x) = ang x := by
  have hpi := Real.pi_pos
  have h2 : 0 < 2 * Real.pi := by positivity
  have hT : 0 < lenT p := (lenA_pos hp 0).trans (lenA_lt hp 0)
  have hm : ∀ x, 0 < 2 * Real.pi * lenA p x / lenT p ∧ 2 * Real.pi * lenA p x / lenT p < 2 * Real.pi := fun x =>
    ⟨div_pos (mul_pos h2 (lenA_pos hp x)) hT, by rw [div_lt_iff₀ hT]; exact mul_lt_mul_of_pos_left (lenA_lt hp x) h2⟩
  choose g hg using fun x => Heads.ang_surj (hm x).1 (hm x).2
  have gm : StrictMono g := by
    intro a b hab
    apply Heads.ang_strictMono.lt_iff_lt.1
    rw [hg, hg]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (lenA_strictMono hp hab) h2) hT
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨a, b⟩ := Heads.ang_mem y
    obtain ⟨x, hx⟩ := lenA_surj hp (s := ang y * lenT p / (2 * Real.pi)) (by positivity)
      (by rw [div_lt_iff₀ h2, mul_comm (lenT p)]; exact mul_lt_mul_of_pos_right b hT)
    refine ⟨x, Heads.ang_strictMono.injective ?_⟩
    rw [hg, hx]; field_simp
  set O := gm.orderIsoOfSurjective g gs
  have hO : ∀ x, O.symm (g x) = x := fun x => O.symm_apply_apply x
  obtain ⟨J, Jc, Jm, Jp, Jv⟩ := Heads.lift_circle O.symm.strictMono O.symm.surjective
  have int0 : ∀ (m : ℤ) (x : ℝ), 0 ≠ ang x + 2 * Real.pi * m := by
    intro m x h
    obtain ⟨a, b⟩ := Heads.ang_mem x
    have c1 : (2 * Real.pi) * (m : ℝ) < (2 * Real.pi) * 0 := by linarith
    have c2 : (2 * Real.pi) * (-1 : ℝ) < (2 * Real.pi) * m := by linarith
    have d1 : m < 0 := by exact_mod_cast lt_of_mul_lt_mul_left c1 h2.le
    have d2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_left c2 h2.le
    omega
  refine ⟨fun s => J (2 * Real.pi * s / lenT p), Jc.comp (by fun_prop), fun a b hab => Jm (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab h2) hT),
    fun s => ?_, ?_, fun x => ?_⟩
  · show J (2 * Real.pi * (s + lenT p) / lenT p) = J (2 * Real.pi * s / lenT p) + 2 * Real.pi
    rw [← Jp]; congr 1; field_simp
  · show J (2 * Real.pi * 0 / lenT p) = 0
    rw [mul_zero, zero_div]
    rcases Jv 0 with ⟨m, e1, e2⟩ | ⟨m, x, e1, -⟩
    · rw [e2, ← e1]
    · exact absurd e1 (int0 m x)
  · show J (2 * Real.pi * lenA p x / lenT p) = ang x
    rw [← hg]
    rcases Jv (ang (g x)) with ⟨m, e1, -⟩ | ⟨m, y, e1, e2⟩
    · exact absurd (show (0:ℝ) = ang (g x) + 2 * Real.pi * ((-m : ℤ) : ℝ) by push_cast; linarith) (int0 _ _)
    · have hm0 : m = 0 := by
        obtain ⟨a, b⟩ := Heads.ang_mem (g x)
        obtain ⟨a', b'⟩ := Heads.ang_mem y
        have c1 : (2 * Real.pi) * (m : ℝ) < (2 * Real.pi) * 1 := by linarith
        have c2 : (2 * Real.pi) * (-1 : ℝ) < (2 * Real.pi) * m := by linarith
        have d1 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_left c1 h2.le
        have d2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_left c2 h2.le
        omega
      subst hm0
      simp only [Int.cast_zero, mul_zero, add_zero] at e1 e2
      rw [e2, ← Heads.ang_strictMono.injective e1]
      exact congrArg ang (hO x)

/-! ### 3. the walls as intervals -/

/-- the length from the point 1 to the corner `j`; the corner `K+7` is the corner 0 after one turn -/
noncomputable def aw (p : Par K) (j : ℕ) : ℝ := if h : j < K + 6 + 1 then lenA p (p.1 ⟨j, h⟩) else lenT p + lenA p (p.1 0)
/-- the length of the wall `j` -/
noncomputable def lw (p : Par K) (j : ℕ) : ℝ := if h : j < K + 6 then Surface.wallLen ⟨j, h⟩ p else wallInf p

theorem aw_succ (hp : Surface.IsParam p) {j : ℕ} (hj : j < K + 7) : aw p (j + 1) = aw p j + lw p j := by
  unfold aw lw
  rw [dite_eq_left (show j < K + 6 + 1 from hj)]
  by_cases h : j < K + 6
  · rw [dite_eq_left (show j + 1 < K + 6 + 1 by omega), dite_eq_left h]
    have := lenA_sub hp (p.1 (Fin.castSucc ⟨j, h⟩)) (p.1 (Fin.succ ⟨j, h⟩))
    have e : Surface.wallLen ⟨j, h⟩ p = lenA p (p.1 (Fin.succ ⟨j, h⟩)) - lenA p (p.1 (Fin.castSucc ⟨j, h⟩)) := this
    rw [e]
    show lenA p (p.1 (Fin.succ ⟨j, h⟩)) = lenA p (p.1 (Fin.castSucc ⟨j, h⟩)) + _
    ring
  · obtain rfl : j = K + 6 := by omega
    rw [dite_eq_right (by omega), dite_eq_right (by omega), lenA_wallInf hp]
    show _ = lenA p (p.1 (Fin.last (K + 6))) + _
    ring

theorem lw_pos (hp : Surface.IsParam p) {j : ℕ} (hj : j < K + 7) : 0 < lw p j := by
  have h := aw_succ hp hj
  have : aw p j < aw p (j + 1) := by
    unfold aw
    rw [dite_eq_left (show j < K + 6 + 1 from hj)]
    split_ifs with h1
    · exact lenA_strictMono hp (hp.x (by simp [Fin.lt_def]))
    · linarith [lenA_lt hp (p.1 ⟨j, hj⟩), lenA_pos hp (p.1 0)]
  linarith

section theta
variable {Θ : ℝ → ℝ} (hm : StrictMono Θ) (hper : ∀ s, Θ (s + lenT p) = Θ s + 2 * Real.pi) (h0 : Θ 0 = 0) (hx : ∀ x, Θ (lenA p x) = ang x)
include hper hx

theorem theta_corner (hp : Surface.IsParam p) (j : ℕ) : Θ (aw p j) = cornerAng p j := by
  unfold aw cornerAng
  split_ifs with h
  · exact hx _
  · rw [add_comm, hper, hx]

include h0

/-- the point of the wall `j` at the distance `s` -/
theorem onWall_theta (hp : Surface.IsParam p) {j : ℕ} (hj : j < K + 7) {s : ℝ} (hs0 : 0 < s) (hs1 : s < lw p j) :
    OnWall p j (circ (Θ (aw p j + s))) s := by
  have ha := aw_succ hp hj
  rw [onWall_iff hp]
  by_cases h : j < K + 6
  · left
    have e0 : aw p j = lenA p (p.1 (Fin.castSucc ⟨j, h⟩)) := by unfold aw; rw [dite_eq_left (show j < K + 6 + 1 from hj)]; rfl
    have e1 : aw p (j + 1) = lenA p (p.1 (Fin.succ ⟨j, h⟩)) := by unfold aw; rw [dite_eq_left (show j + 1 < K + 6 + 1 by omega)]; rfl
    have c1 := lenA_pos hp (p.1 (Fin.castSucc ⟨j, h⟩))
    have c2 := lenA_lt hp (p.1 (Fin.succ ⟨j, h⟩))
    obtain ⟨x, hxs⟩ := lenA_surj hp (s := aw p j + s) (by linarith) (by linarith)
    refine ⟨h, x, (lenA_strictMono hp).lt_iff_lt.1 (by linarith), (lenA_strictMono hp).lt_iff_lt.1 (by linarith), ?_, by linarith⟩
    rw [← hxs, hx, ← cay_eq_circ]
  · obtain rfl : j = K + 6 := by omega
    right
    refine ⟨rfl, ?_⟩
    have e0 : aw p (K + 6) = lenA p (p.1 (Fin.last (K + 6))) := by unfold aw; rw [dite_eq_left (by omega)]; rfl
    have e1 : aw p (K + 6 + 1) = lenT p + lenA p (p.1 0) := by unfold aw; rw [dite_eq_right (by omega)]
    have c1 := lenA_pos hp (p.1 (Fin.last (K + 6)))
    have c2 := lenA_lt hp (p.1 0)
    rcases lt_trichotomy (aw p (K + 6) + s) (lenT p) with h1 | h1 | h1
    · obtain ⟨x, hxs⟩ := lenA_surj hp (s := aw p (K + 6) + s) (by linarith) h1
      refine Or.inl ⟨x, (lenA_strictMono hp).lt_iff_lt.1 (by linarith), ?_, by linarith⟩
      rw [← hxs, hx, ← cay_eq_circ]
    · refine Or.inr (Or.inl ⟨?_, by linarith⟩)
      have h2 := hper 0
      rw [zero_add, h0, zero_add] at h2
      have h3 := Heads.circ_add 0 1
      rw [Heads.circ_zero, Int.cast_one, mul_one, zero_add] at h3
      rw [h1, h2, h3]
    · obtain ⟨x, hxs⟩ := lenA_surj hp (s := aw p (K + 6) + s - lenT p) (by linarith) (by linarith)
      refine Or.inr (Or.inr ⟨x, (lenA_strictMono hp).lt_iff_lt.1 (by linarith), ?_, by linarith⟩)
      have h3 := Heads.circ_add (ang x) 1
      rw [Int.cast_one, mul_one] at h3
      rw [show aw p (K + 6) + s = lenA p x + lenT p by linarith, hper, hx, h3, cay_eq_circ]

/-- a point on a wall is the point at its distance -/
theorem of_onWall (hp : Surface.IsParam p) {j : ℕ} {w : ℂ} {s : ℝ} (h : OnWall p j w s) :
    j < K + 7 ∧ 0 < s ∧ s < lw p j ∧ w = circ (Θ (aw p j + s)) := by
  have hj : j < K + 7 := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have ha := aw_succ hp hj
  have h' := (onWall_iff hp j w s).1 h
  have key : 0 < s ∧ s < lw p j := by
    rcases h' with ⟨hj', x, h1, h2, -, h4⟩ | ⟨rfl, h'⟩
    · have e0 : aw p j = lenA p (p.1 (Fin.castSucc ⟨j, hj'⟩)) := by unfold aw; rw [dite_eq_left (show j < K + 6 + 1 from hj)]; rfl
      have e1 : aw p (j + 1) = lenA p (p.1 (Fin.succ ⟨j, hj'⟩)) := by unfold aw; rw [dite_eq_left (show j + 1 < K + 6 + 1 by omega)]; rfl
      have b1 := lenA_strictMono hp h1
      have b2 := lenA_strictMono hp h2
      constructor <;> linarith
    · have e0 : aw p (K + 6) = lenA p (p.1 (Fin.last (K + 6))) := by unfold aw; rw [dite_eq_left (by omega)]; rfl
      have e1 : aw p (K + 6 + 1) = lenT p + lenA p (p.1 0) := by unfold aw; rw [dite_eq_right (by omega)]
      have c1 := lenA_lt hp (p.1 (Fin.last (K + 6)))
      have c2 := lenA_pos hp (p.1 0)
      rcases h' with ⟨x, h1, -, h4⟩ | ⟨-, h4⟩ | ⟨x, h1, -, h4⟩
      · have b1 := lenA_strictMono hp h1
        have b2 := lenA_lt hp x
        constructor <;> linarith
      · constructor <;> linarith
      · have b1 := lenA_strictMono hp h1
        have b2 := lenA_pos hp x
        constructor <;> linarith
  refine ⟨hj, key.1, key.2, ?_⟩
  -- the same place, seen in the two descriptions
  have h2 := onWall_theta hper h0 hx hp hj key.1 key.2
  rw [onWall_iff hp] at h2
  rcases h' with ⟨hj', x, h1, h1', h3, h4⟩ | ⟨rfl, h'⟩
  · rcases h2 with ⟨hj'', x', -, -, h3', h4'⟩ | ⟨h5, -⟩
    · rw [h3, h3', (lenA_strictMono hp).injective (show lenA p x = lenA p x' by linarith)]
    · omega
  · rcases h2 with ⟨hj'', -⟩ | ⟨-, h2⟩
    · omega
    · rcases h' with ⟨x, h1, h3, h4⟩ | ⟨h3, h4⟩ | ⟨x, h1, h3, h4⟩ <;> rcases h2 with ⟨x', h1', h3', h4'⟩ | ⟨h3', h4'⟩ | ⟨x', h1', h3', h4'⟩
      · rw [h3, h3', (lenA_strictMono hp).injective (show lenA p x = lenA p x' by linarith)]
      · linarith [lenA_lt hp x]
      · linarith [lenA_lt hp x, lenA_pos hp x']
      · linarith [lenA_lt hp x']
      · rw [h3, h3']
      · linarith [lenA_pos hp x']
      · linarith [lenA_lt hp x', lenA_pos hp x]
      · linarith [lenA_pos hp x]
      · rw [h3, h3', (lenA_strictMono hp).injective (show lenA p x = lenA p x' by linarith)]

end theta

end len

end RoundLean.Assembly.Walls
