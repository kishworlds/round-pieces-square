/-
The polygonal head of one piece (Section 3 of the paper).  The head of the piece `P` with `N` bends is a sequence of tangents of the
inner disk with the directions `psi P N 0 = D - b > … > psi P N N = U + a`;
its vertices from left to right are `hv P N 0 = vl`, …, `hv P N (N+1) = vr`.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import RoundLean.BoundaryPieces.ChainGood
import RoundLean.LowerBound.Inequalities
import RoundLean.Polygon.Defs

open Real

namespace RoundLean.Chain.Pc

/-- the angle of one bend -/
noncomputable def st (P : Pc) (N : ℕ) : ℝ := (P.D - P.b - (P.U + P.a)) / N
/-- the directions of the edges of the head -/
noncomputable def psi (P : Pc) (N m : ℕ) : ℝ := P.D - P.b - m * P.st N
/-- the directions of the edges of the head, with the two sides -/
noncomputable def chi (P : Pc) (N : ℕ) : ℕ → ℝ
  | 0 => P.D
  | m + 1 => if m ≤ N then P.psi N m else P.U
/-- the vertices of the head -/
noncomputable def hv (P : Pc) (N m : ℕ) : ℂ := W P.d P.r (P.chi N (m + 1)) (P.chi N m)

theorem chi_succ (P : Pc) {N m : ℕ} (h : m ≤ N) : P.chi N (m + 1) = P.psi N m := by simp [chi, h]
theorem chi_last (P : Pc) (N : ℕ) : P.chi N (N + 2) = P.U := by simp [chi]
theorem psi_zero (P : Pc) (N : ℕ) : P.psi N 0 = P.D - P.b := by simp [psi]
theorem psi_last (P : Pc) {N : ℕ} (hN : 0 < N) : P.psi N N = P.U + P.a := by
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold psi st; field_simp; ring
theorem psi_succ (P : Pc) (N m : ℕ) : P.psi N (m + 1) - P.psi N m = -P.st N := by unfold psi; push_cast; ring

theorem hv_zero (P : Pc) (N : ℕ) : P.hv N 0 = P.vl := by
  unfold hv vl; rw [chi_succ _ (Nat.zero_le _), psi_zero]; rfl
theorem hv_last (P : Pc) {N : ℕ} (hN : 0 < N) : P.hv N (N + 1) = P.vr := by
  unfold hv vr; rw [chi_last, chi_succ _ le_rfl, psi_last _ hN]

theorem st_rot (P : Pc) (N : ℕ) : P.rot.st N = P.st N := by unfold st; simp only [rot]; congr 1; ring
theorem psi_rot (P : Pc) (N m : ℕ) : P.rot.psi N m = P.psi N m + π / 2 := by unfold psi; rw [st_rot]; simp only [rot]; ring
theorem chi_rot (P : Pc) (N m : ℕ) : P.rot.chi N m = P.chi N m + π / 2 := by
  cases m with
  | zero => rfl
  | succ m =>
    change (if m ≤ N then P.rot.psi N m else P.rot.U) = (if m ≤ N then P.psi N m else P.U) + π / 2
    split_ifs
    · exact psi_rot ..
    · rfl
theorem hv_rot (P : Pc) (N m : ℕ) : P.rot.hv N m = Complex.I * P.hv N m := by
  unfold hv; rw [chi_rot, chi_rot, ← W_rot]; rfl

/-! ### one good piece -/

section
variable {ε : ℝ} {P : Pc} (h : P.Good ε) {N : ℕ} (hN : 0 < N) (hε : ε < 1 / 1000) (hs : 2 * π / N ≤ ε)
include h hN

theorem st_pos : 0 < P.st N := div_pos (by linarith [h.turn]) (by exact_mod_cast hN)

theorem st_lt : P.st N ≤ 2 * π / N := by
  unfold st
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [h.hD2, h.hU, h.hA, h.a_pos, h.b_pos]

theorem psi_mem {m : ℕ} (hm : m ≤ N) : P.U + P.a ≤ P.psi N m ∧ P.psi N m ≤ P.D - P.b := by
  have h1 := st_pos h hN
  rw [← psi_last P hN, ← psi_zero P N]
  have h2 : (m:ℝ) ≤ N := by exact_mod_cast hm
  unfold psi
  constructor
  · nlinarith
  · push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h1.le]

include hε hs

theorem chi_gap {m : ℕ} (hm : m ≤ N + 1) : P.chi N (m + 1) < P.chi N m ∧ P.chi N m - P.chi N (m + 1) < π := by
  have hpi := pi_gt_d2
  have h1 := st_pos h hN
  have h2 := st_lt h hN
  rcases m with _ | m
  · rw [chi_succ _ (Nat.zero_le _), psi_zero]; simp only [chi]
    constructor
    · linarith [h.b_pos]
    · linarith [h.hb2]
  rcases Nat.lt_or_ge m N with h3 | h3
  · rw [chi_succ _ (show m + 1 ≤ N from h3), chi_succ _ h3.le]
    have := psi_succ P N m
    constructor <;> linarith
  · obtain rfl : m = N := by omega
    rw [chi_last, chi_succ _ le_rfl, psi_last _ hN]
    constructor
    · linarith [h.a_pos]
    · linarith [h.ha2]

theorem chi_cos {m : ℕ} (hm : m ≤ N + 1) : 0 < cos ((P.chi N m - P.chi N (m + 1)) / 2) :=
  half_cos (chi_gap h hN hε hs hm).1.le (chi_gap h hN hε hs hm).2

theorem hv_edge {m : ℕ} (hm : m ≤ N) : ∃ l : ℝ, 0 < l ∧ P.hv N m - P.hv N (m + 1) = (l : ℂ) * Complex.exp (P.psi N m * Complex.I) := by
  obtain ⟨g1, g2⟩ := chi_gap h hN hε hs (show m ≤ N + 1 by omega)
  obtain ⟨g3, g4⟩ := chi_gap h hN hε hs (show m + 1 ≤ N + 1 by omega)
  refine ⟨_, ?_, by unfold hv; rw [W_edge (chi_cos h hN hε hs (show m + 1 ≤ N + 1 by omega)), chi_succ _ hm]⟩
  rw [← chi_succ P hm]
  exact mul_pos h.r_pos (add_pos (half_tan_pos g3 g4) (half_tan_pos g1 g2))

theorem hv_ball {m : ℕ} (hm : m ≤ N + 1) : ‖P.hv N m - P.c‖ ≤ (gammaStar + ε / 2) * P.r := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · rw [hv_zero]; exact h.o_vl
  rcases hm.eq_or_lt with rfl | h1
  · rw [hv_last _ hN]; exact h.o_vr
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 := st_pos h hN
  have h3 := (st_lt h hN).trans hs
  have h4 := chi_cos h hN hε hs hm
  have h5 := W_norm (d := P.d) h.r_pos.le h4
  have e : P.chi N (k + 1) - P.chi N (k + 1 + 1) = P.st N := by
    rw [chi_succ _ (show k + 1 ≤ N by omega), chi_succ _ (show k ≤ N by omega)]; linarith [psi_succ P N k]
  rw [e] at h4 h5
  have h6 : 1 - ε ^ 2 / 8 ≤ cos (P.st N / 2) := by
    have := one_sub_sq_div_two_le_cos (x := P.st N / 2)
    nlinarith
  have h7 : P.r / cos (P.st N / 2) ≤ (1 + ε / 2) * P.r := by
    rw [div_le_iff₀ h4]
    have a1 : 1 ≤ (1 + ε / 2) * (1 - ε ^ 2 / 8) := by nlinarith [mul_pos (h2.trans_le h3) (h2.trans_le h3)]
    have a2 : 1 ≤ (1 + ε / 2) * cos (P.st N / 2) := a1.trans (mul_le_mul_of_nonneg_left h6 (by linarith))
    nlinarith [h.r_pos]
  calc ‖P.hv N (k + 1) - P.c‖ = ‖(P.hv N (k + 1) - P.d) + (P.d - P.c)‖ := by congr 1; ring
    _ ≤ ‖P.hv N (k + 1) - P.d‖ + ‖P.d - P.c‖ := norm_add_le _ _
    _ ≤ (1 + ε / 2) * P.r + (gammaStar - 1) * P.r := add_le_add (by unfold hv; rw [h5]; exact h7) h.cen
    _ = _ := by ring

/-- the head is seen from 0 -/
theorem hv_left {m : ℕ} (hm : m ≤ N) : 0 < cross 0 (P.hv N m) (P.hv N (m + 1)) := by
  obtain ⟨l, hl, e⟩ := hv_edge h hN hε hs hm
  obtain ⟨p1, p2⟩ := psi_mem h hN hm
  have hst := h.star _ p1 p2
  have e2 : P.hv N (m + 1) = P.hv N m - (l : ℂ) * Complex.exp (P.psi N m * Complex.I) := by rw [← e]; ring
  have e3 : P.hv N m = P.d + P.r * ((tan ((P.chi N m - P.psi N m) / 2) : ℝ) - Complex.I) * Complex.exp (P.psi N m * Complex.I) := by
    unfold hv W; rw [chi_succ _ hm]
  have hc : (Complex.exp (P.psi N m * Complex.I)).re = cos (P.psi N m) := Complex.exp_ofReal_mul_I_re _
  have hsn : (Complex.exp (P.psi N m * Complex.I)).im = sin (P.psi N m) := Complex.exp_ofReal_mul_I_im _
  have h1 := sin_sq_add_cos_sq (P.psi N m)
  rw [e2]
  unfold cross
  rw [e3]
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hc, hsn]
  generalize tan ((P.chi N m - P.psi N m) / 2) = T
  have key := mul_pos hl (neg_pos.2 hst)
  refine key.trans_eq ?_
  linear_combination (l * P.r) * h1

/-! ### the inner disk -/

omit h hN hε hs in
/-- in a direction between the normals of two tangents, their intersection is at least as far as the circle -/
theorem support {d : ℂ} {r x y ω : ℝ} (hr : 0 ≤ r) (h1 : x ≤ ω) (h2 : ω ≤ y) (h3 : y - x < π) :
    r ≤ (W d r x y - d).re * sin ω - (W d r x y - d).im * cos ω := by
  have hc := half_cos (h1.trans h2) h3
  have hx : (Complex.exp (x * Complex.I)).re = cos x := Complex.exp_ofReal_mul_I_re _
  have hy : (Complex.exp (x * Complex.I)).im = sin x := Complex.exp_ofReal_mul_I_im _
  have e : (W d r x y - d).re * sin ω - (W d r x y - d).im * cos ω = r * (cos (ω - x - (y - x) / 2) / cos ((y - x) / 2)) := by
    unfold W
    rw [add_sub_cancel_left]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, hx, hy]
    rw [cos_sub (ω - x), sin_sub, cos_sub, tan_eq_sin_div_cos]
    field_simp
    ring
  rw [e]
  apply le_mul_of_one_le_right hr
  rw [one_le_div hc, ← cos_abs (ω - x - (y - x) / 2)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  rw [abs_le]; constructor <;> linarith

theorem chi_find {ω : ℝ} (h1 : ω ≤ P.D) (h2 : P.U ≤ ω) : ∃ m ≤ N + 1, P.chi N (m + 1) ≤ ω ∧ ω ≤ P.chi N m := by
  have key : ∀ k, P.chi N (k + 1) ≤ ω → ∃ m ≤ k, P.chi N (m + 1) ≤ ω ∧ ω ≤ P.chi N m := by
    intro k
    induction k with
    | zero => intro h3; exact ⟨0, le_rfl, h3, h1⟩
    | succ k ih =>
      intro h3
      rcases le_total (P.chi N (k + 1)) ω with h4 | h4
      · obtain ⟨m, hm, h5⟩ := ih h4
        exact ⟨m, by omega, h5⟩
      · exact ⟨k + 1, le_rfl, h3, h4⟩
  exact key (N + 1) (by rw [chi_last]; exact h2)

/-- the piece contains its inner disk -/
theorem ball_sub {S : Set ℂ} (hS : S.Finite) (s1 : P.bl ∈ S) (s2 : P.mid ∈ S) (s3 : P.br ∈ S) (s4 : ∀ m ≤ N + 1, P.hv N m ∈ S) :
    Metric.closedBall P.d P.r ⊆ convexHull ℝ S := by
  intro x hx
  by_contra hcon
  obtain ⟨f, u, f1, f2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S) (hS.isClosed_convexHull ℝ) hcon
  have hf : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := by
    intro z
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the normal has the direction `-i e^{iω}`
  obtain ⟨ρ, ω, hρ, hω1, hω2, e1, e2⟩ : ∃ ρ ω : ℝ, 0 ≤ ρ ∧ P.A ≤ ω ∧ ω < P.A + 2 * π ∧ f 1 = ρ * sin ω ∧ f Complex.I = -(ρ * cos ω) := by
    have m1 := toIcoMod_mem_Ico two_pi_pos P.A ((⟨f 1, f Complex.I⟩ : ℂ).arg + π / 2)
    refine ⟨‖(⟨f 1, f Complex.I⟩ : ℂ)‖, _, norm_nonneg _, m1.1, m1.2, ?_, ?_⟩
    · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sin_sub_int_mul_two_pi, sin_add_pi_div_two, Complex.norm_mul_cos_arg]
    · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, cos_sub_int_mul_two_pi, cos_add_pi_div_two, mul_neg, neg_neg, Complex.norm_mul_sin_arg]
  have hx2 : (x - P.d).re * sin ω - (x - P.d).im * cos ω ≤ P.r := by
    have h1 : ‖x - P.d‖ ≤ P.r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have h2 : (x - P.d).re ^ 2 + (x - P.d).im ^ 2 ≤ P.r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have := cs_le (c := sin ω) (d := -cos ω) (C := 1) h.r_pos.le zero_le_one h2 (by linarith [sin_sq_add_cos_sq ω])
    linarith
  -- one vertex is at least as far
  obtain ⟨w, hw, hw2⟩ : ∃ w ∈ S, P.r ≤ (w - P.d).re * sin ω - (w - P.d).im * cos ω := by
    rcases le_total ω P.A' with g1 | g1
    · exact ⟨_, s2, support h.r_pos.le hω1 g1 (by linarith [h.hU, h.hU2])⟩
    rcases le_total ω P.U with g2 | g2
    · exact ⟨_, s3, support h.r_pos.le g1 g2 (by linarith [h.hA, h.hU2])⟩
    rcases le_total ω P.D with g3 | g3
    · obtain ⟨m, hm, g4, g5⟩ := chi_find h hN hε hs g3 g2
      exact ⟨_, s4 m hm, support h.r_pos.le g4 g5 (chi_gap h hN hε hs hm).2⟩
    · refine ⟨_, s1, ?_⟩
      have := support (d := P.d) (ω := ω - 2 * π) h.r_pos.le (by linarith : P.D - 2 * π ≤ ω - 2 * π) (by linarith : ω - 2 * π ≤ P.A)
        (by linarith [h.hD, h.hA])
      rwa [sin_sub_two_pi, cos_sub_two_pi] at this
  have f3 := (f1 w (subset_convexHull ℝ S hw)).trans f2
  rw [hf w, hf x, e1, e2] at f3
  simp only [Complex.sub_re, Complex.sub_im] at hx2 hw2
  nlinarith [mul_le_mul_of_nonneg_left (hx2.trans hw2) hρ]

end

end RoundLean.Chain.Pc
