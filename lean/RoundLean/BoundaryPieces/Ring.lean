/-
The ring of boundary pieces (`HeadRingStmt` in `Assembly/Steps.lean`; compare Section 3 of the paper).
`M = 2n+1` pieces per quarter; the piece `j` is the piece `j % M` of the first quarter, turned `j / M` times by 90°.  Every head has `N` bends,
so the valley `j` is the vertex `j (N+1)` of the polygon.
-/
import RoundLean.BoundaryPieces.PolygonalHead
import RoundLean.Assembly.Steps

open Real

namespace RoundLean.Chain

open RoundLean.Assembly

/-- `TubeStmt` of `Assembly/Steps.lean` -/
theorem tubeStmt : Assembly.TubeStmt := tube

/-! ### 0. tools -/

theorem sum_block {G : Type*} [AddCommMonoid G] (f : ℕ → G) (m c : ℕ) :
    ∑ j ∈ Finset.range (c * m), f j = ∑ q ∈ Finset.range c, ∑ i ∈ Finset.range m, f (q * m + i) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

theorem sum_shift {G : Type*} [AddCommGroup G] (f : ℕ → G) {m : ℕ} (h : f m = f 0) :
    ∑ j ∈ Finset.range m, f (j + 1) = ∑ j ∈ Finset.range m, f j := by
  have h1 := Finset.sum_range_succ f m
  rw [Finset.sum_range_succ', h] at h1
  exact add_right_cancel h1

/-- cutting a segment -/
theorem edge_cut (p w : ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    edge p (p + s * w + t * w) - edge p (p + s * w) - edge (p + s * w) (p + s * w + t * w) ∈ cutGroup := by
  apply AddSubgroup.subset_closure
  refine ⟨_, _, _, ?_, rfl⟩
  rw [mem_segment_iff_sameRay]
  have e1 : p + s * w - p = s • w := by rw [Complex.real_smul]; ring
  have e2 : p + s * w + t * w - (p + s * w) = t • w := by rw [Complex.real_smul]; ring
  rw [e1, e2]
  exact (SameRay.sameRay_nonneg_smul_left w hs).nonneg_smul_right ht

theorem edge_self (p : ℂ) : edge p p = 0 := by unfold edge; exact sub_self _

/-- a path that runs along a segment -/
theorem path_cut (p q : ℕ → ℂ) (w : ℂ) (m : ℕ) (h1 : ∀ i < m, ∃ s : ℝ, 0 ≤ s ∧ q i = p i + s * w)
    (h2 : ∀ i < m, ∃ s : ℝ, 0 ≤ s ∧ p (i + 1) = q i + s * w) :
    (∑ i ∈ Finset.range m, (edge (p i) (q i) + edge (q i) (p (i + 1))) - edge (p 0) (p m) ∈ cutGroup) ∧
      ∃ s : ℝ, 0 ≤ s ∧ p m = p 0 + s * w := by
  induction m with
  | zero => exact ⟨by rw [Finset.sum_range_zero, edge_self, sub_zero]; exact cutGroup.zero_mem, 0, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨a1, S, hS, e⟩ := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
    obtain ⟨s, hs, e1⟩ := h1 m (by omega)
    obtain ⟨t, ht, e2⟩ := h2 m (by omega)
    have c1 := edge_cut (p m) w hs ht
    rw [← e1, ← e2] at c1
    have c2 := edge_cut (p 0) w hS (add_nonneg hs ht)
    have e3 : p 0 + S * w + ((s + t : ℝ) : ℂ) * w = p (m + 1) := by rw [e2, e1, e]; push_cast; ring
    rw [e3, ← e] at c2
    refine ⟨?_, S + (s + t), by linarith, by rw [← e3]; push_cast; ring⟩
    have := cutGroup.sub_mem (cutGroup.sub_mem a1 c1) c2
    rw [Finset.sum_range_succ]
    convert this using 1
    abel

theorem arg_expI {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) : ((r : ℂ) * Complex.exp (θ * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]; exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩

/-- in the lower half plane the arguments can be subtracted -/
theorem arg_div_low {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) : (b / a).arg = (Complex.I * b).arg - (Complex.I * a).arg := by
  have key : ∀ z : ℂ, z.im < 0 → |(Complex.I * z).arg| < π / 2 ∧ z ≠ 0 := by
    intro z hz
    refine ⟨Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp; exact hz)), ?_⟩
    rintro rfl; simp at hz
  obtain ⟨a1, a2⟩ := key a ha
  obtain ⟨b1, b2⟩ := key b hb
  rw [abs_lt] at a1 b1
  have ea := Complex.norm_mul_exp_arg_mul_I (Complex.I * a)
  have eb := Complex.norm_mul_exp_arg_mul_I (Complex.I * b)
  have na : 0 < ‖Complex.I * a‖ := norm_pos_iff.2 (mul_ne_zero Complex.I_ne_zero a2)
  have nb : 0 < ‖Complex.I * b‖ := norm_pos_iff.2 (mul_ne_zero Complex.I_ne_zero b2)
  have e : b / a = ((‖Complex.I * b‖ / ‖Complex.I * a‖ : ℝ) : ℂ)
      * Complex.exp (((Complex.I * b).arg - (Complex.I * a).arg : ℝ) * Complex.I) := by
    rw [← mul_div_mul_left b a Complex.I_ne_zero]
    conv_lhs => rw [← ea, ← eb]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    ring
  rw [e]
  exact arg_expI (div_pos nb na) (by linarith) (by linarith)

theorem eq_norm_mul {z : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (h : z = r * Complex.exp (θ * Complex.I)) : z = ‖z‖ * Complex.exp (θ * Complex.I) := by
  have : ‖z‖ = r := by rw [h, norm_mul, norm_expI, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  rw [this]; exact h

/-! ### 1. the edges of a piece without the head -/

namespace Pc
variable {ε : ℝ} {P : Pc}

theorem Good.e_A (h : Good ε P) : ∃ l : ℝ, 0 < l ∧ P.mid - P.bl = l * Complex.exp (P.A * Complex.I) :=
  ⟨_, mul_pos h.r_pos (add_pos_of_pos_of_nonneg (half_tan_pos (by linarith [h.hD2]) (by linarith [h.hD, h.hA]))
    (half_tan h.hA (by linarith [h.hU, h.hU2]))), W_edge h.c_bl⟩
theorem Good.e_A' (h : Good ε P) : ∃ l : ℝ, 0 < l ∧ P.br - P.mid = l * Complex.exp (P.A' * Complex.I) :=
  ⟨_, mul_pos h.r_pos (add_pos_of_nonneg_of_pos (half_tan h.hA (by linarith [h.hU, h.hU2]))
    (half_tan_pos h.hU (by linarith [h.hA, h.hU2]))), W_edge h.c_mid⟩
theorem Good.e_U (h : Good ε P) : ∃ l : ℝ, 0 < l ∧ P.vr - P.br = l * Complex.exp (P.U * Complex.I) :=
  ⟨_, mul_pos h.r_pos (add_pos (half_tan_pos h.hU (by linarith [h.hA, h.hU2]))
    (half_tan_pos (by linarith [h.a_pos]) (by linarith [h.ha2]))), W_edge h.c_br⟩
theorem Good.e_D (h : Good ε P) : ∃ l : ℝ, 0 < l ∧ P.bl - P.vl = l * Complex.exp (P.D * Complex.I) := by
  have e : P.vl = W P.d P.r (P.D - P.b - 2 * π) (P.D - 2 * π) := by
    unfold vl; rw [← W_shift _ _ (P.D - P.b - 2 * π) (P.D - 2 * π)]; congr 1 <;> ring
  have e2 : Complex.exp (P.D * Complex.I) = Complex.exp ((P.D - 2 * π : ℝ) * Complex.I) := by
    rw [← exp_turn (P.D - 2 * π)]; congr 3; ring
  rw [e, e2]
  exact ⟨_, mul_pos h.r_pos (add_pos (half_tan_pos (by linarith [h.b_pos]) (by linarith [h.hb2]))
    (half_tan_pos (by linarith [h.hD2]) (by linarith [h.hD, h.hA]))),
    W_edge (half_cos (by linarith [h.b_pos]) (by linarith [h.hb2]))⟩

/-! `q` quarter turns -/

theorem iter_add (f : Pc → Pc) (q : ℕ) (P : Pc) : f^[q + 1] P = f (f^[q] P) := Function.iterate_succ_apply' f q P

theorem iter_field (g : Pc → ℂ) (hg : ∀ P, g P.rot = Complex.I * g P) (q : ℕ) (P : Pc) : g (rot^[q] P) = Complex.I ^ q * g P := by
  induction q with
  | zero => simp
  | succ q ih => rw [iter_add, hg, ih, pow_succ]; ring

theorem iter_ang (g : Pc → ℝ) (hg : ∀ P, g P.rot = g P + π / 2) (q : ℕ) (P : Pc) : g (rot^[q] P) = g P + q * (π / 2) := by
  induction q with
  | zero => simp
  | succ q ih => rw [iter_add, hg, ih]; push_cast; ring

theorem iter_good (h : Good ε P) (q : ℕ) : Good ε (rot^[q] P) := by
  induction q with
  | zero => exact h
  | succ q ih => rw [iter_add]; exact ih.rot

theorem iter_match {P Q : Pc} (h : Match P Q) (q : ℕ) : Match (rot^[q] P) (rot^[q] Q) := by
  induction q with
  | zero => exact h
  | succ q ih => rw [iter_add, iter_add]; exact ih.rot

end Pc

/-! ### 2. the ring -/

/-- the data of one quarter -/
structure Quarter (ε : ℝ) (M : ℕ) (L : ℝ) (Q : ℕ → Pc) : Prop where
  M_pos : 0 < M
  L_pos : 0 < L
  good : ∀ i < M, (Q i).Good ε
  low : ∀ i < M, (Q i).c.im + (gammaStar + ε / 2) * (Q i).r < 0
  mat : ∀ i, i + 1 < M → (Q i).Match (Q (i + 1))
  last : (Q (M - 1)).Match (Q 0).rot
  A_zero : (Q 0).A = -(π / 2)
  A'_zero : ∀ i < M, (Q i).A' = 0
  A_pos : ∀ i, 0 < i → i < M → (Q i).A = 0
  mid_zero : (Q 0).mid = -(L : ℂ) * (1 + Complex.I)

section ring
variable (M N : ℕ) (Q : ℕ → Pc)

/-- the piece `j` -/
noncomputable def gl (j : ℕ) : Pc := Pc.rot^[j / M] (Q (j % M))
/-- the vertex `k` of the polygon of the heads -/
noncomputable def vv (k : ℕ) : ℂ := (gl M Q (k / (N + 1))).hv N (k % (N + 1))
/-- the direction of the edge `k` of the polygon, run through backwards -/
noncomputable def pp (k : ℕ) : ℝ := (gl M Q (k / (N + 1))).psi N (k % (N + 1))

variable {M N Q} {ε L : ℝ} (H : Quarter ε M L Q) (hN : 0 < N) (hε : ε < 1 / 1000) (hs : 2 * π / N ≤ ε)

theorem pp_at (j : ℕ) {m : ℕ} (hm : m ≤ N) : pp M N Q (j * (N + 1) + m) = (gl M Q j).psi N m := by
  unfold pp
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), add_zero]

theorem vv_at' (j : ℕ) {m : ℕ} (hm : m ≤ N) : vv M N Q (j * (N + 1) + m) = (gl M Q j).hv N m := by
  unfold vv
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), add_zero]

include H

theorem gl_block (q : ℕ) {i : ℕ} (hi : i < M) : gl M Q (q * M + i) = Pc.rot^[q] (Q i) := by
  unfold gl
  rw [Nat.mul_comm, Nat.mul_add_div H.M_pos, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, add_zero]

theorem gl_good (j : ℕ) : (gl M Q j).Good ε := Pc.iter_good (H.good _ (Nat.mod_lt _ H.M_pos)) _

theorem gl_match (j : ℕ) : (gl M Q j).Match (gl M Q (j + 1)) := by
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < M ∧ j = q * M + i :=
    ⟨j / M, j % M, Nat.mod_lt _ H.M_pos, by rw [Nat.mul_comm]; exact (Nat.div_add_mod j M).symm⟩
  rw [gl_block H q hi]
  rcases Nat.lt_or_ge (i + 1) M with h | h
  · rw [Nat.add_assoc, gl_block H q h]
    exact Pc.iter_match (H.mat i h) q
  · obtain rfl : i = M - 1 := by omega
    have e : q * M + (M - 1) + 1 = (q + 1) * M + 0 := by rw [Nat.succ_mul]; omega
    rw [e, gl_block H (q + 1) H.M_pos, Function.iterate_succ_apply]
    exact Pc.iter_match H.last q

theorem gl_add (j c : ℕ) : gl M Q (j + c * M) = Pc.rot^[c] (gl M Q j) := by
  unfold gl
  rw [Nat.add_mul_div_right _ _ H.M_pos, Nat.add_mul_mod_self_right, Nat.add_comm (j / M), Function.iterate_add_apply]

include hN

theorem vv_at (j : ℕ) {m : ℕ} (hm : m ≤ N + 1) : vv M N Q (j * (N + 1) + m) = (gl M Q j).hv N m := by
  rcases hm.lt_or_eq with h | rfl
  · exact vv_at' j (by omega)
  · have e : j * (N + 1) + (N + 1) = (j + 1) * (N + 1) + 0 := by ring
    rw [e, vv_at' _ (Nat.zero_le _), Pc.hv_zero, Pc.hv_last _ hN, (gl_match H j).valley]

omit hN in
theorem vv_add (k c : ℕ) : vv M N Q (k + c * (M * (N + 1))) = Complex.I ^ c * vv M N Q k := by
  unfold vv
  rw [← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.succ_pos N), Nat.add_mul_mod_self_right, gl_add H]
  exact Pc.iter_field (fun P => P.hv N (k % (N + 1))) (fun P => Pc.hv_rot P N _) c _

omit H hN in
theorem split_idx (k : ℕ) : ∃ j m, m ≤ N ∧ k = j * (N + 1) + m :=
  ⟨k / (N + 1), k % (N + 1), by have : k % (N + 1) < N + 1 := Nat.mod_lt k (Nat.succ_pos N); omega, by rw [Nat.mul_comm]; exact (Nat.div_add_mod k (N + 1)).symm⟩

/-- the turn from one edge to the next one -/
theorem pp_step (j : ℕ) {m : ℕ} (hm : m ≤ N) :
    pp M N Q (j * (N + 1) + m + 1) - pp M N Q (j * (N + 1) + m) = if m = N then 2 * π / 5 else -(gl M Q j).st N := by
  split_ifs with h
  · subst h
    have e : j * (m + 1) + m + 1 = (j + 1) * (m + 1) + 0 := by ring
    rw [e, pp_at _ (Nat.zero_le _), pp_at _ le_rfl, Pc.psi_zero, Pc.psi_last _ hN]
    have h1 := (gl_match H j).dir
    have h2 := (gl_match H j).ang
    linarith
  · rw [Nat.add_assoc, pp_at _ (show m + 1 ≤ N by omega), pp_at _ hm]
    exact Pc.psi_succ _ _ _

include hε hs

theorem vv_edge (k : ℕ) : ∃ l : ℝ, 0 < l ∧ vv M N Q k - vv M N Q (k + 1) = (l : ℂ) * Complex.exp (pp M N Q k * Complex.I) := by
  obtain ⟨j, m, hm, rfl⟩ := split_idx (N := N) k
  rw [Nat.add_assoc, vv_at H hN _ (show m ≤ N + 1 by omega), vv_at H hN _ (show m + 1 ≤ N + 1 by omega), pp_at _ hm]
  exact Pc.hv_edge (gl_good H j) hN hε hs hm

theorem vv_left (k : ℕ) : 0 < cross 0 (vv M N Q k) (vv M N Q (k + 1)) := by
  obtain ⟨j, m, hm, rfl⟩ := split_idx (N := N) k
  rw [Nat.add_assoc, vv_at H hN _ (show m ≤ N + 1 by omega), vv_at H hN _ (show m + 1 ≤ N + 1 by omega)]
  exact Pc.hv_left (gl_good H j) hN hε hs hm

/-- the heads of the first quarter are below 0 -/
theorem vv_low {k : ℕ} (hk : k ≤ M * (N + 1)) : (vv M N Q k).im < 0 := by
  obtain ⟨j, m, hj, hm, rfl⟩ : ∃ j m, j < M ∧ m ≤ N + 1 ∧ k = j * (N + 1) + m := by
    rcases hk.lt_or_eq with h | rfl
    · obtain ⟨j, m, hm, rfl⟩ := split_idx (N := N) k
      refine ⟨j, m, ?_, by omega, rfl⟩
      by_contra hc
      have := Nat.mul_le_mul_right (N + 1) (not_lt.1 hc)
      omega
    · have := H.M_pos
      refine ⟨M - 1, N + 1, by omega, le_rfl, ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
  have e : gl M Q j = Q j := by
    have := gl_block H 0 hj
    rwa [Nat.zero_mul, Nat.zero_add] at this
  rw [vv_at H hN _ hm, e]
  have h1 := Pc.hv_ball (H.good j hj) hN hε hs hm
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [abs_le, Complex.sub_im] at h2
  linarith [H.low j hj]

/-- one quarter of the polygon is one quarter of a turn -/
theorem quarter_sum (q : ℕ) : ∑ i ∈ Finset.range (M * (N + 1)),
    (vv M N Q (q * (M * (N + 1)) + i + 1) / vv M N Q (q * (M * (N + 1)) + i)).arg = π / 2 := by
  have h1 : ∀ i ∈ Finset.range (M * (N + 1)), (vv M N Q (q * (M * (N + 1)) + i + 1) / vv M N Q (q * (M * (N + 1)) + i)).arg
      = (Complex.I * vv M N Q (i + 1)).arg - (Complex.I * vv M N Q i).arg := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [(by ring : q * (M * (N + 1)) + i + 1 = i + 1 + q * (M * (N + 1))), Nat.add_comm _ i, vv_add H, vv_add H,
      mul_div_mul_left _ _ (pow_ne_zero _ Complex.I_ne_zero)]
    exact arg_div_low (vv_low H hN hε hs hi.le) (vv_low H hN hε hs hi)
  rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun i => (Complex.I * vv M N Q i).arg)]
  have h2 := vv_low H hN hε hs (Nat.zero_le _)
  have h3 := vv_low H hN hε hs (le_refl (M * (N + 1)))
  rw [← arg_div_low h2 h3]
  have h4 := vv_add (N := N) H 0 1
  rw [Nat.zero_add, Nat.one_mul, pow_one] at h4
  have h5 : vv M N Q 0 ≠ 0 := by intro h; rw [h] at h2; simp at h2
  rw [h4, mul_div_assoc, div_self h5, mul_one, Complex.arg_I]

theorem ring_star : StarPoly (4 * (M * (N + 1))) (vv M N Q) where
  three := by have : 0 < M * (N + 1) := Nat.mul_pos H.M_pos (Nat.succ_pos N); omega
  per k := by rw [vv_add H, Complex.I_pow_four, one_mul]
  left := vv_left H hN hε hs
  once := by
    rw [sum_block (fun k => (vv M N Q (k + 1) / vv M N Q k).arg), Finset.sum_congr rfl fun q _ => quarter_sum H hN hε hs q]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- the turn at a vertex is the difference of the directions -/
theorem ring_turn (k : ℕ) (h1 : -π < pp M N Q (k + 1) - pp M N Q k) (h2 : pp M N Q (k + 1) - pp M N Q k ≤ π) :
    ((vv M N Q (k + 2) - vv M N Q (k + 1)) / (vv M N Q (k + 1) - vv M N Q k)).arg = pp M N Q (k + 1) - pp M N Q k := by
  obtain ⟨a, ha, e1⟩ := vv_edge H hN hε hs k
  obtain ⟨b, hb, e2⟩ := vv_edge H hN hε hs (k + 1)
  have e : (vv M N Q (k + 2) - vv M N Q (k + 1)) / (vv M N Q (k + 1) - vv M N Q k)
      = ((b / a : ℝ) : ℂ) * Complex.exp ((pp M N Q (k + 1) - pp M N Q k : ℝ) * Complex.I) := by
    rw [← neg_sub (vv M N Q (k + 1)), ← neg_sub (vv M N Q k), neg_div_neg_eq, e1, e2, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.ofReal_div]
    ring
  rw [e]; exact arg_expI (div_pos hb ha) h1 h2

/-- `turnAt` at the vertex `k`, seen one turn later -/
theorem turnAt_eq (k : ℕ) {j m : ℕ} (hm : m ≤ N) (hk : j * (N + 1) + m + 1 = k + 4 * (M * (N + 1))) :
    turnAt (4 * (M * (N + 1))) (vv M N Q) k = if m = N then 2 * π / 5 else -(gl M Q j).st N := by
  have hpi := pi_gt_d2
  have hst := Pc.st_pos (gl_good H j) hN
  have hst2 := (Pc.st_lt (gl_good H j) hN).trans hs
  have h0 := pp_step H hN j hm
  have p : ∀ i, vv M N Q (i + 4 * (M * (N + 1))) = vv M N Q i := (ring_star H hN hε hs).per
  have e1 : vv M N Q (k + 1) = vv M N Q (j * (N + 1) + m + 2) := by rw [← p (k + 1)]; congr 1; omega
  have e2 : vv M N Q k = vv M N Q (j * (N + 1) + m + 1) := by rw [← p k, hk]
  have e3 : k + 4 * (M * (N + 1)) - 1 = j * (N + 1) + m := by omega
  unfold turnAt
  rw [e1, e2, e3, ← h0]
  apply ring_turn H hN hε hs
  · rw [h0]; split_ifs <;> linarith
  · rw [h0]; split_ifs <;> linarith

omit hε hs hN in
/-- the bases -/
theorem ring_base : ∑ j ∈ Finset.range (4 * M), (edge (gl M Q j).bl (gl M Q j).mid + edge (gl M Q j).mid (gl M Q (j + 1)).bl)
    - bdry 4 (Assembly.sq L) ∈ cutGroup := by
  have hsum : ∑ j ∈ Finset.range (4 * M), (edge (gl M Q j).bl (gl M Q j).mid + edge (gl M Q j).mid (gl M Q (j + 1)).bl)
      = ∑ q ∈ Finset.range 4, ∑ i ∈ Finset.range M, (edge (gl M Q (q * M + i)).mid (gl M Q (q * M + i + 1)).bl
        + edge (gl M Q (q * M + i + 1)).bl (gl M Q (q * M + i + 1)).mid) := by
    rw [← sum_block (fun j => edge (gl M Q j).mid (gl M Q (j + 1)).bl + edge (gl M Q (j + 1)).bl (gl M Q (j + 1)).mid),
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shift (fun j => edge (gl M Q j).bl (gl M Q j).mid), add_comm]
    have h := gl_add H 0 4
    rw [Nat.zero_add] at h
    simp only [h, Pc.iter_field Pc.bl Pc.rot_bl, Pc.iter_field Pc.mid Pc.rot_mid, Complex.I_pow_four, one_mul]
  have hc : ∀ q, (gl M Q (q * M)).mid = Assembly.sq L q := by
    intro q
    have := gl_block H q H.M_pos
    rw [Nat.add_zero] at this
    rw [this, Pc.iter_field Pc.mid Pc.rot_mid, H.mid_zero]; unfold Assembly.sq; ring
  rw [hsum]
  unfold bdry
  rw [← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro q _
  have h := (path_cut (fun i => (gl M Q (q * M + i)).mid) (fun i => (gl M Q (q * M + i + 1)).bl)
    (Complex.exp ((q * (π / 2) : ℝ) * Complex.I)) M ?_ ?_).1
  · simp only [Nat.add_zero] at h
    rw [hc, (by ring : q * M + M = (q + 1) * M), hc] at h
    exact h
  · intro i hi
    obtain ⟨l, hl, e⟩ := (gl_good H (q * M + i)).e_A'
    refine ⟨l, hl.le, ?_⟩
    rw [gl_block H q hi, Pc.iter_ang Pc.A' (fun _ => rfl), H.A'_zero i hi, zero_add, ← gl_block H q hi, (gl_match H _).base] at e
    linear_combination e
  · intro i hi
    obtain ⟨l, hl, e⟩ := (gl_good H (q * M + i + 1)).e_A
    refine ⟨l, hl.le, ?_⟩
    have hA : (gl M Q (q * M + i + 1)).A = q * (π / 2) := by
      rcases Nat.lt_or_ge (i + 1) M with h | h
      · rw [Nat.add_assoc, gl_block H q h, Pc.iter_ang Pc.A (fun _ => rfl), H.A_pos _ (Nat.succ_pos i) h, zero_add]
      · rw [(by rw [Nat.succ_mul]; omega : q * M + i + 1 = (q + 1) * M + 0), gl_block H (q + 1) H.M_pos,
          Pc.iter_ang Pc.A (fun _ => rfl), H.A_zero]
        push_cast; ring
    rw [hA] at e
    rw [← Nat.add_assoc]
    linear_combination e

/-- **the assembly** -/
theorem ring_exists {τ : ℝ} (hε0 : 0 < ε) (hτ : 2 * π / N ≤ τ) {K : ℕ} (hK : K + 7 = 4 * M) : Nonempty (HeadRing ε τ K) := by
  have hpi := pi_pos
  have gd := gl_good H
  have gm := gl_match H
  have hv0 : ∀ j, vv M N Q (j * (N + 1)) = (gl M Q j).vl := fun j => by
    have := vv_at H hN j (Nat.zero_le (N + 1)); rwa [Nat.add_zero, Pc.hv_zero] at this
  have hv1 : ∀ j, vv M N Q ((j + 1) * (N + 1)) = (gl M Q j).vr := fun j => by rw [hv0, ← (gm j).valley]
  have hb1 : ∀ j, (gl M Q (j + 1)).bl = (gl M Q j).br := fun j => (gm j).base.symm
  have hp0 : ∀ j, pp M N Q (j * (N + 1)) = (gl M Q j).D - (gl M Q j).b := fun j => by
    have := pp_at (M := M) (Q := Q) j (Nat.zero_le N); rwa [Nat.add_zero, Pc.psi_zero] at this
  have hp1 : ∀ j, pp M N Q ((j + 1) * (N + 1) - 1) = (gl M Q j).U + (gl M Q j).a := fun j => by
    rw [(by rw [Nat.succ_mul]; omega : (j + 1) * (N + 1) - 1 = j * (N + 1) + N), pp_at _ le_rfl, Pc.psi_last _ hN]
  have hin : ∀ j k, j * (N + 1) ≤ k → k ≤ (j + 1) * (N + 1) → ∃ m ≤ N + 1, k = j * (N + 1) + m := fun j k h1 h2 =>
    ⟨k - j * (N + 1), by rw [Nat.succ_mul] at h2; omega, by omega⟩
  refine ⟨{
    L := L
    n := 4 * (M * (N + 1))
    v := vv M N Q
    s := fun j => j * (N + 1)
    b := fun j => (gl M Q j).bl
    mid := fun j => (gl M Q j).mid
    d := fun j => (gl M Q j).d
    c := fun j => (gl M Q j).c
    r := fun j => (gl M Q j).r
    A := fun j => (gl M Q j).A
    A' := fun j => (gl M Q j).A'
    U := fun j => (gl M Q j).U
    D := fun j => (gl M Q j).D
    ψ := pp M N Q
    L_pos := H.L_pos
    star := ring_star H hN hε hs
    s_zero := Nat.zero_mul _
    s_mono := fun a b h => Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos N)
    s_per := fun j => by rw [hK]; ring
    valley := ?_
    bend := ?_
    b_per := ?_
    base_ne := ?_
    stalk_ne := ?_
    dir_A := ?_
    dir_A' := ?_
    dir_U := ?_
    dir_D := ?_
    dir_ψ := ?_
    A_le := fun j => (gd j).hA
    A'_lt := fun j => (gd j).hU
    U_lt := fun j => (gd j).hU2
    right28 := ?_
    ψ_anti := ?_
    left28 := ?_
    D_lt := fun j => (gd j).hD2
    r_pos := fun j => (gd j).r_pos
    outer := ?_
    inner := ?_
    base_sum := ?_ }⟩
  · intro j
    have hM := H.M_pos
    have := turnAt_eq H hN hε hs (j * (N + 1)) (j := j + 4 * M - 1) (m := N) le_rfl (by
      obtain ⟨a, ha⟩ : ∃ a, j + 4 * M = a + 1 := ⟨j + 4 * M - 1, by omega⟩
      rw [ha, Nat.add_sub_cancel]
      have : (j + 4 * M) * (N + 1) = (a + 1) * (N + 1) := by rw [ha]
      nlinarith)
    simpa using this
  · intro k hk
    obtain ⟨j, m, hm, rfl⟩ := split_idx (N := N) k
    have h0 : m ≠ 0 := by rintro rfl; exact hk j rfl
    obtain ⟨m, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    have := turnAt_eq H hN hε hs (j * (N + 1) + (m + 1)) (j := j + 4 * M) (m := m) (by omega) (by ring)
    rw [ite_eq_right (by omega)] at this
    rw [this]
    have a1 := Pc.st_pos (gd (j + 4 * M)) hN
    have a2 := (Pc.st_lt (gd (j + 4 * M)) hN).trans hτ
    exact ⟨by linarith, by linarith⟩
  · intro j
    rw [hK, gl_add H, Pc.iter_field Pc.bl Pc.rot_bl, Complex.I_pow_four, one_mul]
  · intro j h
    obtain ⟨l, hl, e⟩ := (gd j).e_A
    rw [h, sub_self] at e
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _) e.symm
  · intro j h
    obtain ⟨l, hl, e⟩ := (gd j).e_D
    rw [← h, hv0, sub_self] at e
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _) e.symm
  · intro j
    obtain ⟨l, hl, e⟩ := (gd j).e_A
    exact eq_norm_mul hl.le e
  · intro j
    obtain ⟨l, hl, e⟩ := (gd j).e_A'
    rw [hb1]
    exact eq_norm_mul hl.le e
  · intro j
    obtain ⟨l, hl, e⟩ := (gd j).e_U
    rw [hb1, hv1]
    exact eq_norm_mul hl.le e
  · intro j
    obtain ⟨l, hl, e⟩ := (gd j).e_D
    rw [hv0]
    exact eq_norm_mul hl.le e
  · intro k
    obtain ⟨l, hl, e⟩ := vv_edge H hN hε hs k
    exact eq_norm_mul hl.le e
  · intro j
    rw [hp1]
    linarith [(gd j).ha]
  · intro j k h1 h2
    obtain ⟨m, hm, rfl⟩ := hin j k h1 (by omega)
    have h3 : m < N := by rw [Nat.succ_mul] at h2; omega
    have := pp_step H hN j h3.le
    rw [ite_eq_right h3.ne] at this
    linarith [Pc.st_pos (gd j) hN]
  · intro j
    rw [hp0]
    linarith [(gd j).hb]
  · intro j
    simp only [Metric.mem_closedBall, dist_eq_norm]
    refine ⟨(gd j).o_bl, (gd j).o_mid, by rw [hb1]; exact (gd j).o_br, fun k h1 h2 => ?_⟩
    obtain ⟨m, hm, rfl⟩ := hin j k h1 h2
    rw [vv_at H hN _ hm]
    exact Pc.hv_ball (gd j) hN hε hs hm
  · intro j
    apply Pc.ball_sub (gd j) hN hε hs
    · exact (Set.toFinite _).union ((Set.finite_Icc _ _).image _)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (hb1 j).symm))
    · intro m hm
      exact Or.inr ⟨j * (N + 1) + m, ⟨by omega, by simp only [Nat.succ_mul]; omega⟩, vv_at H hN _ hm⟩
  · rw [hK]
    exact ring_base H

end ring

/-! ### 3. the result -/

theorem quarter_qp {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 1000) {n : ℕ} (hn : 0 < n) (hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε) :
    Quarter ε (2 * n + 1) (LL n) (qp n) where
  M_pos := Nat.succ_pos _
  L_pos := by linarith [LL_gt hn]
  good _ hi := good_qp hn hε0 hs hi
  low _ hi := low_qp hn hε hi
  mat _ hi := match_qp hn hε0 hs (by omega)
  last := match_last hn hε0 hs
  A_zero := rfl
  A'_zero i hi := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rfl
    · exact (qp_base hn h hi).2
  A_pos _ h hi := (qp_base hn h hi).1
  mid_zero := corner_mid

/-- **the ring of boundary pieces exists** (`HeadRingStmt`) -/
theorem headRing : Assembly.HeadRingStmt := by
  intro ε τ hε0 hε hτ
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  obtain ⟨t1, t2⟩ := tStar_mem
  obtain ⟨n, hn⟩ := exists_nat_gt (13 / ε)
  have hn0 : (0:ℝ) < n := (by positivity : 0 < 13 / ε).trans hn
  have hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hn0]
    rw [div_lt_iff₀ hε0] at hn
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (7 / min ε τ)
  have hm : 0 < min ε τ := lt_min hε0 hτ
  have hN0 : (0:ℝ) < N := (by positivity : 0 < 7 / min ε τ).trans hN
  have hNs : 2 * π / N ≤ min ε τ := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hm] at hN
    linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hN1 : 0 < N := by exact_mod_cast hN0
  exact ⟨8 * n - 3, ring_exists (quarter_qp hε0 hε hn1 hs) hN1 hε (hNs.trans (min_le_left _ _)) hε0 (hNs.trans (min_le_right _ _))
    (by omega)⟩

end RoundLean.Chain
