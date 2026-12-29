/-
The chain of the boundary pieces (Section 3 of the paper).
All vertices of a piece are intersections `W d r x y` of two tangents of the inner disk (centre `d`, radius `r`), where `x`, `y` are the
directions of the tangents.  A piece `Pc` is given by the inner disk, the outer centre and the directions of the edges; it can be turned
(`rot`) and reflected (`mir`).  `side n k` is the piece number `k+1` of the paper, `corner n` the piece number 0.  The square is `[-L,L]²`.
-/
import RoundLean.BoundaryPieces.Inequalities

open Real

namespace RoundLean.Chain

local notation "conj" => starRingEnd ℂ

/-! ### 1. intersections of tangents -/

/-- the intersection of the tangents of directions `x` and `y` -/
noncomputable def W (d : ℂ) (r x y : ℝ) : ℂ := d + r * ((tan ((y - x) / 2) : ℝ) - Complex.I) * Complex.exp (x * Complex.I)

theorem half_cos {x y : ℝ} (h : x ≤ y) (h2 : y - x < π) : 0 < cos ((y - x) / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

theorem half_tan {x y : ℝ} (h : x ≤ y) (h2 : y - x < π) : 0 ≤ tan ((y - x) / 2) :=
  tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)

theorem half_tan_pos {x y : ℝ} (h : x < y) (h2 : y - x < π) : 0 < tan ((y - x) / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

theorem tan_key {z : ℝ} (hz : cos z ≠ 0) :
    ((tan z : ℝ) : ℂ) - Complex.I = (-((tan z : ℝ) : ℂ) - Complex.I) * Complex.exp ((2 * z : ℝ) * Complex.I) := by
  have hz' : ((cos z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
  have e : Complex.exp ((2 * z : ℝ) * Complex.I) = (((cos z : ℝ) : ℂ) + ((sin z : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hN : ((cos z : ℝ) : ℂ) ^ 2 + ((sin z : ℝ) : ℂ) ^ 2 = 1 := by
    have := cos_sq_add_sin_sq z
    exact_mod_cast this
  rw [e, tan_eq_sin_div_cos, Complex.ofReal_div]
  generalize ((cos z : ℝ) : ℂ) = c at *
  generalize ((sin z : ℝ) : ℂ) = s at *
  field_simp
  linear_combination -(s - Complex.I * c) * hN + (2 * s * c ^ 2 + s ^ 3 + c * s ^ 2 * Complex.I) * Complex.I_sq

theorem W_right {d : ℂ} {r x y : ℝ} (h : 0 < cos ((y - x) / 2)) :
    W d r x y = d + r * (-((tan ((y - x) / 2) : ℝ) : ℂ) - Complex.I) * Complex.exp (y * Complex.I) := by
  have e : Complex.exp (y * Complex.I) = Complex.exp ((2 * ((y - x) / 2) : ℝ) * Complex.I) * Complex.exp (x * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold W
  rw [tan_key h.ne', e]; ring

/-- the edge on the tangent of direction `y` -/
theorem W_edge {d : ℂ} {r x y z : ℝ} (h : 0 < cos ((y - x) / 2)) :
    W d r y z - W d r x y = ((r * (tan ((y - x) / 2) + tan ((z - y) / 2)) : ℝ) : ℂ) * Complex.exp (y * Complex.I) := by
  rw [W_right h]; unfold W; push_cast; ring

theorem norm_expI (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem W_norm {d : ℂ} {r x y : ℝ} (hr : 0 ≤ r) (h : 0 < cos ((y - x) / 2)) : ‖W d r x y - d‖ = r / cos ((y - x) / 2) := by
  have h1 : ‖((tan ((y - x) / 2) : ℝ) : ℂ) - Complex.I‖ = 1 / cos ((y - x) / 2) := by
    apply (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [tan_eq_sin_div_cos]
    have := sin_sq_add_cos_sq ((y - x) / 2)
    field_simp; linarith
  unfold W
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_expI, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]; ring

theorem exp_quarter (x : ℝ) : Complex.exp ((x + π / 2 : ℝ) * Complex.I) = Complex.I * Complex.exp (x * Complex.I) := by
  have : ((x + π / 2 : ℝ) : ℂ) * Complex.I = x * Complex.I + π / 2 * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_mul_I (π / 2 : ℂ), Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

theorem W_rot (d : ℂ) (r x y : ℝ) : W (Complex.I * d) r (x + π / 2) (y + π / 2) = Complex.I * W d r x y := by
  unfold W; rw [exp_quarter, (by ring : y + π / 2 - (x + π / 2) = y - x)]; ring

theorem exp_turn (x : ℝ) : Complex.exp ((x + 2 * π : ℝ) * Complex.I) = Complex.exp (x * Complex.I) := by
  have : ((x + 2 * π : ℝ) : ℂ) * Complex.I = x * Complex.I + 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem W_shift (d : ℂ) (r x y : ℝ) : W d r (x + 2 * π) (y + 2 * π) = W d r x y := by
  unfold W; rw [exp_turn, (by ring : y + 2 * π - (x + 2 * π) = y - x)]

theorem conj_exp (x : ℝ) : conj (Complex.exp (x * Complex.I)) = Complex.exp ((-x : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring

theorem W_mir {d : ℂ} {r x y : ℝ} (h : 0 < cos ((y - x) / 2)) : W (-conj d) r (-y) (-x) = -conj (W d r x y) := by
  have e : (-x - -y) = y - x := by ring
  rw [W_right (by rw [e]; exact h), e]
  unfold W
  rw [map_add, map_mul, map_mul, map_sub, conj_exp, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

/-! ### 2. pieces -/

/-- a piece: inner disk `(d, r)`, centre `c` of the outer circle, directions `A, A'` of the base, `U` of the right side, `D` of the left side;
the head begins (at the right) with the direction `U + a` and ends (at the left) with `D - b` -/
structure Pc where
  (d c : ℂ) (r A A' U D a b : ℝ)

namespace Pc

noncomputable def bl (P : Pc) : ℂ := W P.d P.r (P.D - 2 * π) P.A
noncomputable def mid (P : Pc) : ℂ := W P.d P.r P.A P.A'
noncomputable def br (P : Pc) : ℂ := W P.d P.r P.A' P.U
noncomputable def vr (P : Pc) : ℂ := W P.d P.r P.U (P.U + P.a)
noncomputable def vl (P : Pc) : ℂ := W P.d P.r (P.D - P.b) P.D

/-- a quarter turn around 0 -/
noncomputable def rot (P : Pc) : Pc :=
  ⟨Complex.I * P.d, Complex.I * P.c, P.r, P.A + π / 2, P.A' + π / 2, P.U + π / 2, P.D + π / 2, P.a, P.b⟩

/-- the reflection in the vertical axis -/
noncomputable def mir (P : Pc) : Pc :=
  ⟨-conj P.d, -conj P.c, P.r, -P.A', -P.A, 2 * π - P.D, 2 * π - P.U, P.b, P.a⟩

/-- the conditions on one piece that do not change under `rot` and `mir` -/
structure Good (ε : ℝ) (P : Pc) : Prop where
  hA : P.A ≤ P.A'
  hU : P.A' < P.U
  hU2 : P.U < P.A + π
  hD : P.A' + π < P.D
  hD2 : P.D < P.A + 2 * π
  ha : 7 * π / 45 ≤ P.a
  hb : 7 * π / 45 ≤ P.b
  ha2 : P.a < π
  hb2 : P.b < π
  turn : P.U + P.a < P.D - P.b
  r_pos : 0 < P.r
  cen : ‖P.d - P.c‖ ≤ (gammaStar - 1) * P.r
  o_bl : ‖P.bl - P.c‖ ≤ (gammaStar + ε / 2) * P.r
  o_mid : ‖P.mid - P.c‖ ≤ (gammaStar + ε / 2) * P.r
  o_br : ‖P.br - P.c‖ ≤ (gammaStar + ε / 2) * P.r
  o_vl : ‖P.vl - P.c‖ ≤ (gammaStar + ε / 2) * P.r
  o_vr : ‖P.vr - P.c‖ ≤ (gammaStar + ε / 2) * P.r
  star : ∀ x, P.U + P.a ≤ x → x ≤ P.D - P.b → P.d.re * sin x - P.d.im * cos x + P.r < 0

/-- the right end of `P` is the left end of `Q`, with an angle of 72° -/
structure Match (P Q : Pc) : Prop where
  base : P.br = Q.bl
  valley : P.vr = Q.vl
  dir : Q.D = P.U + π
  ang : P.a + Q.b = 3 * π / 5

section
variable (P : Pc)

theorem rot_bl : P.rot.bl = Complex.I * P.bl := by
  unfold bl; rw [← W_rot]; simp only [rot]; congr 1; ring
theorem rot_mid : P.rot.mid = Complex.I * P.mid := W_rot ..
theorem rot_br : P.rot.br = Complex.I * P.br := W_rot ..
theorem rot_vr : P.rot.vr = Complex.I * P.vr := by
  unfold vr; rw [← W_rot]; simp only [rot]; congr 1; ring
theorem rot_vl : P.rot.vl = Complex.I * P.vl := by
  unfold vl; rw [← W_rot]; simp only [rot]; congr 1; ring

end

variable {ε : ℝ} {P Q : Pc}

theorem norm_I_mul_sub (z w : ℂ) : ‖Complex.I * z - Complex.I * w‖ = ‖z - w‖ := by
  rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]

theorem Good.rot (h : Good ε P) : Good ε P.rot where
  hA := by simp only [Pc.rot]; linarith [h.hA]
  hU := by simp only [Pc.rot]; linarith [h.hU]
  hU2 := by simp only [Pc.rot]; linarith [h.hU2]
  hD := by simp only [Pc.rot]; linarith [h.hD]
  hD2 := by simp only [Pc.rot]; linarith [h.hD2]
  ha := h.ha
  hb := h.hb
  ha2 := h.ha2
  hb2 := h.hb2
  turn := by simp only [Pc.rot]; linarith [h.turn]
  r_pos := h.r_pos
  cen := by simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.cen
  o_bl := by rw [rot_bl]; simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.o_bl
  o_mid := by rw [rot_mid]; simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.o_mid
  o_br := by rw [rot_br]; simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.o_br
  o_vl := by rw [rot_vl]; simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.o_vl
  o_vr := by rw [rot_vr]; simp only [Pc.rot]; rw [norm_I_mul_sub]; exact h.o_vr
  star := by
    intro x h1 h2
    simp only [Pc.rot] at h1 h2 ⊢
    have := h.star (x - π / 2) (by linarith) (by linarith)
    rw [sin_sub_pi_div_two, cos_sub_pi_div_two] at this
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linarith

theorem Match.rot (h : Match P Q) : Match P.rot Q.rot where
  base := by rw [rot_br, rot_bl, h.base]
  valley := by rw [rot_vr, rot_vl, h.valley]
  dir := by simp only [Pc.rot]; linarith [h.dir]
  ang := h.ang

/-! the gaps between consecutive directions are less than 180° -/

theorem Good.c_bl (h : Good ε P) : 0 < cos ((P.A - (P.D - 2 * π)) / 2) :=
  half_cos (by linarith [h.hD2]) (by linarith [h.hD, h.hA])
theorem Good.c_mid (h : Good ε P) : 0 < cos ((P.A' - P.A) / 2) := half_cos h.hA (by linarith [h.hU, h.hU2])
theorem Good.c_br (h : Good ε P) : 0 < cos ((P.U - P.A') / 2) := half_cos h.hU.le (by linarith [h.hA, h.hU2])
theorem Good.a_pos (h : Good ε P) : 0 < P.a := by linarith [h.ha, pi_pos]
theorem Good.b_pos (h : Good ε P) : 0 < P.b := by linarith [h.hb, pi_pos]
theorem Good.c_vr (h : Good ε P) : 0 < cos ((P.U + P.a - P.U) / 2) := half_cos (by linarith [h.a_pos]) (by linarith [h.ha2])
theorem Good.c_vl (h : Good ε P) : 0 < cos ((P.D - (P.D - P.b)) / 2) := half_cos (by linarith [h.b_pos]) (by linarith [h.hb2])

theorem Good.mir_bl (h : Good ε P) : P.mir.bl = -conj P.br := by
  unfold bl br; rw [← W_mir h.c_br]; simp only [mir]; congr 1; ring
theorem Good.mir_br (h : Good ε P) : P.mir.br = -conj P.bl := by
  unfold bl br; rw [← W_mir h.c_bl]; simp only [mir]; congr 1; ring
theorem Good.mir_mid (h : Good ε P) : P.mir.mid = -conj P.mid := by
  unfold mid; rw [← W_mir h.c_mid]; simp only [mir]
theorem Good.mir_vl (h : Good ε P) : P.mir.vl = -conj P.vr := by
  unfold vl vr; rw [← W_mir h.c_vr, ← W_shift _ _ (-(P.U + P.a)) (-P.U)]; simp only [mir]; congr 1 <;> ring
theorem Good.mir_vr (h : Good ε P) : P.mir.vr = -conj P.vl := by
  unfold vl vr; rw [← W_mir h.c_vl, ← W_shift _ _ (-P.D) (-(P.D - P.b))]; simp only [mir]; congr 1 <;> ring

theorem norm_mir_sub (z w : ℂ) : ‖-conj z - -conj w‖ = ‖z - w‖ := by
  rw [(by rw [map_sub]; ring : -conj z - -conj w = -conj (z - w)), norm_neg, Complex.norm_conj]

theorem Good.mir (h : Good ε P) : Good ε P.mir where
  hA := by simp only [Pc.mir]; linarith [h.hA]
  hU := by simp only [Pc.mir]; linarith [h.hD2]
  hU2 := by simp only [Pc.mir]; linarith [h.hD]
  hD := by simp only [Pc.mir]; linarith [h.hU2]
  hD2 := by simp only [Pc.mir]; linarith [h.hU]
  ha := h.hb
  hb := h.ha
  ha2 := h.hb2
  hb2 := h.ha2
  turn := by simp only [Pc.mir]; linarith [h.turn]
  r_pos := h.r_pos
  cen := by simp only [Pc.mir]; rw [norm_mir_sub]; exact h.cen
  o_bl := by rw [h.mir_bl]; simp only [Pc.mir]; rw [norm_mir_sub]; exact h.o_br
  o_mid := by rw [h.mir_mid]; simp only [Pc.mir]; rw [norm_mir_sub]; exact h.o_mid
  o_br := by rw [h.mir_br]; simp only [Pc.mir]; rw [norm_mir_sub]; exact h.o_bl
  o_vl := by rw [h.mir_vl]; simp only [Pc.mir]; rw [norm_mir_sub]; exact h.o_vr
  o_vr := by rw [h.mir_vr]; simp only [Pc.mir]; rw [norm_mir_sub]; exact h.o_vl
  star := by
    intro x h1 h2
    simp only [Pc.mir] at h1 h2 ⊢
    have := h.star (2 * π - x) (by linarith) (by linarith)
    rw [sin_two_pi_sub, cos_two_pi_sub] at this
    simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    linarith

theorem Match.mir (h : Match P Q) (hP : Good ε P) (hQ : Good ε Q) : Match Q.mir P.mir where
  base := by rw [hQ.mir_br, hP.mir_bl, h.base]
  valley := by rw [hQ.mir_vr, hP.mir_vl, h.valley]
  dir := by simp only [Pc.mir]; linarith [h.dir]
  ang := by simp only [Pc.mir]; linarith [h.ang]

end Pc

/-! ### 3. the sequences -/

section chain
variable (n : ℕ)

/-- `t_k`, from `t*` to 1 in equal steps -/
noncomputable def ts (k : ℕ) : ℝ := (sStar - kStar) + (1 - (sStar - kStar)) * (k / n)
/-- `β_k` -/
noncomputable def be (k : ℕ) : ℝ := if k < n then betaT (ts n k) else 3 * π / 20
/-- `α_k` -/
noncomputable def al (k : ℕ) : ℝ := 3 * π / 10 - be n k
/-- `r_k` -/
noncomputable def rr : ℕ → ℝ
  | 0 => 1
  | k + 1 => rr k * ((ts n k + tan (al n k)) / (1 / ts n k + tan (be n k)))
/-- `b_{k+1}` of the paper: the right end of the base of the piece `k` -/
noncomputable def bb : ℕ → ℝ
  | 0 => 1 + ts n 0
  | k + 1 => bb k + rr n (k + 1) * (1 / ts n k + ts n (k + 1))
/-- half the side of the square -/
noncomputable def LL : ℝ := bb n n
/-- the lower left corner of the square -/
noncomputable def oo : ℂ := -(LL n : ℂ) * (1 + Complex.I)

noncomputable def side (k : ℕ) : Pc :=
  ⟨oo n + ((bb n k + rr n (k + 1) * (1 / ts n k) : ℝ) : ℂ) + rr n (k + 1) * Complex.I,
    oo n + (bb n k : ℂ) + rr n (k + 1) * ctrT (ts n k), rr n (k + 1), 0, 0, 2 * arctan (ts n (k + 1)), 2 * arctan (ts n k) + π,
    2 * al n (k + 1), 2 * be n k⟩

noncomputable def corner : Pc :=
  ⟨oo n + (1 + Complex.I), oo n + (((1 + ts n 0) / 2 : ℝ) : ℂ) * (1 + Complex.I), 1, -(π / 2), 0, 2 * arctan (ts n 0),
    3 * π / 2 - 2 * arctan (ts n 0), 2 * al n 0, 2 * al n 0⟩

end chain

section facts
variable {n : ℕ} (hn : 0 < n)

theorem ts_zero : ts n 0 = sStar - kStar := by simp [ts]

include hn

theorem ts_last : ts n n = 1 := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ts; rw [div_self this]; ring

theorem ts_step (k : ℕ) : ts n (k + 1) - ts n k = (1 - (sStar - kStar)) / n := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ts; push_cast; field_simp; ring

theorem ts_succ (k : ℕ) : ts n k ≤ ts n (k + 1) := by
  have h1 := ts_step hn k
  have h2 := tStar_mem.2
  have : 0 ≤ (1 - (sStar - kStar)) / n := div_nonneg (by linarith) (by positivity)
  linarith

theorem ts_ge (k : ℕ) : sStar - kStar ≤ ts n k := by
  have h2 := tStar_mem.2
  have : 0 ≤ (1 - (sStar - kStar)) * ((k:ℝ) / n) := mul_nonneg (by linarith) (by positivity)
  unfold ts; linarith

theorem ts_le {k : ℕ} (hk : k ≤ n) : ts n k ≤ 1 := by
  have h2 := tStar_mem.2
  have h3 : (k:ℝ) / n ≤ 1 := by rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk
  unfold ts; nlinarith

theorem ts_pos (k : ℕ) : 0 < ts n k := t_pos (ts_ge hn k)

theorem be_spec {k : ℕ} (hk : k ≤ n) : 3 * π / 20 ≤ be n k ∧ be n k ≤ 2 * π / 9 ∧ tan (be n k) ≤ 2 * uT (ts n k) - ts n k ∧
    tan (al n k) ≤ 2 * uT (ts n k) - 1 / ts n k := by
  have hpi := pi_pos
  rcases hk.lt_or_eq with h | rfl
  · obtain ⟨a1, a2, a3, a4⟩ := betaT_spec (ts_ge hn k) (ts_le hn hk)
    unfold al be; rw [ite_eq_left h]
    exact ⟨a1, a2, a3.le, a4⟩
  · unfold al be; rw [ite_eq_right (lt_irrefl _), ts_last hn]
    have h := mid_spec
    refine ⟨le_rfl, by linarith, h, ?_⟩
    rw [(by ring : 3 * π / 10 - 3 * π / 20 = 3 * π / 20)]
    linarith

theorem al_mem {k : ℕ} (hk : k ≤ n) : 7 * π / 90 ≤ al n k ∧ al n k ≤ 3 * π / 20 := by
  obtain ⟨h1, h2, -⟩ := be_spec hn hk
  unfold al; constructor <;> linarith

theorem tan_al_nonneg {k : ℕ} (hk : k ≤ n) : 0 ≤ tan (al n k) := by
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := al_mem hn hk
  exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)

theorem tan_be_nonneg {k : ℕ} (hk : k ≤ n) : 0 ≤ tan (be n k) := by
  have hpi := pi_pos
  obtain ⟨h1, h2, -⟩ := be_spec hn hk
  exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)

theorem tan_al_le_be {k : ℕ} (hk : k ≤ n) : tan (al n k) ≤ tan (be n k) := by
  have hpi := pi_pos
  obtain ⟨h1, h2, -⟩ := be_spec hn hk
  obtain ⟨h3, h4⟩ := al_mem hn hk
  exact tan_mono (by linarith) (by linarith) (by linarith)

/-- the recursion of the radii, without division -/
theorem rr_rec {k : ℕ} (hk : k ≤ n) : rr n (k + 1) * (1 / ts n k + tan (be n k)) = rr n k * (ts n k + tan (al n k)) := by
  have h1 := ts_pos hn k
  have h2 := tan_be_nonneg hn hk
  have : 0 < 1 / ts n k + tan (be n k) := by positivity
  rw [rr, mul_assoc, div_mul_cancel₀ _ this.ne']

theorem rr_pos : ∀ {k : ℕ}, k ≤ n + 1 → 0 < rr n k
  | 0, _ => by simp [rr]
  | k + 1, hk => by
    have hk : k ≤ n := by omega
    have h1 := ts_pos hn k
    have h2 := tan_be_nonneg hn hk
    have h3 := tan_al_nonneg hn hk
    have h4 := rr_pos (k := k) (by omega)
    rw [rr]; positivity

theorem rr_succ_le {k : ℕ} (hk : k ≤ n) : rr n (k + 1) ≤ rr n k := by
  have h1 := ts_pos hn k
  have h1' := ts_le hn hk
  have h2 := tan_be_nonneg hn hk
  have h3 := tan_al_le_be hn hk
  have h4 := rr_pos hn (k := k) (by omega)
  have h5 : 1 ≤ 1 / ts n k := by rw [le_div_iff₀ h1]; linarith
  rw [rr]
  apply mul_le_of_le_one_right h4.le
  rw [div_le_one (by positivity)]
  linarith

theorem rr_one : 0.4 ≤ rr n 1 ∧ rr n 1 ≤ 0.65 := by
  have e := rr_rec hn (Nat.zero_le n)
  obtain ⟨-, -, h3, h4⟩ := be_spec hn (Nat.zero_le n)
  have h5 := tan_al_nonneg hn (Nat.zero_le n)
  have h6 : tan (be n 0) = 2 * uT (ts n 0) - ts n 0 := by
    unfold be; rw [ite_eq_left hn]; exact (betaT_spec (ts_ge hn 0) (ts_le hn (Nat.zero_le n))).2.2.1
  have hu := uT_ge (ts_ge hn 0) (ts_le hn (Nat.zero_le n))
  have hu' := uT_le (ts_ge hn 0) (ts_le hn (Nat.zero_le n))
  have hp := rr_pos hn (k := 1) (by omega)
  obtain ⟨t1, t2⟩ := tStar_mem
  rw [← ts_zero (n := n)] at t1 t2
  have h7 : 1 / ts n 0 ≤ 1.216 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h8 : 1.2158 ≤ 1 / ts n 0 := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [h6, zero_add, rr, one_mul] at e
  constructor
  · by_contra hc
    nlinarith [not_le.1 hc]
  · by_contra hc
    nlinarith [not_le.1 hc]

theorem rr_le : ∀ {k : ℕ}, k ≤ n → rr n (k + 1) ≤ 0.65
  | 0, _ => (rr_one hn).2
  | k + 1, hk => (rr_succ_le hn hk).trans (rr_le (by omega))

theorem bb_step {k : ℕ} (hk : k < n) : bb n k + 2 * rr n (k + 1) ≤ bb n (k + 1) := by
  have h1 := ts_pos hn k
  have h2 := ts_succ hn k
  have h3 := rr_pos hn (k := k + 1) (by omega)
  have h4 : 2 ≤ 1 / ts n k + ts n k := by
    have : 1 / ts n k + ts n k - 2 = (1 - ts n k) ^ 2 / ts n k := by field_simp; ring
    have h2 : 0 ≤ (1 - ts n k) ^ 2 / ts n k := by positivity
    linarith
  rw [bb]
  nlinarith

theorem bb_mono {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) : bb n k ≤ bb n m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have := bb_step hn (k := m) (by omega)
    have h3 := rr_pos hn (k := m + 1) (by omega)
    linarith [ih (by omega)]

theorem bb_ge {k : ℕ} (hk : k ≤ n) : 1.8224 ≤ bb n k := by
  refine le_trans ?_ (bb_mono hn (Nat.zero_le k) hk)
  rw [bb, ts_zero]; linarith [tStar_mem.1]

theorem LL_ge {k : ℕ} (hk : k < n) : bb n (k + 1) ≤ LL n := bb_mono hn hk le_rfl

theorem LL_gt : 2.62 ≤ LL n := by
  have h1 := LL_ge hn hn
  have h2 := bb_step hn hn
  have h3 := bb_ge hn (Nat.zero_le n)
  linarith [(rr_one hn).1]

/-! ### 4. the vertices -/

omit hn in
theorem id_left {t : ℝ} (ht : 0 < t) : ((1 / t : ℝ) : ℂ) + Complex.I + Complex.I * dirT t = ((1 / t : ℝ) : ℂ) * dirT t := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]; field_simp; ring
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]; field_simp; ring

omit hn in
theorem id_right (t : ℝ) : Complex.I - Complex.I * dirT t = (t : ℂ) + (t : ℂ) * dirT t := by
  have : (0:ℝ) < 1 + t ^ 2 := by positivity
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]
    field_simp; ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, dirT]
    field_simp; ring

omit hn in
theorem exp_zero' : Complex.exp ((0:ℝ) * Complex.I) = 1 := by simp

omit hn in
theorem exp_add_pi (x : ℝ) : Complex.exp ((x + π : ℝ) * Complex.I) = -Complex.exp (x * Complex.I) := by
  have : ((x + π : ℝ) : ℂ) * Complex.I = x * Complex.I + π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem theta_pos (k : ℕ) : 0 < arctan (ts n k) := arctan_pos.2 (ts_pos hn k)

theorem side_bl (k : ℕ) : (side n k).bl = oo n + (bb n k : ℂ) := by
  have h1 := theta_pos hn k
  have h2 := arctan_lt_pi_div_two (ts n k)
  have e : (0 - (2 * arctan (ts n k) + π - 2 * π)) / 2 = π / 2 - arctan (ts n k) := by ring
  have hc : 0 < cos ((0 - (2 * arctan (ts n k) + π - 2 * π)) / 2) := half_cos (by linarith) (by linarith)
  simp only [Pc.bl, side]
  rw [W_right hc, e, tan_pi_div_two_sub, tan_arctan, exp_zero']
  push_cast; ring

omit hn in
theorem side_mid (k : ℕ) : (side n k).mid = oo n + ((bb n k + rr n (k + 1) * (1 / ts n k) : ℝ) : ℂ) := by
  simp only [Pc.mid, side, W]
  rw [sub_self, zero_div, tan_zero, exp_zero']
  push_cast; ring

omit hn in
theorem side_br (k : ℕ) : (side n k).br = oo n + (bb n (k + 1) : ℂ) := by
  simp only [Pc.br, side, W]
  rw [(by ring : (2 * arctan (ts n (k + 1)) - 0) / 2 = arctan (ts n (k + 1))), tan_arctan, exp_zero', bb]
  push_cast; ring

omit hn in
/-- the right valley of a piece whose right side has the direction `2 arctan t` -/
theorem vr_eq (d : ℂ) (r t α : ℝ) : W d r (2 * arctan t) (2 * arctan t + 2 * α)
    = d + r * ((t : ℂ) - Complex.I) + r * (((t + tan α : ℝ) : ℂ) * dirT t) := by
  unfold W
  rw [(by ring : (2 * arctan t + 2 * α - 2 * arctan t) / 2 = α), exp_two_arctan]
  push_cast
  linear_combination (r : ℂ) * id_right t

omit hn in
/-- the left valley of a piece whose left side has the direction `2 arctan t + π` -/
theorem vl_eq (d : ℂ) (r : ℝ) {t β : ℝ} (ht : 0 < t) (hβ : 0 ≤ β) (hβ2 : β < π / 2) :
    W d r (2 * arctan t + π - 2 * β) (2 * arctan t + π)
    = d - r * (((1 / t : ℝ) : ℂ) + Complex.I) + r * (((1 / t + tan β : ℝ) : ℂ) * dirT t) := by
  rw [W_right (half_cos (by linarith) (by linarith)), (by ring : (2 * arctan t + π - (2 * arctan t + π - 2 * β)) / 2 = β), exp_add_pi,
    exp_two_arctan]
  have := id_left ht
  push_cast at this ⊢
  linear_combination (r : ℂ) * this

omit hn in
theorem side_vr (k : ℕ) : (side n k).vr = oo n + (bb n (k + 1) : ℂ)
    + rr n (k + 1) * (((ts n (k + 1) + tan (al n (k + 1)) : ℝ) : ℂ) * dirT (ts n (k + 1))) := by
  simp only [Pc.vr, side]
  rw [vr_eq, bb]; push_cast; ring

theorem side_vl {k : ℕ} (hk : k ≤ n) : (side n k).vl = oo n + (bb n k : ℂ)
    + rr n (k + 1) * (((1 / ts n k + tan (be n k) : ℝ) : ℂ) * dirT (ts n k)) := by
  have hpi := pi_pos
  obtain ⟨h1, h2, -⟩ := be_spec hn hk
  simp only [Pc.vl, side]
  rw [vl_eq _ _ (ts_pos hn k) (by linarith) (by linarith)]; push_cast; ring

omit hn in
theorem corner_br : (corner n).br = oo n + (bb n 0 : ℂ) := by
  simp only [Pc.br, corner, W]
  rw [(by ring : (2 * arctan (ts n 0) - 0) / 2 = arctan (ts n 0)), tan_arctan, exp_zero', bb]
  push_cast; ring

omit hn in
theorem corner_vr : (corner n).vr = oo n + (bb n 0 : ℂ) + rr n 0 * (((ts n 0 + tan (al n 0) : ℝ) : ℂ) * dirT (ts n 0)) := by
  simp only [Pc.vr, corner]
  rw [vr_eq, bb, rr]; push_cast; ring

/-! ### 5. consecutive pieces -/

theorem match_side {k : ℕ} (hk : k + 1 < n) : (side n k).Match (side n (k + 1)) where
  base := by rw [side_br, side_bl hn]
  valley := by
    rw [side_vr, side_vl hn hk.le]
    have h := congrArg Complex.ofReal (rr_rec hn hk.le)
    push_cast at h ⊢
    linear_combination -(dirT (ts n (k + 1))) * h
  dir := rfl
  ang := by simp only [side, al]; ring

theorem match_corner : (corner n).Match (side n 0) where
  base := by rw [corner_br, side_bl hn]
  valley := by
    rw [corner_vr, side_vl hn (Nat.zero_le n)]
    have h := congrArg Complex.ofReal (rr_rec hn (Nat.zero_le n))
    push_cast at h ⊢
    linear_combination -(dirT (ts n 0)) * h
  dir := rfl
  ang := by simp only [side, corner, al]; ring

end facts

end RoundLean.Chain
