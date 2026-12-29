/-
The pieces of the chain satisfy the conditions `Good` (order of the directions, inner and outer circle, the heads are seen
from the centre 0 of the square), and they are below 0.
-/
import RoundLean.BoundaryPieces.Chain

open Real

namespace RoundLean.Chain

local notation "conj" => starRingEnd ℂ

/-! ### 1. the heads are seen from the centre -/

/-- `X, Y` = the position of the centre of the square with respect to the inner disk, `B` = the left end of the base -/
theorem star_core {X Y B r φ : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y - B) (hY : B + r ≤ Y) (hB : 1.8224 ≤ B) (hr : 0 ≤ r) (hr2 : r ≤ 0.65)
    (h1 : 0.288 ≤ φ) (h2 : φ ≤ 3 * π / 4) : r < X * cos φ + Y * sin φ := by
  have hpi := pi_gt_d2
  have hpi2 := pi_lt_d2
  rcases le_total φ (π / 2) with h | h
  · have a1 : 0.28 ≤ sin φ := by
      have b1 : sin 0.288 ≤ sin φ := sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
      have b2 := sin_gt_sub_cube (x := 0.288) (by norm_num)
      norm_num at b1 b2 ⊢
      linarith
    have a2 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    have a3 : (B + r) * 0.28 ≤ Y * sin φ := mul_le_mul hY a1 (by norm_num) (by linarith)
    nlinarith [mul_nonneg hX a2]
  · obtain ⟨x, rfl⟩ : ∃ x, φ = x + π / 2 := ⟨φ - π / 2, by ring⟩
    rw [cos_add_pi_div_two, sin_add_pi_div_two]
    have a1 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have a2 : √2 / 2 ≤ cos x := by
      rw [← cos_pi_div_four]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have a3 : sin x ≤ √2 / 2 := by
      rw [← sin_pi_div_four]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have a4 : 1.4 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have a5 : X * sin x ≤ (Y - B) * sin x := mul_le_mul_of_nonneg_right hXY a1
    have a6 : 0 ≤ Y * (cos x - sin x) := mul_nonneg (by linarith) (by linarith)
    have a7 : B * sin x + B * (cos x - sin x) ≤ B * sin x + Y * (cos x - sin x) := by
      have := mul_le_mul_of_nonneg_right (by linarith : B ≤ Y) (by linarith : 0 ≤ cos x - sin x)
      linarith
    have a8 : 1.8224 * 0.7 ≤ B * cos x := mul_le_mul hB (by linarith) (by norm_num) (by linarith)
    nlinarith

section
variable {n : ℕ} (hn : 0 < n)

theorem oo_re : (oo n).re = -LL n := by simp [oo]
theorem oo_im : (oo n).im = -LL n := by simp [oo]

include hn

/-! ### 2. the pieces on a side -/

/-- a point of a piece, in the scale of the piece -/
theorem scale_le {r a : ℝ} {z : ℂ} (hr : 0 < r) (h : ‖z‖ ≤ a) : ‖(r : ℂ) * z‖ ≤ a * r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
  exact mul_le_mul_of_nonneg_right h hr.le

theorem good_side {ε : ℝ} (hε : 0 < ε) (hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε) {k : ℕ} (hk : k < n) : (side n k).Good ε := by
  have hpi := pi_gt_d2
  have hpi2 := pi_lt_d2
  have t0 := ts_ge hn k
  have t1 := ts_le hn hk.le
  have t0' := ts_ge hn (k + 1)
  have t1' := ts_le hn (k := k + 1) hk
  have tp := ts_pos hn k
  have tp' := ts_pos hn (k + 1)
  have ht := ts_succ hn k
  have hst := ts_step hn k
  obtain ⟨c1, c2, c3, c4, c5⟩ := tube ε _ _ hε t0 ht t1' (by rw [hst]; exact hs)
  have c1' := norm_disk t0 t1
  obtain ⟨b1, b2, b3, -⟩ := be_spec hn hk.le
  obtain ⟨-, -, -, b4⟩ := be_spec hn (k := k + 1) hk
  obtain ⟨a1, a2⟩ := al_mem hn (k := k + 1) hk
  have g1 := tan_be_nonneg hn hk.le
  have g2 := tan_al_nonneg hn (k := k + 1) hk
  have r0 := rr_pos hn (k := k + 1) (by omega)
  have r1 := rr_le hn hk.le
  obtain ⟨q1, q2⟩ := theta_mem t0 t1
  obtain ⟨q1', q2'⟩ := theta_mem t0' t1'
  have B0 := bb_ge hn hk.le
  have B1 := LL_ge hn hk
  have B2 : bb n (k + 1) = bb n k + rr n (k + 1) * (1 / ts n k + ts n (k + 1)) := rfl
  have hinv : 1 ≤ 1 / ts n k := by rw [le_div_iff₀ tp]; linarith
  have e1 : (⟨1 / ts n k, 1⟩ : ℂ) = ((1 / ts n k : ℝ) : ℂ) + Complex.I := by
    apply Complex.ext <;> simp
  have hd : ‖(side n k).d - (side n k).c‖ ≤ (gammaStar - 1) * rr n (k + 1) := by
    have e : (side n k).d - (side n k).c = rr n (k + 1) * ((⟨1 / ts n k, 1⟩ : ℂ) - ctrT (ts n k)) := by
      rw [e1]; simp only [side]; push_cast; ring
    rw [e]; exact scale_le hn r0 c1'
  constructor
  case hA => exact le_rfl
  case hU => simp only [side]; linarith
  case hU2 => simp only [side]; linarith
  case hD => simp only [side]; linarith
  case hD2 => simp only [side]; linarith
  case ha => simp only [side]; linarith
  case hb => simp only [side]; linarith
  case ha2 => simp only [side]; linarith
  case hb2 => simp only [side]; linarith
  case turn => simp only [side]; linarith
  case r_pos => exact r0
  case cen => exact hd
  case o_bl =>
    have e : (side n k).bl - (side n k).c = rr n (k + 1) * -ctrT (ts n k) := by
      rw [side_bl hn]; simp only [side]; ring
    rw [e]; exact scale_le hn r0 (by rw [norm_neg]; exact c2)
  case o_mid =>
    have e : (side n k).mid - (side n k).c = rr n (k + 1) * -Complex.I + ((side n k).d - (side n k).c) := by
      rw [side_mid]; simp only [side]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := scale_le hn r0 (z := -Complex.I) (a := 1) (by rw [norm_neg, Complex.norm_I])
    have h3 : (side n k).r = rr n (k + 1) := rfl
    rw [h3]
    nlinarith
  case o_br =>
    have e : (side n k).br - (side n k).c = rr n (k + 1) * (((1 / ts n k + ts n (k + 1) : ℝ) : ℂ) - ctrT (ts n k)) := by
      rw [side_br]; simp only [side]; rw [B2]; push_cast; ring
    rw [e]; exact scale_le hn r0 c4
  case o_vl =>
    have e : (side n k).vl - (side n k).c
        = rr n (k + 1) * (((1 / ts n k + tan (be n k) : ℝ) : ℂ) * dirT (ts n k) - ctrT (ts n k)) := by
      rw [side_vl hn hk.le]; simp only [side]; ring
    rw [e]; exact scale_le hn r0 (c3 _ g1 b3)
  case o_vr =>
    have e : (side n k).vr - (side n k).c = rr n (k + 1) * (((1 / ts n k + ts n (k + 1) : ℝ) : ℂ)
        + ((ts n (k + 1) + tan (al n (k + 1)) : ℝ) : ℂ) * dirT (ts n (k + 1)) - ctrT (ts n k)) := by
      rw [side_vr]; simp only [side]; rw [B2]; push_cast; ring
    rw [e]; exact scale_le hn r0 (c5 _ g2 b4)
  case star =>
    intro x h1 h2
    have e2 : (side n k).d.re = -(LL n - bb n k - rr n (k + 1) * (1 / ts n k)) := by
      simp only [side, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, oo_re]; ring
    have e3 : (side n k).d.im = -(LL n - rr n (k + 1)) := by
      simp only [side, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, oo_im]; ring
    simp only [side] at h1 h2
    rw [e2, e3]
    have p1 : 0 ≤ rr n (k + 1) * ts n (k + 1) := by positivity
    have p2 : rr n (k + 1) ≤ rr n (k + 1) * (1 / ts n k) := le_mul_of_one_le_right r0.le hinv
    have := star_core (X := LL n - bb n k - rr n (k + 1) * (1 / ts n k)) (Y := LL n - rr n (k + 1)) (B := bb n k) (r := rr n (k + 1))
      (φ := x - π / 2) (by nlinarith) (by linarith) (by linarith [bb_step hn hk]) B0 r0.le r1 (by linarith) (by linarith)
    rw [cos_sub_pi_div_two, sin_sub_pi_div_two] at this
    have h3 : (side n k).r = rr n (k + 1) := rfl
    rw [h3]
    linarith

/-- the piece is below the centre -/
theorem low_side {ε : ℝ} (hε : ε < 1 / 1000) {k : ℕ} (hk : k < n) :
    (side n k).c.im + (gammaStar + ε / 2) * (side n k).r < 0 := by
  have h1 := ctr_im_le (ts_ge hn k) (ts_le hn hk.le)
  have r0 := rr_pos hn (k := k + 1) (by omega)
  have r1 := rr_le hn hk.le
  have h2 := LL_gt hn
  have h3 := gammaStar_mem.2
  have e3 : (side n k).c.im = -LL n + rr n (k + 1) * (ctrT (ts n k)).im := by
    simp only [side, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, oo_im]; ring
  have h4 : (side n k).r = rr n (k + 1) := rfl
  rw [e3, h4]
  nlinarith

/-! ### 3. the piece at the corner -/

/-- `2 α_0 < 45°` -/
theorem al_zero : al n 0 < π / 8 := by
  have hpi := pi_pos
  obtain ⟨a1, a2⟩ := al_mem hn (Nat.zero_le n)
  obtain ⟨-, -, -, h4⟩ := be_spec hn (Nat.zero_le n)
  have hu' := uT_le (ts_ge hn 0) (ts_le hn (Nat.zero_le n))
  obtain ⟨t1, t2⟩ := tStar_mem
  rw [← ts_zero (n := n)] at t1 t2
  have h8 : 1.2158 ≤ 1 / ts n 0 := by rw [le_div_iff₀ (by linarith)]; linarith
  have h5 := tan_al_nonneg hn (Nat.zero_le n)
  by_contra hc
  have hc := not_lt.1 hc
  have h6 : 1 ≤ tan (2 * al n 0) := by
    rw [← tan_pi_div_four]; exact tan_mono (by linarith) (by linarith) (by linarith)
  rw [tan_two_mul, le_div_iff₀ (by nlinarith)] at h6
  nlinarith

omit hn in
theorem exp_down (x : ℝ) : Complex.exp ((3 * π / 2 - x : ℝ) * Complex.I) = -Complex.I * conj (Complex.exp (x * Complex.I)) := by
  rw [conj_exp, (by ring : 3 * π / 2 - x = (-x + π / 2) + π), exp_add_pi, exp_quarter]; ring

omit hn in
theorem corner_mid : (corner n).mid = oo n := by
  have e := exp_zero'
  have hc : 0 < cos ((0 - -(π / 2)) / 2) := half_cos (by linarith [pi_pos]) (by linarith [pi_pos])
  simp only [Pc.mid, corner]
  rw [W_right hc, exp_zero', (by ring : (0 - -(π / 2)) / 2 = π / 4), tan_pi_div_four]
  push_cast; ring

/-- the corner piece is symmetric with respect to the diagonal -/
theorem corner_bl : (corner n).bl = oo n + Complex.I * conj ((corner n).br - oo n) := by
  have hpi := pi_pos
  have h1 := theta_pos hn 0
  have h2 := arctan_lt_pi_div_two (ts n 0)
  have hc : 0 < cos ((-(π / 2) - (3 * π / 2 - 2 * arctan (ts n 0) - 2 * π)) / 2) := half_cos (by linarith) (by linarith)
  have e : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    have := exp_quarter (-(π / 2))
    rw [neg_add_cancel, exp_zero'] at this
    linear_combination Complex.I * this + Complex.exp ((-(π / 2) : ℝ) * Complex.I) * Complex.I_sq
  rw [corner_br, bb]
  simp only [Pc.bl, corner]
  rw [W_right hc, e, (by ring : (-(π / 2) - (3 * π / 2 - 2 * arctan (ts n 0) - 2 * π)) / 2 = arctan (ts n 0)), tan_arctan]
  simp only [add_sub_cancel_left, Complex.conj_ofReal]
  push_cast
  linear_combination Complex.I_sq

theorem corner_vl : (corner n).vl = oo n + Complex.I * conj ((corner n).vr - oo n) := by
  have hpi := pi_pos
  obtain ⟨a1, a2⟩ := al_mem hn (Nat.zero_le n)
  have hc : 0 < cos ((3 * π / 2 - 2 * arctan (ts n 0) - (3 * π / 2 - 2 * arctan (ts n 0) - 2 * al n 0)) / 2) :=
    half_cos (by linarith) (by linarith)
  simp only [Pc.vl, Pc.vr, corner]
  rw [W_right hc, exp_down]
  unfold W
  rw [(by ring : (3 * π / 2 - 2 * arctan (ts n 0) - (3 * π / 2 - 2 * arctan (ts n 0) - 2 * al n 0)) / 2 = al n 0),
    (by ring : (2 * arctan (ts n 0) + 2 * al n 0 - 2 * arctan (ts n 0)) / 2 = al n 0)]
  simp only [map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination Complex.I_sq

omit hn in
/-- the corner circle has the radius `γ*` -/
theorem corner_sq : ((1 + ts n 0) / 2) ^ 2 + ((1 + ts n 0) / 2) ^ 2 = gammaStar ^ 2 := by
  have h := gammaStar_eq'
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [ts_zero, ← h]; linear_combination (gammaStar ^ 2 / 2) * h2

omit hn in
theorem corner_refl {z : ℂ} : ‖oo n + Complex.I * conj (z - oo n) - (corner n).c‖ = ‖z - (corner n).c‖ := by
  have e : oo n + Complex.I * conj (z - oo n) - (corner n).c = Complex.I * conj (z - (corner n).c) := by
    simp only [corner, map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (-((((1 + ts n 0) / 2 : ℝ) : ℂ))) * Complex.I_sq
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj]

theorem good_corner {ε : ℝ} (hε : 0 < ε) : (corner n).Good ε := by
  have hpi := pi_gt_d2
  have hpi2 := pi_lt_d2
  have t0 := ts_ge hn 0
  have t1 := ts_le hn (Nat.zero_le n)
  obtain ⟨hg1, hg2⟩ := gammaStar_mem
  obtain ⟨t2, t3⟩ := tStar_mem
  rw [← ts_zero (n := n)] at t2 t3
  obtain ⟨a1, a2⟩ := al_mem hn (Nat.zero_le n)
  have a3 := al_zero hn
  obtain ⟨-, -, -, h4⟩ := be_spec hn (Nat.zero_le n)
  have hu' := uT_le t0 t1
  have h8 : 1.2158 ≤ 1 / ts n 0 := by rw [le_div_iff₀ (by linarith)]; linarith
  have h5 := tan_al_nonneg hn (Nat.zero_le n)
  have hL := LL_gt hn
  obtain ⟨q1, -⟩ := theta_mem t0 t1
  have q2 : 2 * arctan (ts n 0) < π / 2 := by
    have := arctan_strictMono (by linarith : ts n 0 < 1)
    rw [arctan_one] at this; linarith
  have sq := corner_sq (n := n)
  have hbr : ‖(corner n).br - (corner n).c‖ ≤ gammaStar := by
    apply norm_le_of_sq (by linarith)
    rw [corner_br, bb]
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    linarith
  have hmid : ‖(corner n).mid - (corner n).c‖ ≤ gammaStar := by
    apply norm_le_of_sq (by linarith)
    rw [corner_mid]
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    linarith
  have hvr : ‖(corner n).vr - (corner n).c‖ ≤ gammaStar := by
    apply norm_le_of_sq (by linarith)
    rw [corner_vr, bb, rr]
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    have d1 := dir_sq t0 t1
    have d2 : (0.98118 : ℝ) ≤ (dirT (ts n 0)).im := sin_ge t0 t1
    have d3 : (dirT (ts n 0)).re ≤ 0.2 := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m, m = ts n 0 + tan (al n 0) := ⟨_, rfl⟩
    have m1 : 0 ≤ m := by linarith
    have m2 : m ≤ 1.24 := by linarith
    rw [← hm]
    have k1 : m ≤ (1 + ts n 0) * ((dirT (ts n 0)).im - (dirT (ts n 0)).re) := by
      have := mul_le_mul (by linarith : (1.8224 : ℝ) ≤ 1 + ts n 0) (by linarith : (0.78 : ℝ) ≤ (dirT (ts n 0)).im - (dirT (ts n 0)).re)
        (by norm_num) (by linarith)
      linarith
    have k2 := mul_nonneg m1 (sub_nonneg.2 k1)
    refine le_of_eq_of_le (b := gammaStar ^ 2 - m * ((1 + ts n 0) * ((dirT (ts n 0)).im - (dirT (ts n 0)).re) - m)) ?_ (by linarith)
    linear_combination sq + m ^ 2 * d1
  have hgr : gammaStar ≤ (gammaStar + ε / 2) * (corner n).r := by simp only [corner]; linarith
  constructor
  case hA => simp only [corner]; linarith
  case hU => simp only [corner]; linarith
  case hU2 => simp only [corner]; linarith
  case hD => simp only [corner]; linarith
  case hD2 => simp only [corner]; linarith
  case ha => simp only [corner]; linarith
  case hb => simp only [corner]; linarith
  case ha2 => simp only [corner]; linarith
  case hb2 => simp only [corner]; linarith
  case turn => simp only [corner]; linarith
  case r_pos => exact one_pos
  case cen =>
    apply norm_le_of_sq (by simp only [corner]; linarith)
    simp only [corner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    nlinarith
  case o_bl => rw [corner_bl hn, corner_refl]; exact hbr.trans hgr
  case o_mid => exact hmid.trans hgr
  case o_br => exact hbr.trans hgr
  case o_vl => rw [corner_vl hn, corner_refl]; exact hvr.trans hgr
  case o_vr => exact hvr.trans hgr
  case star =>
    intro x h1 h2
    have e2 : (corner n).d.re = -(LL n - 1) := by simp only [corner, Complex.add_re, Complex.one_re, Complex.I_re, oo_re]; ring
    have e3 : (corner n).d.im = -(LL n - 1) := by simp only [corner, Complex.add_im, Complex.one_im, Complex.I_im, oo_im]; ring
    have h3 : (corner n).r = 1 := rfl
    simp only [corner] at h1 h2
    rw [e2, e3, h3]
    -- `x = φ + 90°`, `0 ≤ φ ≤ 90°`
    have s1 : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have s2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have s3 := sin_sq_add_cos_sq x
    have s4 : 1 ≤ sin x - cos x := by nlinarith
    nlinarith

theorem low_corner {ε : ℝ} (hε : ε < 1 / 1000) : (corner n).c.im + (gammaStar + ε / 2) * (corner n).r < 0 := by
  have h2 := LL_gt hn
  have h3 := gammaStar_mem.2
  have t3 := tStar_mem.2
  rw [← ts_zero (n := n)] at t3
  simp only [corner, Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, Complex.I_im, oo_im]
  linarith

/-! ### 4. the middle of the side, and the other half -/

/-- the last piece before the middle meets its reflection -/
theorem match_middle : (side n (n - 1)).Match (side n (n - 1)).mir := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc := good_side hn (ε := 13 * ((1 - (sStar - kStar)) / (m + 1 : ℕ))) (by
    have := tStar_mem.2
    have h : (0:ℝ) < (m + 1 : ℕ) := by positivity
    have : 0 < (1 - (sStar - kStar)) / (m + 1 : ℕ) := div_pos (by linarith) h
    linarith) le_rfl (Nat.lt_succ_self m)
  have hl := ts_last hn
  have hL : bb (m + 1) (m + 1) = LL (m + 1) := rfl
  constructor
  · rw [hc.mir_bl, side_br, hL]
    simp only [oo, map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [hc.mir_vl, side_vr, hL, hl]
    have : dirT 1 = Complex.I := by apply Complex.ext <;> norm_num [dirT]
    rw [this]
    simp only [oo, map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I]; ring
  · simp only [Pc.mir, side]; rw [hl, arctan_one]; ring
  · simp only [Pc.mir, side, al, be]; rw [ite_eq_right (lt_irrefl _)]; ring

/-- the reflected corner is the corner turned by 90° -/
theorem corner_mir : (corner n).mir = (corner n).rot := by
  simp only [Pc.mir, Pc.rot, corner, Pc.mk.injEq]
  refine ⟨?_, ?_, trivial, by ring, by ring, by ring, by ring, trivial, trivial⟩
  · simp only [oo, map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((LL n : ℂ) - 1) * Complex.I_sq
  · simp only [oo, map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((LL n : ℂ) - (((1 + ts n 0) / 2 : ℝ) : ℂ)) * Complex.I_sq

/-- the pieces of one quarter: the corner, the pieces on the left half of a side, the reflected pieces -/
noncomputable def qp (n k : ℕ) : Pc := if k = 0 then corner n else if k ≤ n then side n (k - 1) else (side n (2 * n - k)).mir

omit hn in
theorem qp_zero : qp n 0 = corner n := rfl
omit hn in
theorem qp_left {k : ℕ} (hk : k < n) : qp n (k + 1) = side n k := by
  unfold qp; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
omit hn in
theorem qp_right {k : ℕ} (hk : k < n) : qp n (2 * n - k) = (side n k).mir := by
  unfold qp; rw [ite_eq_right (by omega), ite_eq_right (by omega), (by omega : 2 * n - (2 * n - k) = k)]

theorem good_qp {ε : ℝ} (hε : 0 < ε) (hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε) {k : ℕ} (hk : k < 2 * n + 1) : (qp n k).Good ε := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact good_corner hn hε
  rcases le_or_gt k n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qp_left h]; exact good_side hn hε hs h
  · obtain ⟨j, rfl, hj⟩ : ∃ j, k = 2 * n - j ∧ j < n := ⟨2 * n - k, by omega, by omega⟩
    rw [qp_right hj]; exact (good_side hn hε hs hj).mir

theorem low_qp {ε : ℝ} (hε : ε < 1 / 1000) {k : ℕ} (hk : k < 2 * n + 1) :
    (qp n k).c.im + (gammaStar + ε / 2) * (qp n k).r < 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact low_corner hn hε
  rcases le_or_gt k n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qp_left h]; exact low_side hn hε h
  · obtain ⟨j, rfl, hj⟩ : ∃ j, k = 2 * n - j ∧ j < n := ⟨2 * n - k, by omega, by omega⟩
    rw [qp_right hj]
    have := low_side hn hε hj
    simpa only [Pc.mir, Complex.neg_im, Complex.conj_im, neg_neg] using this

theorem match_qp {ε : ℝ} (hε : 0 < ε) (hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε) {k : ℕ} (hk : k < 2 * n) :
    (qp n k).Match (qp n (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [qp_left hn]; exact match_corner hn
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qp_left (by omega), qp_left h]; exact match_side hn h
  · have := match_middle hn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qp_left (by omega), (by omega : j + 1 + 1 = 2 * (j + 1) - j), qp_right (by omega)]
    exact this
  · obtain ⟨j, rfl, hj⟩ : ∃ j, k = 2 * n - (j + 1) ∧ j + 1 < n := ⟨2 * n - k - 1, by omega, by omega⟩
    rw [qp_right hj, (by omega : 2 * n - (j + 1) + 1 = 2 * n - j), qp_right (by omega)]
    exact (match_side hn hj).mir (good_side hn hε hs (by omega)) (good_side hn hε hs hj)

theorem match_last {ε : ℝ} (hε : 0 < ε) (hs : 13 * ((1 - (sStar - kStar)) / n) ≤ ε) :
    (qp n (2 * n)).Match (qp n 0).rot := by
  have h := (match_corner hn).mir (good_corner hn hε) (good_side hn hε hs hn)
  rw [corner_mir hn] at h
  have e := qp_right (n := n) hn
  rw [Nat.sub_zero] at e
  rw [e]; exact h

/-- the bases of the side pieces lie on the lower side of the square -/
theorem qp_base {k : ℕ} (h0 : 0 < k) (hk : k < 2 * n + 1) : (qp n k).A = 0 ∧ (qp n k).A' = 0 := by
  rcases le_or_gt k n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [qp_left h]; exact ⟨rfl, rfl⟩
  · obtain ⟨j, rfl, hj⟩ : ∃ j, k = 2 * n - j ∧ j < n := ⟨2 * n - k, by omega, by omega⟩
    rw [qp_right hj]; exact ⟨neg_zero, neg_zero⟩

end

end RoundLean.Chain
