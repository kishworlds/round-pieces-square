/-
The region inside a star-shaped polygon (`RegionStmt` in `Assembly/Steps.lean`): it is open, bounded and star-shaped, its frontier is the
polygon, and near each boundary point it is a half disk or a sector.  The plane is cut into the `n` cones over the edges; each point
`z ≠ 0` lies in exactly one half-open cone, because the angles of the cones add up to `2π`.  The Jordan curve theorem is not used.
-/
import RoundLean.ConformalMap.RegionMap

open Metric Set Filter Topology

namespace RoundLean.Assembly

/-! ### cross products in polar form -/

theorem cross_polar (u : ℂ) (r₁ r₂ x y : ℝ) :
    cross 0 (u * (r₁ * Complex.exp (x * Complex.I))) (u * (r₂ * Complex.exp (y * Complex.I)))
      = Complex.normSq u * r₁ * r₂ * Real.sin (y - x) := by
  unfold cross
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.normSq_apply]
  rw [Real.sin_sub]; ring

theorem cross_smul (a b : ℂ) (s t : ℝ) : cross 0 a (s * a + t * b) = t * cross 0 a b ∧ cross 0 (s * a + t * b) b = s * cross 0 a b := by
  unfold cross
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor <;> ring

/-- coordinates in the basis `a, b` -/
theorem basis_eq {a b : ℂ} (h : cross 0 a b ≠ 0) (z : ℂ) :
    z = ((cross 0 z b / cross 0 a b : ℝ) : ℂ) * a + ((cross 0 a z / cross 0 a b : ℝ) : ℂ) * b := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring

/-- on the line through `a, b` the coordinates add up to 1 -/
theorem cross_sum (a b : ℂ) (s t : ℝ) : cross a b (s * a + t * b) = (1 - s - t) * cross 0 a b := by
  unfold cross
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem div_im_pos {a b : ℂ} (h : 0 < cross 0 a b) : 0 < (b / a).im := by
  have ha : a ≠ 0 := by rintro rfl; simp [cross] at h
  have h1 := Complex.normSq_pos.2 ha
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ h1
  unfold cross at h
  simp only [Complex.zero_re, Complex.zero_im, sub_zero] at h
  linarith

theorem arg_mem_of_im_pos {w : ℂ} (h : 0 < w.im) : 0 < w.arg ∧ w.arg < Real.pi := by
  constructor
  · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h5 => by
      have := (Complex.arg_eq_zero_iff.1 h5.symm).2; linarith
  · exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h5 => by
      have := (Complex.arg_eq_pi_iff.1 h5).2; linarith

/-- polar form with the angle in `[0, 2π)` -/
theorem exists_polar (w : ℂ) : ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ w = ‖w‖ * Complex.exp (φ * Complex.I) := by
  have hpi := Real.pi_pos
  have h := (Complex.norm_mul_exp_arg_mul_I w).symm
  rcases le_or_gt 0 w.arg with h1 | h1
  · exact ⟨w.arg, h1, by linarith [Complex.arg_le_pi w], h⟩
  · refine ⟨w.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg w], by linarith, ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
    exact h

/-- two angles in `[0, 2π)` with the same direction are equal -/
theorem polar_unique {r₁ r₂ x y : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hx : 0 ≤ x) (hx' : x < 2 * Real.pi) (hy : 0 ≤ y) (hy' : y < 2 * Real.pi)
    (h : (r₁ : ℂ) * Complex.exp (x * Complex.I) = r₂ * Complex.exp (y * Complex.I)) : r₁ = r₂ ∧ x = y := by
  have h3 := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h₁, abs_of_pos h₂] at h3
  refine ⟨h3, ?_⟩
  rw [h3] at h
  obtain ⟨n, hn⟩ := exp_mul_I_eq (mul_left_cancel₀ (by exact_mod_cast h₂.ne') h)
  have h4 : n = 0 := by
    apply int_eq_zero_of_abs
    rw [abs_lt]; constructor <;> linarith
  rw [hn, h4]; simp

/-! ### the cones -/

namespace StarPoly

variable {n : ℕ} {v : ℕ → ℂ}

theorem pos (h : StarPoly n v) : 0 < n := by have := h.three; omega

theorem ne (h : StarPoly n v) (k : ℕ) : v k ≠ 0 := by
  intro h0
  have := h.left k
  rw [h0] at this; simp [cross] at this

/-- the angle of the cone `k` -/
noncomputable def al (v : ℕ → ℂ) (k : ℕ) : ℝ := (v (k + 1) / v k).arg
/-- the angle from `v 0` to `v k` -/
noncomputable def Th (v : ℕ → ℂ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, al v i

theorem Th_succ (v : ℕ → ℂ) (k : ℕ) : Th v (k + 1) = Th v k + al v k := Finset.sum_range_succ _ _
theorem Th_zero (v : ℕ → ℂ) : Th v 0 = 0 := Finset.sum_range_zero _

theorem al_mem (h : StarPoly n v) (k : ℕ) : 0 < al v k ∧ al v k < Real.pi := arg_mem_of_im_pos (div_im_pos (h.left k))

theorem Th_n (h : StarPoly n v) : Th v n = 2 * Real.pi := h.once

theorem Th_mono (h : StarPoly n v) : StrictMono (Th v) :=
  strictMono_nat_of_lt_succ fun k => by rw [Th_succ]; linarith [(h.al_mem k).1]

theorem v_polar (h : StarPoly n v) (k : ℕ) : v k = v 0 * (((‖v k‖ / ‖v 0‖ : ℝ) : ℂ) * Complex.exp (Th v k * Complex.I)) := by
  induction k with
  | zero =>
    have := norm_pos_iff.2 (h.ne 0)
    rw [Th_zero, div_self this.ne']; simp
  | succ k ih =>
    have h1 := h.ne k
    have h2 : v (k + 1) = v k * (v (k + 1) / v k) := by field_simp
    have h3 := (Complex.norm_mul_exp_arg_mul_I (v (k + 1) / v k)).symm
    have h4 := (norm_pos_iff.2 h1).ne'
    have h5 := (norm_pos_iff.2 (h.ne 0)).ne'
    have e : ((‖v (k + 1)‖ / ‖v 0‖ : ℝ) : ℂ) = ((‖v k‖ / ‖v 0‖ : ℝ) : ℂ) * ((‖v (k + 1) / v k‖ : ℝ) : ℂ) := by
      rw [norm_div, ← Complex.ofReal_mul]; congr 1; field_simp
    calc v (k + 1) = v k * (v (k + 1) / v k) := h2
      _ = v 0 * (((‖v k‖ / ‖v 0‖ : ℝ) : ℂ) * Complex.exp (Th v k * Complex.I)) * (‖v (k + 1) / v k‖ * Complex.exp (al v k * Complex.I)) := by
          rw [← ih, al, ← h3]
      _ = _ := by rw [e, Th_succ, Complex.ofReal_add, add_mul, Complex.exp_add]; ring

/-- a point with the angle between those of `v k` and `v (k+1)` lies in the cone `k` -/
theorem mem_cone (h : StarPoly n v) (k : ℕ) {r β : ℝ} (hr : 0 < r) (h1 : Th v k ≤ β) (h2 : β < Th v (k + 1)) :
    0 < cross 0 (v 0 * (r * Complex.exp (β * Complex.I))) (v (k + 1)) ∧ 0 ≤ cross 0 (v k) (v 0 * (r * Complex.exp (β * Complex.I))) := by
  have h0 := Complex.normSq_pos.2 (h.ne 0)
  have hp : ∀ k, 0 < ‖v k‖ / ‖v 0‖ := fun k => div_pos (norm_pos_iff.2 (h.ne k)) (norm_pos_iff.2 (h.ne 0))
  have hs := Th_succ v k
  have ha := h.al_mem k
  constructor
  · rw [h.v_polar (k + 1), cross_polar]
    have := hp (k + 1)
    have := Real.sin_pos_of_pos_of_lt_pi (x := Th v (k + 1) - β) (by linarith) (by linarith)
    positivity
  · rw [h.v_polar k, cross_polar]
    have := hp k
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - Th v k) (by linarith) (by linarith)
    positivity

/-- every point `z ≠ 0` lies in one of the half-open cones -/
theorem exists_cone (h : StarPoly n v) {z : ℂ} (hz : z ≠ 0) : ∃ k < n, 0 < cross 0 z (v (k + 1)) ∧ 0 ≤ cross 0 (v k) z := by
  classical
  obtain ⟨β, b0, b1, hb⟩ := exists_polar (z / v 0)
  have hz' : z = v 0 * (‖z / v 0‖ * Complex.exp (β * Complex.I)) := by
    rw [← hb]; have := h.ne 0; field_simp
  have hr : 0 < ‖z / v 0‖ := norm_pos_iff.2 (div_ne_zero hz (h.ne 0))
  have hn := h.pos
  have hex : ∃ k, β < Th v (k + 1) := ⟨n - 1, by rw [Nat.sub_add_cancel hn, h.Th_n]; exact b1⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have := Nat.find_min' hex (m := n - 1) (by rw [Nat.sub_add_cancel hn, h.Th_n]; exact b1)
    omega
  · have h1 := Nat.find_spec hex
    have h2 : Th v (Nat.find hex) ≤ β := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
      · rw [h3, Th_zero]; exact b0
      · have h4 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        rw [Nat.sub_add_cancel h3] at h4
        exact not_lt.1 h4
    have := h.mem_cone _ hr h2 h1
    rwa [← hz'] at this

/-- the angle of a point of the cone `k` -/
theorem cone_angle (h : StarPoly n v) {k : ℕ} {z : ℂ} (h1 : 0 < cross 0 z (v (k + 1))) (h2 : 0 ≤ cross 0 (v k) z) :
    ∃ r β : ℝ, 0 < r ∧ Th v k ≤ β ∧ β < Th v (k + 1) ∧ z = v 0 * (r * Complex.exp (β * Complex.I)) := by
  have hk := h.ne k
  have hD := h.left k
  have hz : z ≠ 0 := by rintro rfl; simp [cross] at h1
  have hw : z / v k ≠ 0 := div_ne_zero hz hk
  obtain ⟨a1, a2⟩ := h.al_mem k
  -- the angle seen from `v k`
  have him : 0 ≤ (z / v k).im := by
    have h3 := Complex.normSq_pos.2 hk
    rw [Complex.div_im, ← sub_div]
    refine div_nonneg ?_ h3.le
    unfold cross at h2
    simp only [Complex.zero_re, Complex.zero_im, sub_zero] at h2
    linarith
  have hpos := (Complex.norm_mul_exp_arg_mul_I (z / v k)).symm
  have hpos' := (Complex.norm_mul_exp_arg_mul_I (v (k + 1) / v k)).symm
  set γ := (z / v k).arg
  have g1 : 0 ≤ γ := Complex.arg_nonneg_iff.2 him
  have g2 : γ ≤ Real.pi := Complex.arg_le_pi _
  have e1 : z = v k * (‖z / v k‖ * Complex.exp (γ * Complex.I)) := by rw [← hpos]; field_simp
  have e2 : v (k + 1) = v k * (‖v (k + 1) / v k‖ * Complex.exp (al v k * Complex.I)) := by rw [al, ← hpos']; field_simp
  have g3 : γ < al v k := by
    rw [e1, e2, cross_polar] at h1
    have p1 : 0 ≤ Complex.normSq (v k) * ‖z / v k‖ * ‖v (k + 1) / v k‖ := by
      have := Complex.normSq_nonneg (v k); positivity
    have p2 := pos_of_mul_pos_right h1 p1
    by_contra hcon
    have p3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := γ - al v k) (by linarith) (by linarith)
    rw [← neg_sub, Real.sin_neg] at p2
    linarith
  refine ⟨‖v k‖ / ‖v 0‖ * ‖z / v k‖, Th v k + γ, ?_, by linarith, by rw [Th_succ]; linarith, ?_⟩
  · exact mul_pos (div_pos (norm_pos_iff.2 hk) (norm_pos_iff.2 (h.ne 0))) (norm_pos_iff.2 hw)
  · have e3 : z = v 0 * (((‖v k‖ / ‖v 0‖ : ℝ) : ℂ) * Complex.exp (Th v k * Complex.I)) * (‖z / v k‖ * Complex.exp (γ * Complex.I)) := by
      rw [← h.v_polar k]; exact e1
    refine e3.trans ?_
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]; ring

/-- the half-open cones are disjoint -/
theorem cone_unique (h : StarPoly n v) {k j : ℕ} (hk : k < n) (hj : j < n) {z : ℂ} (h1 : 0 < cross 0 z (v (k + 1)))
    (h2 : 0 ≤ cross 0 (v k) z) (h3 : 0 < cross 0 z (v (j + 1))) (h4 : 0 ≤ cross 0 (v j) z) : k = j := by
  obtain ⟨r, β, hr, b1, b2, e⟩ := h.cone_angle h1 h2
  obtain ⟨r', β', hr', b1', b2', e'⟩ := h.cone_angle h3 h4
  have h0 : ∀ m, 0 ≤ Th v m := fun m => by rw [← Th_zero v]; exact h.Th_mono.monotone (Nat.zero_le m)
  have hn : ∀ m, m < n → Th v (m + 1) ≤ 2 * Real.pi := fun m hm => by rw [← h.Th_n]; exact h.Th_mono.monotone hm
  have hb := (polar_unique hr hr' ((h0 k).trans b1) (b2.trans_le (hn k hk)) ((h0 j).trans b1') (b2'.trans_le (hn j hj))
    (mul_left_cancel₀ (h.ne 0) (e.symm.trans e'))).2
  rw [← hb] at b1' b2'
  have c1 := h.Th_mono.lt_iff_lt.1 (b1.trans_lt b2')
  have c2 := h.Th_mono.lt_iff_lt.1 (b1'.trans_lt b2)
  omega

/-! ### the region -/

theorem v_mod (h : StarPoly n v) (k : ℕ) : v (k % n) = v k := Function.Periodic.map_mod_nat (f := v) h.per k
theorem v_mod_succ (h : StarPoly n v) (k : ℕ) : v (k % n + 1) = v (k + 1) := by
  rw [← h.v_mod (k % n + 1), Nat.mod_add_mod, h.v_mod]

/-- on a closed cone, "inside" means "to the left of the edge" -/
theorem mem_region_iff (h : StarPoly n v) {k : ℕ} {z : ℂ} (h1 : 0 ≤ cross 0 z (v (k + 1))) (h2 : 0 ≤ cross 0 (v k) z) :
    z ∈ region n v ↔ 0 < cross (v k) (v (k + 1)) z := by
  -- the value `s + t` does not depend on the cone
  have hval : ∀ j < n, ∀ w : ℂ, w ≠ 0 → 0 ≤ cross 0 w (v (j + 1)) → 0 ≤ cross 0 (v j) w →
      ∃ i < n, 0 < cross 0 w (v (i + 1)) ∧ 0 ≤ cross 0 (v i) w ∧
        cross (v i) (v (i + 1)) w / cross 0 (v i) (v (i + 1)) = cross (v j) (v (j + 1)) w / cross 0 (v j) (v (j + 1)) := by
    intro j hj w hw g1 g2
    rcases g1.lt_or_eq with g3 | g3
    · exact ⟨j, hj, g3, g2, rfl⟩
    -- `w` is on the ray of `v (j+1)`
    have hD := h.left j
    have hD' := h.left (j + 1)
    have e := basis_eq hD.ne' w
    rw [← g3, zero_div, Complex.ofReal_zero, zero_mul, zero_add] at e
    set t := cross 0 (v j) w / cross 0 (v j) (v (j + 1)) with ht
    have ht0 : 0 < t := lt_of_le_of_ne (div_nonneg g2 hD.le) fun h0 => hw (by rw [e, ← h0]; simp)
    have hm := h.v_mod (j + 1)
    have hm' := h.v_mod_succ (j + 1)
    have a1 := cross_smul (v (j + 1)) (v (j + 1 + 1)) t 0
    have a2 := cross_sum (v (j + 1)) (v (j + 1 + 1)) t 0
    have a3 := cross_sum (v j) (v (j + 1)) 0 t
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, sub_zero] at a1 a2 a3
    rw [← e] at a1 a2 a3
    refine ⟨(j + 1) % n, Nat.mod_lt _ h.pos, ?_, ?_, ?_⟩
    · rw [hm', a1.2]; positivity
    · rw [hm, a1.1]
    · rw [hm, hm', a2, a3, mul_div_cancel_right₀ _ hD'.ne', mul_div_cancel_right₀ _ hD.ne']
  -- it is enough to look at `k < n`
  have hk : k % n < n := Nat.mod_lt _ h.pos
  rw [← h.v_mod k, ← h.v_mod_succ k]
  rw [← h.v_mod_succ k] at h1
  rw [← h.v_mod k] at h2
  set j := k % n
  have hD := h.left j
  constructor
  · rintro ⟨i, hi, s, t, hs, ht, hst, e⟩
    have hDi := h.left i
    have b1 := cross_smul (v i) (v (i + 1)) s t
    have b2 := cross_sum (v i) (v (i + 1)) s t
    rw [← e] at b1 b2
    by_cases hz : z = 0
    · have : cross (v j) (v (j + 1)) z = cross 0 (v j) (v (j + 1)) := by
        rw [hz]; unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring
      rw [this]; exact hD
    obtain ⟨i₁, hi₁, c1, c2, c3⟩ := hval i hi z hz (by rw [b1.2]; positivity) (by rw [b1.1]; positivity)
    obtain ⟨i₂, hi₂, d1, d2, d3⟩ := hval j hk z hz h1 h2
    have hii := h.cone_unique hi₁ hi₂ c1 c2 d1 d2
    subst hii
    rw [c3] at d3
    have h5 : 0 < cross (v i) (v (i + 1)) z / cross 0 (v i) (v (i + 1)) := by
      rw [b2, mul_div_cancel_right₀ _ hDi.ne']; linarith
    rw [d3] at h5
    exact (div_pos_iff_of_pos_right hD).1 h5
  · intro h3
    refine ⟨j, hk, _, _, div_nonneg h1 hD.le, div_nonneg h2 hD.le, ?_, basis_eq hD.ne' z⟩
    have b2 := cross_sum (v j) (v (j + 1)) (cross 0 z (v (j + 1)) / cross 0 (v j) (v (j + 1))) (cross 0 (v j) z / cross 0 (v j) (v (j + 1)))
    rw [← basis_eq hD.ne' z] at b2
    rw [b2] at h3
    linarith [(mul_pos_iff_of_pos_right hD).1 h3]

/-- the closed cones cover the plane -/
theorem exists_closed_cone (h : StarPoly n v) (z : ℂ) : ∃ k < n, 0 ≤ cross 0 z (v (k + 1)) ∧ 0 ≤ cross 0 (v k) z := by
  by_cases hz : z = 0
  · exact ⟨0, h.pos, by rw [hz]; simp [cross], by rw [hz]; simp [cross]⟩
  · obtain ⟨k, hk, h1, h2⟩ := h.exists_cone hz
    exact ⟨k, hk, h1.le, h2⟩

theorem cont_cross_left (b : ℂ) : Continuous fun z => cross 0 z b := by unfold cross; fun_prop

theorem isOpen_cone (a b : ℂ) : IsOpen {z | 0 < cross 0 z a ∧ 0 < cross 0 b z} := by
  have h1 : IsOpen {z | 0 < cross 0 z a} := isOpen_lt continuous_const (cont_cross_left a)
  have h2 : IsOpen {z | 0 < cross 0 b z} := isOpen_lt continuous_const (continuous_cross 0 b)
  exact h1.inter h2

theorem isOpen_region (h : StarPoly n v) : IsOpen (region n v) := by
  have e : (region n v)ᶜ = ⋃ k ∈ Finset.range n,
      {z | 0 ≤ cross 0 z (v (k + 1))} ∩ ({z | 0 ≤ cross 0 (v k) z} ∩ {z | cross (v k) (v (k + 1)) z ≤ 0}) := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop]
    constructor
    · intro hz
      obtain ⟨k, hk, h1, h2⟩ := h.exists_closed_cone z
      exact ⟨k, hk, h1, h2, not_lt.1 fun h3 => hz ((h.mem_region_iff h1 h2).2 h3)⟩
    · rintro ⟨k, hk, h1, h2, h3⟩ hz
      exact absurd ((h.mem_region_iff h1 h2).1 hz) (not_lt.2 h3)
  rw [← isClosed_compl_iff, e]
  refine isClosed_biUnion_finset fun k _ => ?_
  exact (isClosed_le continuous_const (cont_cross_left _)).inter
    ((isClosed_le continuous_const (continuous_cross _ _)).inter (isClosed_le (continuous_cross _ _) continuous_const))

theorem isBounded_region (n : ℕ) (v : ℕ → ℂ) : Bornology.IsBounded (region n v) := by
  refine (isBounded_closedBall (x := (0:ℂ)) (r := ∑ k ∈ Finset.range n, (‖v k‖ + ‖v (k + 1)‖))).subset ?_
  rintro z ⟨k, hk, s, t, hs, ht, hst, rfl⟩
  rw [mem_closedBall_zero_iff]
  have h1 : ‖(s : ℂ) * v k + t * v (k + 1)‖ ≤ ‖v k‖ + ‖v (k + 1)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (norm_nonneg (v k))
    have := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) (norm_nonneg (v (k + 1)))
    linarith
  exact h1.trans (Finset.single_le_sum (f := fun k => ‖v k‖ + ‖v (k + 1)‖) (fun _ _ => by positivity) (Finset.mem_range.2 hk))

theorem zero_mem (h : StarPoly n v) : (0 : ℂ) ∈ region n v := ⟨0, h.pos, 0, 0, le_rfl, le_rfl, by norm_num, by simp⟩

theorem starConvex_region (n : ℕ) (v : ℕ → ℂ) : StarConvex ℝ 0 (region n v) := by
  rw [starConvex_zero_iff]
  rintro z ⟨k, hk, s, t, hs, ht, hst, rfl⟩ c hc0 hc1
  refine ⟨k, hk, c * s, c * t, mul_nonneg hc0 hs, mul_nonneg hc0 ht, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ s + t by linarith)
    linarith
  · rw [Complex.real_smul]; push_cast; ring

/-- the curve `pl v` on an edge -/
theorem pl_eq (v : ℕ → ℂ) (k : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    pl v (k + s) = ((1 - s : ℝ) : ℂ) * v k + (s : ℂ) * v (k + 1) := by
  rw [pl_add v k h0 h1]; unfold dirOut; push_cast; ring

theorem pl_injOn (h : StarPoly n v) : InjOn (pl v) (Ico (0 : ℝ) n) := by
  have key : ∀ t ∈ Ico (0:ℝ) n, ∃ k < n, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ t = k + s := by
    intro t ht
    have h1 := Nat.floor_le ht.1
    have h2 := Nat.lt_floor_add_one t
    refine ⟨⌊t⌋₊, ?_, t - ⌊t⌋₊, by linarith, by linarith, by ring⟩
    have := h1.trans_lt ht.2
    exact_mod_cast this
  intro t ht t' ht' heq
  obtain ⟨k, hk, s, s0, s1, rfl⟩ := key t ht
  obtain ⟨j, hj, s', s0', s1', rfl⟩ := key t' ht'
  have a1 := cross_smul (v k) (v (k + 1)) (1 - s) s
  have a2 := cross_smul (v j) (v (j + 1)) (1 - s') s'
  rw [← pl_eq v k s0 s1] at a1
  rw [← pl_eq v j s0' s1', ← heq] at a2
  have hD := h.left k
  have hD' := h.left j
  have hkj := h.cone_unique hk hj (by rw [a1.2]; exact mul_pos (by linarith) hD) (by rw [a1.1]; positivity)
    (by rw [a2.2]; exact mul_pos (by linarith) hD') (by rw [a2.1]; positivity)
  subst hkj
  have := mul_right_cancel₀ hD.ne' (a1.1.symm.trans a2.1)
  rw [this]

/-! ### sectors at the boundary -/

/-- **the middle of an edge**: a half disk -/
theorem sector_edge (h : StarPoly n v) (k : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∃ ρ, SectorAt (region n v) (pl v (k + s)) (dirOut v k) 1 ρ := by
  have hD := h.left k
  set w := pl v (k + s) with hw
  have a1 := cross_smul (v k) (v (k + 1)) (1 - s) s
  rw [← pl_eq v k h0.le h1, ← hw] at a1
  have a2 := cross_sum (v k) (v (k + 1)) (1 - s) s
  rw [← pl_eq v k h0.le h1, ← hw] at a2
  have hopen := isOpen_cone (v (k + 1)) (v k)
  have hmem : w ∈ {z | 0 < cross 0 z (v (k + 1)) ∧ 0 < cross 0 (v k) z} :=
    ⟨by rw [a1.2]; exact mul_pos (by linarith) hD, by rw [a1.1]; positivity⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen w hmem
  have hl : dirOut v k ≠ 0 := by
    intro h2
    have h3 : v (k + 1) = v k := sub_eq_zero.1 h2
    rw [h3] at hD; unfold cross at hD; simp only [Complex.zero_re, Complex.zero_im] at hD
    linarith [show (v k).re * (v k).im - (v k).im * (v k).re = 0 by ring]
  have hl0 := norm_pos_iff.2 hl
  refine ⟨r / ‖dirOut v k‖, hl, one_pos, by norm_num, by positivity, ?_⟩
  have hsec : ∀ ζ : ℂ, sec w (dirOut v k) 1 ζ = w + dirOut v k * ζ := fun ζ => by unfold sec; rw [Complex.ofReal_one, Complex.cpow_one]
  have hside : ∀ ζ : ℂ, cross (v k) (v (k + 1)) (w + dirOut v k * ζ) = Complex.normSq (dirOut v k) * ζ.im := by
    intro ζ
    have e : cross (v k) (v (k + 1)) (w + dirOut v k * ζ) = cross (v k) (v (k + 1)) w + Complex.normSq (dirOut v k) * ζ.im := by
      unfold cross dirOut
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
      ring
    rw [e, a2]; ring
  have hN := Complex.normSq_pos.2 hl
  rw [Real.rpow_one, mul_div_cancel₀ _ hl0.ne']
  ext q
  constructor
  · rintro ⟨ζ, ⟨g1, g2⟩, rfl⟩
    rw [hsec]
    have g3 : w + dirOut v k * ζ ∈ ball w r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm]
      exact (lt_div_iff₀ hl0).1 g1
    have g4 := hball g3
    exact ⟨(h.mem_region_iff g4.1.le g4.2.le).2 (by rw [hside]; positivity), g3⟩
  · rintro ⟨g1, g2⟩
    have g4 := hball g2
    have e : q = w + dirOut v k * ((q - w) / dirOut v k) := by field_simp; ring
    refine ⟨(q - w) / dirOut v k, ⟨?_, ?_⟩, by rw [hsec, ← e]⟩
    · rw [mem_ball, dist_eq_norm] at g2
      rw [norm_div]; exact (div_lt_div_iff_of_pos_right hl0).2 g2
    · have g5 := (h.mem_region_iff g4.1.le g4.2.le).1 g1
      rw [e, hside] at g5
      exact pos_of_mul_pos_right g5 hN.le

/-- which points are powers `ζ^e` of points of the half disk -/
theorem power_image {e ρ : ℝ} (he : 0 < e) (he2 : e < 2) (hρ : 0 < ρ) {u : ℂ} {φ : ℝ} (hu : u ≠ 0) (h0 : 0 ≤ φ) (h1 : φ < 2 * Real.pi)
    (hφ : u = ‖u‖ * Complex.exp (φ * Complex.I)) :
    (∃ ζ ∈ halfDisk ρ, ζ ^ (e : ℂ) = u) ↔ (0 < φ ∧ φ < Real.pi * e) ∧ ‖u‖ < ρ ^ e := by
  have hpi := Real.pi_pos
  have hu0 := norm_pos_iff.2 hu
  constructor
  · rintro ⟨ζ, ⟨g1, g2⟩, g3⟩
    have hζ : ζ ≠ 0 := by rintro rfl; simp at g2
    obtain ⟨a1, a2⟩ := arg_mem_of_im_pos g2
    have e1 : ζ ^ (e : ℂ) = ((‖ζ‖ ^ e : ℝ) : ℂ) * Complex.exp ((e * ζ.arg : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hζ, Real.rpow_def_of_pos (norm_pos_iff.2 hζ), Complex.ofReal_exp, ← Complex.exp_add, Complex.log]
      congr 1; push_cast; ring
    have b1 : 0 < e * ζ.arg := mul_pos he a1
    have b2 : e * ζ.arg < Real.pi * e := by rw [mul_comm e]; exact mul_lt_mul_of_pos_right a2 he
    have b3 : Real.pi * e < 2 * Real.pi := by nlinarith
    obtain ⟨c1, c2⟩ := polar_unique hu0 (Real.rpow_pos_of_pos (norm_pos_iff.2 hζ) e) h0 h1 b1.le (b2.trans b3)
      (by rw [← hφ, ← g3, e1])
    refine ⟨⟨by rw [c2]; exact b1, by rw [c2]; exact b2⟩, ?_⟩
    rw [c1]; exact Real.rpow_lt_rpow (norm_nonneg _) g1 he
  · rintro ⟨⟨g1, g2⟩, g3⟩
    set L : ℂ := ((Real.log ‖u‖ / e : ℝ) : ℂ) + ((φ / e : ℝ) : ℂ) * Complex.I with hL
    have im : L.im = φ / e := by rw [hL]; simp
    have re : L.re = Real.log ‖u‖ / e := by rw [hL]; simp
    have b1 : 0 < φ / e := div_pos g1 he
    have b2 : φ / e < Real.pi := (div_lt_iff₀ he).2 g2
    have hlog : Complex.log (Complex.exp L) = L := Complex.log_exp (by rw [im]; linarith) (by rw [im]; exact b2.le)
    refine ⟨Complex.exp L, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.norm_exp, re, ← Real.lt_log_iff_exp_lt hρ, div_lt_iff₀ he, mul_comm, ← Real.log_rpow hρ]
      exact Real.log_lt_log hu0 g3
    · rw [Complex.exp_im, im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi b1 b2)
    · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]
      have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
      have e1 : L * e = ((Real.log ‖u‖ : ℝ) : ℂ) + φ * Complex.I := by rw [hL]; push_cast; field_simp
      rw [e1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu0, ← hφ]

/-- the angles: `a` is the angle to the centre, `τ` the turn; the two half planes of the two cones give the sector `0 < φ < π - τ` -/
theorem sector_logic {a τ φ : ℝ} (a0 : 0 < a) (a1 : a < Real.pi) (b0 : 0 < a + τ) (b1 : a + τ < Real.pi) (h0 : 0 ≤ φ)
    (h1 : φ < 2 * Real.pi) : ((Real.sin (φ - a) ≤ 0 ∧ 0 < Real.sin φ) ∨ (0 ≤ Real.sin (φ - a) ∧ 0 < Real.sin (φ + τ))) ↔
      0 < φ ∧ φ < Real.pi - τ := by
  have hpi := Real.pi_pos
  constructor
  · rintro (⟨g1, g2⟩ | ⟨g1, g2⟩)
    · have c1 : 0 < φ := lt_of_le_of_ne h0 fun h => by rw [← h, Real.sin_zero] at g2; exact lt_irrefl _ g2
      have c2 : φ < Real.pi := by
        by_contra hcon
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      refine ⟨c1, ?_⟩
      by_contra hcon
      have := Real.sin_pos_of_pos_of_lt_pi (x := φ - a) (by linarith) (by linarith)
      linarith
    · have c1 : a ≤ φ := by
        by_contra hcon
        have := Real.sin_pos_of_pos_of_lt_pi (x := a - φ) (by linarith) (by linarith)
        rw [← neg_sub, Real.sin_neg] at this
        linarith
      have c2 : φ ≤ a + Real.pi := by
        by_contra hcon
        have := Real.sin_pos_of_pos_of_lt_pi (x := φ - a - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      refine ⟨by linarith, ?_⟩
      by_contra hcon
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := φ + τ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
  · rintro ⟨g1, g2⟩
    rcases le_total φ a with g3 | g3
    · left
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a - φ) (by linarith) (by linarith)
      rw [← neg_sub, Real.sin_neg] at this
      exact ⟨by linarith, Real.sin_pos_of_pos_of_lt_pi g1 (by linarith)⟩
    · right
      exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

/-- **a vertex** -/
theorem sector_vertex (h : StarPoly n v) (k : ℕ) : ∃ ρ, SectorAt (region n v) (v k) (dirOut v k) (expAt n v k) ρ := by
  have hpi := Real.pi_pos
  have hn := h.pos
  -- the vertex before
  set m := k + n - 1 with hm
  have hm1 : v (m + 1) = v k := by rw [hm, show k + n - 1 + 1 = k + n by omega]; exact h.per k
  set d := dirOut v k with hd
  set d' := v k - v m with hd'
  have hDk := h.left k
  have hDm := h.left m
  rw [hm1] at hDm
  have hd0 : d ≠ 0 := by
    intro h2
    have h3 : v (k + 1) = v k := sub_eq_zero.1 h2
    rw [h3] at hDk; unfold cross at hDk; simp only [Complex.zero_re, Complex.zero_im] at hDk
    linarith [show (v k).re * (v k).im - (v k).im * (v k).re = 0 by ring]
  have hd0' : d' ≠ 0 := by
    intro h2
    have h3 : v k = v m := sub_eq_zero.1 h2
    rw [h3] at hDm; unfold cross at hDm; simp only [Complex.zero_re, Complex.zero_im] at hDm
    linarith [show (v m).re * (v m).im - (v m).im * (v m).re = 0 by ring]
  have hdn := norm_pos_iff.2 hd0
  have hN := Complex.normSq_pos.2 hd0
  -- the angle to the centre
  set A := -v k / d with hA
  have hAim : 0 < A.im := by
    have : 0 < cross 0 d (-v k) := by
      have e : cross 0 d (-v k) = cross 0 (v k) (v (k + 1)) := by
        rw [hd]; unfold cross dirOut; simp only [Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]; ring
      rw [e]; exact hDk
    exact div_im_pos this
  have hA0 : A ≠ 0 := by intro h2; rw [h2] at hAim; simp at hAim
  have hAn := norm_pos_iff.2 hA0
  obtain ⟨a0, a1⟩ := arg_mem_of_im_pos hAim
  set a := A.arg with ha
  have hAp : A = ‖A‖ * Complex.exp (a * Complex.I) := (Complex.norm_mul_exp_arg_mul_I A).symm
  have hvk : v k = -(d * (‖A‖ * Complex.exp (a * Complex.I))) := by rw [← hAp, hA]; field_simp
  -- the turn
  set W := d / d' with hW
  have hW0 : W ≠ 0 := div_ne_zero hd0 hd0'
  have hWn := norm_pos_iff.2 hW0
  set τ := W.arg with hτ
  have hWp : W = ‖W‖ * Complex.exp (τ * Complex.I) := (Complex.norm_mul_exp_arg_mul_I W).symm
  have hd'p : d' = d * (((‖W‖⁻¹ : ℝ) : ℂ) * Complex.exp ((-τ : ℝ) * Complex.I)) := by
    have e1 : ((‖W‖⁻¹ : ℝ) : ℂ) * Complex.exp ((-τ : ℝ) * Complex.I) = W⁻¹ := by
      conv_rhs => rw [hWp]
      rw [mul_inv, ← Complex.exp_neg]; push_cast; ring_nf
    rw [e1, hW]; field_simp
  have hturn : turnAt n v k = τ := rfl
  -- the three cross products at `v k + d u`
  have c1 : ∀ (r φ : ℝ), cross 0 (v k) (v k + d * (r * Complex.exp (φ * Complex.I))) = -(Complex.normSq d * ‖A‖ * r * Real.sin (φ - a)) := by
    intro r φ
    rw [← cross_polar]
    conv_lhs => rw [hvk]
    unfold cross; simp only [Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]; ring
  have c2 : ∀ (r φ : ℝ), cross (v k) (v (k + 1)) (v k + d * (r * Complex.exp (φ * Complex.I))) = Complex.normSq d * r * Real.sin φ := by
    intro r φ
    have e1 := cross_polar d 1 r 0 φ
    rw [sub_zero, mul_one] at e1
    rw [← e1]
    have e2 : v (k + 1) = v k + d := by rw [hd]; unfold dirOut; ring
    rw [e2]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    unfold cross; simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im]; ring
  have c3 : ∀ (r φ : ℝ), cross (v m) (v k) (v k + d * (r * Complex.exp (φ * Complex.I))) = Complex.normSq d * ‖W‖⁻¹ * r * Real.sin (φ + τ) := by
    intro r φ
    have e1 := cross_polar d ‖W‖⁻¹ r (-τ) φ
    rw [sub_neg_eq_add] at e1
    rw [← e1, ← hd'p, hd']
    unfold cross; simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  -- `0 < a + τ < π`
  obtain ⟨b0, b1⟩ : 0 < a + τ ∧ a + τ < Real.pi := by
    have e1 : v k + d * (‖A‖ * Complex.exp (a * Complex.I)) = 0 := by rw [hvk]; ring
    have e2 := c3 ‖A‖ a
    rw [e1] at e2
    have e3 : cross (v m) (v k) 0 = cross 0 (v m) (v k) := by unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring
    rw [e3] at e2
    rw [e2] at hDm
    have e4 : 0 < Real.sin (a + τ) := pos_of_mul_pos_right hDm (by positivity)
    have t1 : -Real.pi < τ := Complex.neg_pi_lt_arg W
    have t2 : τ ≤ Real.pi := Complex.arg_le_pi W
    constructor
    · by_contra hcon
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(a + τ)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    · by_contra hcon
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a + τ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
  -- the exponent
  set e := expAt n v k with he
  have hee : Real.pi * e = Real.pi - τ := by rw [he]; unfold expAt; rw [hturn]; field_simp
  have he0 : 0 < e := by
    have : 0 < Real.pi * e := by rw [hee]; linarith
    exact pos_of_mul_pos_right this hpi.le
  have he2 : e < 2 := by
    have : Real.pi * e < Real.pi * 2 := by rw [hee]; linarith
    exact lt_of_mul_lt_mul_left this hpi.le
  -- near `v k` there are only the two cones
  have hopen := isOpen_cone (v (k + 1)) (v m)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (v k) ⟨hDk, hDm⟩
  have hrd : 0 < r / ‖d‖ := div_pos hr hdn
  set ρ := (r / ‖d‖) ^ e⁻¹ with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hrd _
  have hρe : ρ ^ e = r / ‖d‖ := by rw [hρ, ← Real.rpow_mul hrd.le, inv_mul_cancel₀ he0.ne', Real.rpow_one]
  refine ⟨ρ, hd0, he0, he2, hρ0, ?_⟩
  rw [hρe, mul_div_cancel₀ _ hdn.ne']
  -- membership in polar form
  have key : ∀ {q : ℂ}, q ∈ ball (v k) r → ∀ {φ : ℝ}, 0 ≤ φ → φ < 2 * Real.pi → ∀ {s : ℝ}, 0 < s →
      q = v k + d * (s * Complex.exp (φ * Complex.I)) → (q ∈ region n v ↔ 0 < φ ∧ φ < Real.pi - τ) := by
    intro q hq φ h0 h1 s hs hqe
    have g := hball hq
    rw [← sector_logic a0 a1 b0 b1 h0 h1]
    have x1 := c1 s φ
    have x2 := c2 s φ
    have x3 := c3 s φ
    rw [← hqe] at x1 x2 x3
    have p1 : 0 < Complex.normSq d * ‖A‖ * s := by positivity
    have p2 : 0 < Complex.normSq d * s := by positivity
    have p3 : 0 < Complex.normSq d * ‖W‖⁻¹ * s := by positivity
    have i1 : 0 ≤ cross 0 (v k) q → (q ∈ region n v ↔ 0 < Real.sin φ) := fun hc => by
      rw [h.mem_region_iff g.1.le hc, x2, mul_pos_iff_of_pos_left p2]
    have i2 : cross 0 (v k) q ≤ 0 → (q ∈ region n v ↔ 0 < Real.sin (φ + τ)) := fun hc => by
      have hc' : 0 ≤ cross 0 q (v (m + 1)) := by
        rw [hm1]
        have : cross 0 q (v k) = -cross 0 (v k) q := by unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring
        rw [this]; linarith
      have := h.mem_region_iff (k := m) hc' g.2.le
      rw [hm1] at this
      rw [this, x3, mul_pos_iff_of_pos_left p3]
    rcases le_total 0 (Real.sin (φ - a)) with s1 | s1
    · have hc : cross 0 (v k) q ≤ 0 := by rw [x1]; have := mul_nonneg p1.le s1; linarith
      rw [i2 hc]
      constructor
      · intro s2; exact Or.inr ⟨s1, s2⟩
      · rintro (⟨s2, s3⟩ | ⟨_, s3⟩)
        · have hs0 : Real.sin (φ - a) = 0 := le_antisymm s2 s1
          have hc2 : 0 ≤ cross 0 (v k) q := by rw [x1, hs0]; simp
          exact (i2 hc).1 ((i1 hc2).2 s3)
        · exact s3
    · have hc : 0 ≤ cross 0 (v k) q := by rw [x1]; have := mul_nonpos_of_nonneg_of_nonpos p1.le s1; linarith
      rw [i1 hc]
      constructor
      · intro s2; exact Or.inl ⟨s1, s2⟩
      · rintro (⟨_, s3⟩ | ⟨s2, s3⟩)
        · exact s3
        · have hs0 : Real.sin (φ - a) = 0 := le_antisymm s1 s2
          have hc2 : cross 0 (v k) q ≤ 0 := by rw [x1, hs0]; simp
          exact (i1 hc).1 ((i2 hc2).2 s3)
  have hvn : v k ∉ region n v := by
    have hself : cross 0 (v k) (v k) = 0 := by unfold cross; simp only [Complex.zero_re, Complex.zero_im]; ring
    have h2 := h.mem_region_iff (k := k) hDk.le hself.ge
    have h3 : cross (v k) (v (k + 1)) (v k) = 0 := by unfold cross; ring
    rw [h2, h3]; exact lt_irrefl _
  ext q
  -- `u = (q - v k)/d`
  set u := (q - v k) / d with hu
  have hq : q = v k + d * u := by rw [hu]; field_simp; ring
  have hsec : ∀ ζ : ℂ, sec (v k) d e ζ = q ↔ ζ ^ (e : ℂ) = u := by
    intro ζ
    unfold sec
    rw [hq]
    constructor
    · intro h2; exact mul_left_cancel₀ hd0 (add_left_cancel h2)
    · intro h2; rw [h2]
  have hbq : q ∈ ball (v k) r ↔ ‖u‖ < r / ‖d‖ := by
    rw [mem_ball, dist_eq_norm, hq, add_sub_cancel_left, norm_mul, lt_div_iff₀ hdn, mul_comm]
  by_cases hu0 : u = 0
  · have hqv : q = v k := by rw [hq, hu0]; ring
    constructor
    · rintro ⟨ζ, hζ, h2⟩
      exfalso
      have h3 := (hsec ζ).1 h2
      have hζ0 : ζ ≠ 0 := by rintro rfl; exact absurd hζ.2 (by simp)
      rw [hu0, Complex.cpow_def_of_ne_zero hζ0] at h3
      exact Complex.exp_ne_zero _ h3
    · rintro ⟨h2, -⟩; rw [hqv] at h2; exact absurd h2 hvn
  obtain ⟨φ, f0, f1, f2⟩ := exists_polar u
  have hpow := power_image he0 he2 hρ0 hu0 f0 f1 f2
  rw [hρe, hee] at hpow
  have hiff : q ∈ sec (v k) d e '' halfDisk ρ ↔ ∃ ζ ∈ halfDisk ρ, ζ ^ (e : ℂ) = u :=
    ⟨fun ⟨ζ, h2, h3⟩ => ⟨ζ, h2, (hsec ζ).1 h3⟩, fun ⟨ζ, h2, h3⟩ => ⟨ζ, h2, (hsec ζ).2 h3⟩⟩
  rw [hiff, hpow, mem_inter_iff, hbq]
  refine and_congr_left fun h2 => ?_
  exact (key (hbq.2 h2) f0 f1 (norm_pos_iff.2 hu0) (by rw [← f2]; exact hq)).symm

/-! ### the boundary -/

theorem frontier_region (h : StarPoly n v) : frontier (region n v) = pl v '' Ico (0 : ℝ) n := by
  have hn := h.pos
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  apply Subset.antisymm
  · -- a point of the closure is on the left of the edge of its cone, or on it
    intro z hz
    have hcl : closure (region n v) ⊆ ⋃ k ∈ Finset.range n,
        {z | 0 ≤ cross 0 z (v (k + 1))} ∩ ({z | 0 ≤ cross 0 (v k) z} ∩ {z | 0 ≤ cross (v k) (v (k + 1)) z}) := by
      refine closure_minimal (fun w hw => ?_) (isClosed_biUnion_finset fun k _ => ?_)
      · obtain ⟨k, hk, h1, h2⟩ := h.exists_closed_cone w
        simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop]
        exact ⟨k, hk, h1, h2, ((h.mem_region_iff h1 h2).1 hw).le⟩
      · exact (isClosed_le continuous_const (cont_cross_left _)).inter
          ((isClosed_le continuous_const (continuous_cross _ _)).inter (isClosed_le continuous_const (continuous_cross _ _)))
    have h1 := hcl hz.1
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop] at h1
    obtain ⟨k, hk, h2, h3, h4⟩ := h1
    have h2 : 0 ≤ cross 0 z (v (k + 1)) := h2
    have h3 : 0 ≤ cross 0 (v k) z := h3
    have h4 : 0 ≤ cross (v k) (v (k + 1)) z := h4
    have hzn : z ∉ region n v := by
      have := hz.2; rwa [h.isOpen_region.interior_eq] at this
    have h5 : cross (v k) (v (k + 1)) z = 0 := le_antisymm (not_lt.1 fun h6 => hzn ((h.mem_region_iff h2 h3).2 h6)) h4
    have hD := h.left k
    set s := cross 0 z (v (k + 1)) / cross 0 (v k) (v (k + 1)) with hs
    set t := cross 0 (v k) z / cross 0 (v k) (v (k + 1)) with ht
    have hb : z = (s : ℂ) * v k + (t : ℂ) * v (k + 1) := basis_eq hD.ne' z
    have h6 := cross_sum (v k) (v (k + 1)) s t
    rw [← hb, h5] at h6
    have h7 : 1 - s - t = 0 := (mul_eq_zero.1 h6.symm).resolve_right hD.ne'
    have s0 : 0 ≤ s := div_nonneg h2 hD.le
    have t0 : 0 ≤ t := div_nonneg h3 hD.le
    have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rcases (show t ≤ 1 by linarith).lt_or_eq with h8 | h8
    · refine ⟨k + t, ⟨by linarith, by linarith⟩, ?_⟩
      rw [pl_eq v k t0 h8, hb, show s = 1 - t by linarith]
    · have hz1 : z = v (k + 1) := by rw [hb, h8, show s = 0 by linarith]; simp
      rcases (show k + 1 ≤ n from hk).lt_or_eq with h9 | h9
      · refine ⟨((k + 1 : ℕ) : ℝ), ⟨by positivity, by exact_mod_cast h9⟩, by rw [pl_nat, hz1]⟩
      · refine ⟨((0 : ℕ) : ℝ), ⟨by simp, by simpa using hnR⟩, ?_⟩
        rw [pl_nat, hz1, h9]
        have := h.per 0; rwa [zero_add, eq_comm] at this
  · -- a point with a sector is a boundary point
    have key : ∀ {w l : ℂ} {e ρ : ℝ}, SectorAt (region n v) w l e ρ → w ∈ frontier (region n v) := by
      intro w l e ρ hs
      refine ⟨?_, by rw [h.isOpen_region.interior_eq]; exact hs.notMem⟩
      have h1 : ContinuousWithinAt (sec w l e) (halfDisk ρ) 0 :=
        (continuousOn_sec w l hs.e_pos 0 (by simp)).mono fun ζ hζ => hζ.2.le
      have h2 : (0:ℂ) ∈ closure (halfDisk ρ) := by
        have h3 := mem_closure_upBox (a := ρ / 4) (by have := hs.rho_pos; positivity) (x := 0) (by have := hs.rho_pos; simp; positivity)
        rw [Complex.ofReal_zero] at h3
        have h4 := upBox_subset (ρ / 4)
        rw [mul_div_cancel₀ ρ (by norm_num : (4:ℝ) ≠ 0)] at h4
        exact closure_mono h4 h3
      have h3 := h1.mem_closure h2 fun ζ hζ => hs.mem hζ
      rwa [sec_zero w l hs.e_pos] at h3
    rintro _ ⟨t, ht, rfl⟩
    have h1 := Nat.floor_le ht.1
    have h2 := Nat.lt_floor_add_one t
    have e : t = ⌊t⌋₊ + (t - ⌊t⌋₊) := by ring
    rcases (sub_nonneg.2 h1).lt_or_eq with h3 | h3
    · rw [e]
      obtain ⟨ρ, hs⟩ := h.sector_edge ⌊t⌋₊ h3 (by linarith)
      exact key hs
    · have e' : t = ⌊t⌋₊ := by linarith
      rw [e', pl_nat]
      obtain ⟨ρ, hs⟩ := h.sector_vertex ⌊t⌋₊
      exact key hs

theorem sectorDomain_region (h : StarPoly n v) : SectorDomain (region n v) := by
  refine ⟨h.isOpen_region, isBounded_region n v, fun w hw => ?_⟩
  rw [h.frontier_region] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have h1 := Nat.floor_le ht.1
  have h2 := Nat.lt_floor_add_one t
  have e : t = ⌊t⌋₊ + (t - ⌊t⌋₊) := by ring
  rcases (sub_nonneg.2 h1).lt_or_eq with h3 | h3
  · rw [e]
    obtain ⟨ρ, hs⟩ := h.sector_edge ⌊t⌋₊ h3 (by linarith)
    exact ⟨_, _, _, hs⟩
  · have e' : t = ⌊t⌋₊ := by linarith
    rw [e', pl_nat]
    obtain ⟨ρ, hs⟩ := h.sector_vertex ⌊t⌋₊
    exact ⟨_, _, _, hs⟩

end StarPoly

/-- **the region inside a star-shaped polygon** (`RegionStmt`) -/
theorem regionStmt : RegionStmt := fun _ v h =>
  ⟨h.isOpen_region, StarPoly.isBounded_region _ v, StarPoly.starConvex_region _ v, h.zero_mem, h.sectorDomain_region, h.frontier_region,
    h.pl_injOn, fun k _ => h.sector_vertex k, fun k _ _ h0 h1 => h.sector_edge k h0 h1⟩

/-- **the map of the disk exists** (`BdryMapStmt`) -/
theorem bdryMapStmt : BdryMapStmt := bdryMap_of_region regionStmt

end RoundLean.Assembly
