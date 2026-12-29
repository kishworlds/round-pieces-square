/-
The geometry of one new boundary piece.  If the head of a piece of the ring is replaced by points `W 1, …, W N` that lie in this
order, close to each other, on the old head, and by two points `W 0`, `W (N+1)` near the valleys, the new polygon is weakly convex and its
ratio is less than `γ* + ε` (Section 8 of the paper, "The new heads").
-/
import RoundLean.Polygon.StarShaped

open Metric Set Filter Topology

namespace RoundLean.Assembly.Heads

/-! ### directions -/

/-- the sum of two vectors has a direction between theirs -/
theorem two_dir {l₁ l₂ α β : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hβ : β ≤ α) (hπ : α - β < Real.pi) :
    ∃ ℓ χ : ℝ, 0 ≤ ℓ ∧ β ≤ χ ∧ χ ≤ α ∧
      (l₁ : ℂ) * Complex.exp (α * Complex.I) + l₂ * Complex.exp (β * Complex.I) = ℓ * Complex.exp (χ * Complex.I) := by
  rcases h₁.eq_or_lt with h | h
  · exact ⟨l₂, β, h₂, le_rfl, hβ, by rw [← h]; simp⟩
  rcases hβ.eq_or_lt with h0 | h0
  · exact ⟨l₁ + l₂, α, by positivity, hβ, le_rfl, by rw [h0]; push_cast; ring⟩
  set δ := α - β with hδ
  have d0 : 0 < δ := by linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi d0 hπ
  set w : ℂ := l₂ + l₁ * Complex.exp (δ * Complex.I) with hw
  have wre : w.re = l₂ + l₁ * Real.cos δ := by
    rw [hw]; simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have wim : w.im = l₁ * Real.sin δ := by
    rw [hw]; simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_add]
  have him : 0 < w.im := by rw [wim]; positivity
  obtain ⟨g0, g1⟩ := arg_mem_of_im_pos him
  refine ⟨‖w‖, β + w.arg, norm_nonneg _, by linarith, ?_, ?_⟩
  · by_contra hcon
    have c1 := Complex.norm_mul_cos_arg w
    have c2 := Complex.norm_mul_sin_arg w
    have c3 := Real.sin_pos_of_pos_of_lt_pi (x := w.arg - δ) (by linarith) (by linarith)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun h2 => by rw [h2] at him; simp at him
    have c4 : ‖w‖ * Real.sin (w.arg - δ) = -(l₂ * Real.sin δ) := by
      rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, c1, c2, wre, wim]; ring
    have := mul_pos hwn c3
    rw [c4] at this
    have := mul_nonneg h₂ hs.le
    linarith
  · have e1 := Complex.norm_mul_exp_arg_mul_I w
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, e1, hw]
    have e2 : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) * Complex.exp (δ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [hδ]; push_cast; ring
    rw [e2]; ring

/-- a small change of a vector changes its direction by a small angle -/
theorem nudge {z : ℂ} {U : ℝ} (hz : z ≠ 0) (hU : z = ‖z‖ * Complex.exp (U * Complex.I)) {e₀ : ℝ} (he : 0 < e₀) :
    ∃ ν > 0, ∀ z' : ℂ, ‖z' - z‖ < ν → z' ≠ 0 ∧ ∃ U' : ℝ, |U' - U| < e₀ ∧ z' = ‖z'‖ * Complex.exp (U' * Complex.I) := by
  have hc : ContinuousAt (fun z' : ℂ => (z' / z).arg) z := by
    have h1 : ContinuousAt Complex.arg (z / z) := by rw [div_self hz]; exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    exact ContinuousAt.comp (f := fun z' : ℂ => z' / z) h1 (continuousAt_id.div_const z)
  have h0 : (fun z' : ℂ => (z' / z).arg) z = 0 := by simp [div_self hz]
  have ev := hc.eventually (ball_mem_nhds _ he)
  rw [h0] at ev
  obtain ⟨ν, hν, hall⟩ := Metric.eventually_nhds_iff_ball.1 (ev.and (isOpen_ne.mem_nhds hz))
  refine ⟨ν, hν, fun z' hz' => ?_⟩
  obtain ⟨a1, a2⟩ := hall z' (by rwa [mem_ball, dist_eq_norm])
  refine ⟨a2, U + (z' / z).arg, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    simpa [Real.dist_eq] using a1
  · have e1 := Complex.norm_mul_exp_arg_mul_I (z' / z)
    have e3 : z' = ‖z‖ * Complex.exp (U * Complex.I) * (‖z' / z‖ * Complex.exp ((z' / z).arg * Complex.I)) := by
      rw [e1, ← hU]; field_simp
    refine e3.trans ?_
    have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz).ne'
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, norm_div, Complex.ofReal_div]
    generalize (z' / z).arg = α
    field_simp

theorem norm_of_polar {z : ℂ} {ℓ χ : ℝ} (h0 : 0 ≤ ℓ) (h : z = ℓ * Complex.exp (χ * Complex.I)) :
    z = ‖z‖ * Complex.exp (χ * Complex.I) := by
  have : ‖z‖ = ℓ := by rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [this]; exact h

/-- a disk in the convex hull of `A` stays, a little smaller, in a closed hull that comes near to all points of `A` -/
theorem ball_subset_of_near {A : Set ℂ} {w : ℕ → ℂ} (hw : IsClosed (hull w)) {c : ℂ} {r ν : ℝ} (hν : 0 ≤ ν)
    (hA : ∀ a ∈ A, ∃ b ∈ hull w, ‖b - a‖ ≤ ν) (hr : closedBall c r ⊆ convexHull ℝ A) : closedBall c (r - ν) ⊆ hull w := by
  intro x hx
  by_contra hxK
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_hull w) hw hxK
  rw [mem_closedBall, dist_eq_norm] at hx
  have hrη : 0 ≤ r - ν := (norm_nonneg _).trans hx
  set g : ℂ := ⟨f 1, f Complex.I⟩ with hg
  have hfg : ∀ z : ℂ, f z = z.re * g.re + z.im * g.im := by
    intro z
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfb : ∀ z, f z ≤ ‖g‖ * ‖z‖ := by
    intro z
    refine (le_abs_self _).trans ?_
    rw [hfg]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * g.im - z.im * g.re)]
  have h1 : ∀ z ∈ convexHull ℝ A, f z ≤ u + ‖g‖ * ν := by
    have : convexHull ℝ A ⊆ {z | f z ≤ u + ‖g‖ * ν} := by
      apply convexHull_min
      · intro a ha
        obtain ⟨b, hb, hab⟩ := hA a ha
        have h2 := hf1 _ hb
        have h3 := hfb (a - b)
        rw [map_sub, norm_sub_rev] at h3
        have h4 := mul_le_mul_of_nonneg_left hab (norm_nonneg g)
        show f a ≤ u + ‖g‖ * ν
        linarith
      · exact convex_halfSpace_le f.toLinearMap.isLinear _
    exact fun z hz => this hz
  have h2 : f c + ‖g‖ * r ≤ u + ‖g‖ * ν := by
    have hr0 : 0 ≤ r := by linarith
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · have := h1 c (hr (mem_closedBall_self hr0))
      rw [← h0] at this ⊢
      linarith
    · have hm : c + ((r / ‖g‖ : ℝ) : ℂ) * g ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
      have h5 := h1 _ (hr hm)
      rw [map_add] at h5
      have h6 : f (((r / ‖g‖ : ℝ) : ℂ) * g) = r * ‖g‖ := by
        rw [hfg]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have h7 : g.re * g.re + g.im * g.im = ‖g‖ * ‖g‖ := by
          have h8 := Complex.sq_norm g
          rw [Complex.normSq_apply] at h8
          rw [← h8, pow_two]
        have h9 : r / ‖g‖ * ‖g‖ = r := div_mul_cancel₀ _ h0.ne'
        linear_combination (r / ‖g‖) * h7 + ‖g‖ * h9
      rw [h6] at h5
      linarith
  have h3 := hfb (x - c)
  rw [map_sub] at h3
  have h4 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
  nlinarith

/-! ### the old head -/

variable {K : ℕ} {ε τ : ℝ}

theorem s_succ (H : HeadRing ε τ K) (j : ℕ) : H.s j < H.s (j + 1) := H.s_mono (Nat.lt_succ_self j)

theorem edge_ne {n : ℕ} {v : ℕ → ℂ} (h : StarPoly n v) (k : ℕ) : dirOut v k ≠ 0 := by
  intro h2
  have hD := h.left k
  have h3 : v (k + 1) = v k := sub_eq_zero.1 h2
  rw [h3] at hD; unfold cross at hD; simp only [Complex.zero_re, Complex.zero_im] at hD
  linarith [show (v k).re * (v k).im - (v k).im * (v k).re = 0 by ring]

theorem ψ_antitone (H : HeadRing ε τ K) (j : ℕ) {a b : ℕ} (ha : H.s j ≤ a) (hab : a ≤ b) (hb : b < H.s (j + 1)) : H.ψ b ≤ H.ψ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (H.ψ_anti j b (ha.trans hab) hb).trans (ih (by omega))

/-- the directions of the head are at least 28° away from those of the two sides -/
theorem ψ_range (H : HeadRing ε τ K) (j : ℕ) {k : ℕ} (h1 : H.s j ≤ k) (h2 : k < H.s (j + 1)) :
    H.U j + 7 * Real.pi / 45 ≤ H.ψ k ∧ H.ψ k ≤ H.D j - 7 * Real.pi / 45 := by
  have a := H.right28 j
  have b := H.left28 j
  have c := ψ_antitone H j h1 (show k ≤ H.s (j + 1) - 1 by omega) (by omega)
  have d := ψ_antitone H j le_rfl h1 h2
  constructor <;> linarith

theorem dirOut_ψ (H : HeadRing ε τ K) (k : ℕ) : -dirOut H.v k = ‖dirOut H.v k‖ * Complex.exp (H.ψ k * Complex.I) := by
  have := H.dir_ψ k
  have e : -dirOut H.v k = H.v k - H.v (k + 1) := by unfold dirOut; ring
  rw [← norm_neg (dirOut H.v k), e]; exact this

/-- at a bend the direction changes by at most `τ` -/
theorem ψ_step (H : HeadRing ε τ K) (hτ : τ ≤ 1 / 2000) (j : ℕ) {k : ℕ} (h1 : H.s j ≤ k) (h2 : k + 1 < H.s (j + 1)) :
    0 ≤ H.ψ k - H.ψ (k + 1) ∧ H.ψ k - H.ψ (k + 1) ≤ 1 / 2000 := by
  have hpi := Real.pi_gt_three
  have hn := H.star.pos
  have hb := H.bend (k + 1) fun j' hj' => by
    rcases Nat.lt_or_ge j j' with h3 | h3
    · have := H.s_mono.monotone (show j + 1 ≤ j' from h3); omega
    · have := H.s_mono.monotone h3; omega
  have hper : H.v (k + 1 + H.n - 1) = H.v k := by rw [show k + 1 + H.n - 1 = k + H.n by omega]; exact H.star.per k
  unfold turnAt at hb
  rw [hper] at hb
  set t := ((H.v (k + 1 + 1) - H.v (k + 1)) / (H.v (k + 1) - H.v k)).arg with ht
  have n0 := edge_ne H.star k
  have n1 := edge_ne H.star (k + 1)
  have p0 := dirOut_ψ H k
  have p1 := dirOut_ψ H (k + 1)
  have q0 := norm_pos_iff.2 n0
  have q1 := norm_pos_iff.2 n1
  have e1 : (‖dirOut H.v (k + 1)‖ : ℂ) * Complex.exp (H.ψ (k + 1) * Complex.I)
      = (‖dirOut H.v (k + 1)‖ : ℂ) * Complex.exp ((H.ψ k + t : ℝ) * Complex.I) := by
    have e2 := Complex.norm_mul_exp_arg_mul_I ((H.v (k + 1 + 1) - H.v (k + 1)) / (H.v (k + 1) - H.v k))
    rw [← ht] at e2
    have e3 : (H.v (k + 1 + 1) - H.v (k + 1)) / (H.v (k + 1) - H.v k) = dirOut H.v (k + 1) / dirOut H.v k := rfl
    rw [e3, norm_div] at e2
    have e4 : -dirOut H.v (k + 1) = -dirOut H.v k * (dirOut H.v (k + 1) / dirOut H.v k) := by field_simp
    rw [← p1, e4, ← e2, p0, Complex.ofReal_add, add_mul, Complex.exp_add]
    have : (‖dirOut H.v k‖ : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
    push_cast
    field_simp
  obtain ⟨m, hm⟩ := exp_mul_I_eq (mul_left_cancel₀ (by exact_mod_cast q1.ne') e1)
  have r0 := ψ_range H j h1 (by omega)
  have r1 := ψ_range H j (show H.s j ≤ k + 1 by omega) h2
  have r2 := H.ψ_anti j k h1 h2
  have r3 := H.D_lt j
  have r4 := H.A_le j
  have r5 := H.A'_lt j
  have b1 : -τ ≤ t := hb.1
  have b2 : t < 0 := hb.2
  have hm0 : m = 0 := by
    have c1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
    have c2 : (-1 : ℝ) * (2 * Real.pi) < m * (2 * Real.pi) := by linarith
    have c3 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right c1 (by positivity)
    have c4 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right c2 (by positivity)
    have c5 : m < 1 := by exact_mod_cast c3
    have c6 : -1 < m := by exact_mod_cast c4
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  constructor <;> linarith

/-- the curve `pl v` on a closed edge -/
theorem pl_lin (v : ℕ → ℂ) (i : ℕ) {x : ℝ} (h0 : (i : ℝ) ≤ x) (h1 : x ≤ i + 1) : pl v x = v i + ((x - i : ℝ) : ℂ) * dirOut v i := by
  rcases h1.lt_or_eq with h | h
  · have := pl_add v i (s := x - i) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  · have e := pl_nat v (i + 1)
    have : x = ((i + 1 : ℕ) : ℝ) := by rw [h]; push_cast; ring
    rw [this, e]; unfold dirOut; push_cast; ring

/-- **a short chord of the head**: its direction is between those of the edges at its ends -/
theorem chord (H : HeadRing ε τ K) (hτ : τ ≤ 1 / 2000) (j : ℕ) {t t' : ℝ} (h1 : (H.s j : ℝ) ≤ t) (h2 : t < t') (h3 : t' ≤ H.s (j + 1))
    (h4 : t' - t ≤ 1) : ∃ χ, H.ψ (⌈t'⌉₊ - 1) ≤ χ ∧ χ ≤ H.ψ ⌊t⌋₊ ∧
      pl H.v t - pl H.v t' = ‖pl H.v t - pl H.v t'‖ * Complex.exp (χ * Complex.I) := by
  have hpi := Real.pi_gt_three
  have t0 : 0 ≤ t := (Nat.cast_nonneg _).trans h1
  set i := ⌊t⌋₊ with hi
  have i1 : (i : ℝ) ≤ t := Nat.floor_le t0
  have i2 : t < i + 1 := Nat.lt_floor_add_one t
  have hsi : H.s j ≤ i := Nat.le_floor h1
  have p := dirOut_ψ H i
  rcases le_or_gt t' (i + 1) with h5 | h5
  · have hc : ⌈t'⌉₊ = i + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast
      constructor
      · simpa using i1.trans_lt h2
      · exact h5
    refine ⟨H.ψ i, by rw [hc]; simp, le_rfl, norm_of_polar (ℓ := (t' - t) * ‖dirOut H.v i‖) (mul_nonneg (by linarith) (norm_nonneg _)) ?_⟩
    rw [pl_lin _ i i1 i2.le, pl_lin _ i (i1.trans h2.le) h5]
    push_cast
    rw [mul_assoc, ← p]; ring
  · have hc : ⌈t'⌉₊ = i + 2 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast
      constructor
      · have : ((i + 2 - 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
        linarith
      · linarith
    have his : i + 1 < H.s (j + 1) := by
      have : ((i + 1 : ℕ) : ℝ) < H.s (j + 1) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨a1, a2⟩ := ψ_step H hτ j hsi his
    have p' := dirOut_ψ H (i + 1)
    obtain ⟨ℓ, χ, l0, x1, x2, e⟩ := two_dir (l₁ := (i + 1 - t) * ‖dirOut H.v i‖) (l₂ := (t' - (i + 1)) * ‖dirOut H.v (i + 1)‖)
      (α := H.ψ i) (β := H.ψ (i + 1)) (mul_nonneg (by linarith) (norm_nonneg _)) (mul_nonneg (by linarith) (norm_nonneg _))
      (by linarith) (by linarith)
    refine ⟨χ, by rw [hc]; exact x1, x2, norm_of_polar l0 ?_⟩
    rw [← e, pl_lin _ i i1 i2.le, pl_lin _ (i + 1) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    rw [mul_assoc, ← p, mul_assoc, ← p']
    unfold dirOut; ring

/-- at a point of the head the direction before it is at least the direction after it -/
theorem ψ_floor_ceil (H : HeadRing ε τ K) (j : ℕ) {t : ℝ} (h1 : (H.s j : ℝ) < t) (h2 : t < H.s (j + 1)) :
    H.ψ ⌊t⌋₊ ≤ H.ψ (⌈t⌉₊ - 1) ∧ H.s j ≤ ⌈t⌉₊ - 1 ∧ ⌈t⌉₊ - 1 ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < H.s (j + 1) := by
  have t0 : 0 ≤ t := (Nat.cast_nonneg _).trans h1.le
  have a1 : H.s j < ⌈t⌉₊ := Nat.lt_ceil.2 h1
  have a2 : ⌊t⌋₊ < H.s (j + 1) := (Nat.floor_lt t0).2 h2
  have a3 : ⌈t⌉₊ ≤ ⌊t⌋₊ + 1 := Nat.ceil_le_floor_add_one t
  exact ⟨ψ_antitone H j (by omega) (by omega) a2, by omega, by omega, a2⟩

end RoundLean.Assembly.Heads
