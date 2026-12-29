/-
One convex polygon.  `cnt` is the signed number of crossings of its boundary with the horizontal ray to the right of a point.
Three properties are proved: `cnt` is never negative, it is at least 1 at interior points, and a point where it is at least 1 lies in
the polygon.  And: the convex hull of the vertices is the intersection of the half planes of the edges.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Convex
import RoundLean.Polygon.Defs

open Metric Set

namespace RoundLean

/-! ### periodic sequences -/

theorem ConvPoly.map_mod {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (k : ℕ) : v (k % n) = v k :=
  Function.Periodic.map_mod_nat (f := v) h.per k

theorem ConvPoly.map_mod_succ {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (k : ℕ) :
    v (k % n + 1) = v (k + 1) := by
  rw [← h.map_mod (k % n + 1), Nat.mod_add_mod, h.map_mod]

theorem ConvPoly.per_mul {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (k m : ℕ) : v (k + m * n) = v k := by
  rw [← h.map_mod (k + m * n), Nat.add_mul_mod_self_right, h.map_mod]

/-- a property that fails somewhere and holds somewhere switches on at some step -/
theorem ConvPoly.exists_step {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (p : ℂ → Prop) {j m : ℕ}
    (hj : ¬ p (v j)) (hm : p (v m)) : ∃ k, ¬ p (v k) ∧ p (v (k + 1)) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ t, ¬ p (v (j + t)) := by
    intro t
    induction t with
    | zero => exact hj
    | succ t ih => exact hcon _ ih
  have hle : j ≤ m + j * n := by
    have := Nat.le_mul_of_pos_right j h.pos
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  apply hall t
  rw [← ht, h.per_mul]
  exact hm

theorem ConvPoly.range_eq {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) :
    range v = ((Finset.range n).image v : Finset ℂ) := by
  ext z
  simp only [mem_range, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % n, Nat.mod_lt _ h.pos, h.map_mod k⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

theorem mem_hull (v : ℕ → ℂ) (k : ℕ) : v k ∈ hull v := subset_convexHull ℝ _ (mem_range_self k)

theorem convex_hull (v : ℕ → ℂ) : Convex ℝ (hull v) := convex_convexHull ℝ _

theorem ConvPoly.isClosed {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) : IsClosed (hull v) := by
  unfold hull
  rw [h.range_eq]
  exact (Finset.finite_toSet _).isClosed_convexHull ℝ

/-! ### the cross product -/

theorem cross_swap (a b x : ℂ) : cross b a x = -cross a b x := by unfold cross; ring

theorem convex_cross_nonneg (a b : ℂ) : Convex ℝ {x | 0 ≤ cross a b x} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq, cross] at *
  have e : (b.re - a.re) * ((s • x + t • y).im - a.im) - (b.im - a.im) * ((s • x + t • y).re - a.re)
      = s * ((b.re - a.re) * (x.im - a.im) - (b.im - a.im) * (x.re - a.re))
        + t * ((b.re - a.re) * (y.im - a.im) - (b.im - a.im) * (y.re - a.re)) := by
    obtain rfl : t = 1 - s := by linarith
    simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e]
  positivity

theorem ConvPoly.cross_hull {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (k : ℕ) {x : ℂ} (hx : x ∈ hull v) :
    0 ≤ cross (v k) (v (k + 1)) x := by
  have : hull v ⊆ {x | 0 ≤ cross (v k) (v (k + 1)) x} := by
    apply convexHull_min _ (convex_cross_nonneg _ _)
    rintro _ ⟨j, rfl⟩
    exact h.nonneg k j
  exact this hx

/-! ### crossing numbers -/

open Classical in
/-- signed crossing of the edge `a → b` with the horizontal ray from `x` to the right -/
noncomputable def chi (a b x : ℂ) : ℤ :=
  if a.im ≤ x.im ∧ x.im < b.im ∧ 0 < cross a b x then 1
  else if b.im ≤ x.im ∧ x.im < a.im ∧ cross a b x < 0 then -1 else 0

/-- total signed crossing number of a closed polygon -/
noncomputable def cnt (n : ℕ) (v : ℕ → ℂ) (x : ℂ) : ℤ := ∑ k ∈ Finset.range n, chi (v k) (v (k + 1)) x

theorem chi_swap (a b x : ℂ) : chi b a x = -chi a b x := by
  unfold chi
  rw [cross_swap a b x]
  simp only [neg_pos, neg_neg_iff_pos]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; linarith [h1.1, h1.2.1, h2.1, h2.2.1])

/-- the point of the line `a b` at height `h` -/
noncomputable def cp (a b : ℂ) (h : ℝ) : ℂ :=
  ⟨a.re + (b.re - a.re) * (h - a.im) / (b.im - a.im), h⟩

theorem cross_eq_cp {a b : ℂ} (hab : b.im - a.im ≠ 0) (x : ℂ) :
    cross a b x = (b.im - a.im) * ((cp a b x.im).re - x.re) := by
  unfold cross cp
  field_simp
  ring

theorem cp_mem {K : Set ℂ} (hK : Convex ℝ K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) {h : ℝ}
    (hab : b.im - a.im ≠ 0) (h0 : 0 ≤ (h - a.im) / (b.im - a.im)) (h1 : (h - a.im) / (b.im - a.im) ≤ 1) :
    cp a b h ∈ K := by
  have := hK ha hb (a := 1 - (h - a.im) / (b.im - a.im)) (b := (h - a.im) / (b.im - a.im))
    (by linarith) h0 (by ring)
  convert this using 1
  apply Complex.ext
  · simp only [cp, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [cp, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring

/-- an upward edge at the height of `x` -/
def Up (a b x : ℂ) : Prop := a.im ≤ x.im ∧ x.im < b.im

theorem cp_mem_up {K : Set ℂ} (hK : Convex ℝ K) {a b x : ℂ} (ha : a ∈ K) (hb : b ∈ K) (h : Up a b x) :
    cp a b x.im ∈ K := by
  have h2 : 0 < b.im - a.im := by linarith [h.1, h.2]
  refine cp_mem hK ha hb h2.ne' (div_nonneg (by linarith [h.1]) h2.le) ?_
  rw [div_le_one h2]; linarith [h.2]

theorem cp_mem_down {K : Set ℂ} (hK : Convex ℝ K) {a b x : ℂ} (ha : a ∈ K) (hb : b ∈ K) (h : Up b a x) :
    cp a b x.im ∈ K := by
  have h2 : b.im - a.im < 0 := by linarith [h.1, h.2]
  refine cp_mem hK ha hb h2.ne (div_nonneg_of_nonpos (by linarith [h.2]) h2.le) ?_
  rw [div_le_one_of_neg h2]; linarith [h.1]

theorem cross_up {a b x : ℂ} (h : Up a b x) : 0 < cross a b x ↔ x.re < (cp a b x.im).re := by
  have h2 : 0 < b.im - a.im := by linarith [h.1, h.2]
  rw [cross_eq_cp h2.ne', mul_pos_iff_of_pos_left h2, sub_pos]

theorem cross_down {a b x : ℂ} (h : Up b a x) : cross a b x < 0 ↔ x.re < (cp a b x.im).re := by
  have h2 : b.im - a.im < 0 := by linarith [h.1, h.2]
  rw [cross_eq_cp h2.ne]
  constructor
  · intro h3; nlinarith
  · intro h3; nlinarith

open Classical in
/-- 1 if the vertex is above the height of `x` -/
noncomputable def ab (x a : ℂ) : ℤ := if x.im < a.im then 1 else 0

theorem sum_ab {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (x : ℂ) :
    ∑ k ∈ Finset.range n, (ab x (v (k + 1)) - ab x (v k)) = 0 := by
  rw [Finset.sum_range_sub (fun k => ab x (v k))]
  have := h.per 0
  rw [zero_add] at this
  rw [this, sub_self]

/-- the crossing point of every downward edge is weakly left of that of every upward edge -/
theorem ConvPoly.down_le_up {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) {x : ℂ} {k l : ℕ}
    (hk : Up (v k) (v (k + 1)) x) (hl : Up (v (l + 1)) (v l) x) :
    (cp (v l) (v (l + 1)) x.im).re ≤ (cp (v k) (v (k + 1)) x.im).re := by
  have hm := cp_mem_down (convex_hull v) (mem_hull v l) (mem_hull v (l + 1)) hl
  have h1 := h.cross_hull k hm
  have h2 : 0 < (v (k + 1)).im - (v k).im := by linarith [hk.1, hk.2]
  rw [cross_eq_cp h2.ne'] at h1
  have := nonneg_of_mul_nonneg_right h1 h2
  have e : (cp (v l) (v (l + 1)) x.im).im = x.im := rfl
  rw [e] at this
  linarith

/-- lower bound of `chi` when all upward edges are counted -/
theorem chi_ge {a b x : ℂ} (h : Up a b x → 0 < cross a b x) : ab x b - ab x a ≤ chi a b x := by
  unfold ab chi Up at *
  split_ifs <;> first | (norm_num; done) | (exfalso; grind)

/-- upper bound of `chi` when all downward edges are counted -/
theorem chi_le {a b x : ℂ} (h : Up b a x → cross a b x < 0) : chi a b x ≤ ab x b - ab x a := by
  have := chi_ge (a := b) (b := a) (x := x) (fun h1 => by rw [cross_swap]; linarith [h h1])
  rw [chi_swap] at this
  linarith

theorem chi_nonneg {a b x : ℂ} (h : ¬ (Up b a x ∧ cross a b x < 0)) : 0 ≤ chi a b x := by
  unfold chi Up at *
  split_ifs with h1 h2
  · norm_num
  · exact absurd ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩ h
  · exact le_rfl

/-- the crossing number is never negative -/
theorem ConvPoly.cnt_nonneg {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) (x : ℂ) : 0 ≤ cnt n v x := by
  by_cases hd : ∃ l, Up (v (l + 1)) (v l) x ∧ cross (v l) (v (l + 1)) x < 0
  · obtain ⟨l, hl, hl2⟩ := hd
    rw [← sum_ab h x]
    apply Finset.sum_le_sum
    intro k _
    apply chi_ge
    intro hk
    rw [cross_up hk]
    exact lt_of_lt_of_le ((cross_down hl).1 hl2) (h.down_le_up hk hl)
  · push Not at hd
    apply Finset.sum_nonneg
    intro k _
    apply chi_nonneg
    rintro ⟨h1, h2⟩
    exact absurd h2 (not_lt.2 (hd k h1))

/-- a point with crossing number at least 1 lies in the polygon -/
theorem ConvPoly.mem_of_cnt {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) {x : ℂ} (hx : 1 ≤ cnt n v x) :
    x ∈ hull v := by
  have h1 : ∃ k, Up (v k) (v (k + 1)) x ∧ 0 < cross (v k) (v (k + 1)) x := by
    by_contra hcon
    push Not at hcon
    have : cnt n v x ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      have := chi_nonneg (a := v (k + 1)) (b := v k) (x := x) (by
        rintro ⟨h1, h2⟩
        rw [cross_swap] at h2
        linarith [hcon k h1])
      rw [chi_swap] at this
      linarith
    omega
  have h2 : ∃ l, Up (v (l + 1)) (v l) x ∧ ¬ cross (v l) (v (l + 1)) x < 0 := by
    by_contra hcon
    push Not at hcon
    have : cnt n v x ≤ 0 := by
      rw [← sum_ab h x]
      apply Finset.sum_le_sum
      intro k _
      exact chi_le (hcon k)
    omega
  obtain ⟨k, hk, hk2⟩ := h1
  obtain ⟨l, hl, hl2⟩ := h2
  rw [cross_up hk] at hk2
  rw [cross_down hl, not_lt] at hl2
  have m1 := cp_mem_up (convex_hull v) (mem_hull v k) (mem_hull v (k + 1)) hk
  have m2 := cp_mem_down (convex_hull v) (mem_hull v l) (mem_hull v (l + 1)) hl
  set q := (cp (v l) (v (l + 1)) x.im).re with hq
  set p := (cp (v k) (v (k + 1)) x.im).re with hp
  have hpq : 0 < p - q := by linarith
  have := convex_hull v m2 m1 (a := (p - x.re) / (p - q)) (b := (x.re - q) / (p - q))
    (div_nonneg (by linarith) hpq.le) (div_nonneg (by linarith) hpq.le)
    (by rw [← add_div, div_eq_one_iff_eq hpq.ne']; ring)
  convert this using 1
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [← hp, ← hq]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have e1 : (cp (v l) (v (l + 1)) x.im).im = x.im := rfl
    have e2 : (cp (v k) (v (k + 1)) x.im).im = x.im := rfl
    rw [e1, e2]
    field_simp
    ring

/-- a small step to the right and a small step up from an interior point stay inside -/
theorem interior_step {K : Set ℂ} {x : ℂ} (hx : x ∈ interior K) :
    ∃ ε : ℝ, 0 < ε ∧ x + (ε : ℂ) ∈ K ∧ x + (ε : ℂ) * Complex.I ∈ K := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  refine ⟨δ / 2, by linarith, hs ?_, hs ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos] <;> linarith

/-- the crossing number is at least 1 at interior points -/
theorem ConvPoly.one_le_cnt {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) {x : ℂ} (hx : x ∈ interior (hull v)) :
    1 ≤ cnt n v x := by
  have hxK : x ∈ hull v := interior_subset hx
  obtain ⟨ε, hε, hr, hu⟩ := interior_step hx
  have hnn : ∀ k, 0 ≤ chi (v k) (v (k + 1)) x := by
    intro k
    apply chi_nonneg
    rintro ⟨_, h2⟩
    exact absurd h2 (not_lt.2 (h.cross_hull k hxK))
  have hpos : ∀ k, Up (v k) (v (k + 1)) x → chi (v k) (v (k + 1)) x = 1 := by
    intro k hk
    have h1 := h.cross_hull k hr
    have h2 : 0 < (v (k + 1)).im - (v k).im := by linarith [hk.1, hk.2]
    have h3 : 0 < cross (v k) (v (k + 1)) x := by
      unfold cross at h1 ⊢
      simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im] at h1
      nlinarith [mul_pos h2 hε]
    unfold chi
    rw [ite_eq_left ⟨hk.1, hk.2, h3⟩]
  have ha : ∃ j, ¬ x.im < (v j).im := by
    by_contra hcon
    push Not at hcon
    have : hull v ⊆ {z | x.im < z.im} := by
      apply convexHull_min
      · rintro _ ⟨j, rfl⟩; exact hcon j
      · exact convex_halfSpace_im_gt _
    have h9 := this hxK
    simp only [mem_ofPred_eq, lt_self_iff_false] at h9
  have hb : ∃ m, x.im < (v m).im := by
    by_contra hcon
    push Not at hcon
    have : hull v ⊆ {z | z.im ≤ x.im} := by
      apply convexHull_min
      · rintro _ ⟨j, rfl⟩; exact hcon j
      · exact convex_halfSpace_im_le _
    have := this hu
    simp only [mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re] at this
    linarith
  obtain ⟨j, hj⟩ := ha
  obtain ⟨m, hm⟩ := hb
  obtain ⟨k, hk1, hk2⟩ := h.exists_step (fun z => x.im < z.im) hj hm
  have e : chi (v (k % n)) (v (k % n + 1)) x = 1 := by
    rw [h.map_mod, h.map_mod_succ]
    exact hpos k ⟨not_lt.1 hk1, hk2⟩
  rw [← e]
  exact Finset.single_le_sum (f := fun k => chi (v k) (v (k + 1)) x) (fun k _ => hnn k)
    (Finset.mem_range.2 (Nat.mod_lt k h.pos))

/-! ### the convex hull is the intersection of the half planes -/

theorem ConvPoly.hull_eq_halfplanes {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) :
    hull v = {x | ∀ i, 0 ≤ cross (v i) (v (i + 1)) x} := by
  apply Subset.antisymm
  · intro x hx i
    exact h.cross_hull i hx
  intro x hx
  by_contra hxK
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_hull v) h.isClosed hxK
  have hf : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := by
    intro z
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlt : ∀ j, f (v j) < f x := fun j => (hf1 _ (mem_hull v j)).trans hf2
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range n) (fun k => f (v k))
    ⟨0, Finset.mem_range.2 h.pos⟩
  have hmax : ∀ j, f (v j) ≤ f (v m) := by
    intro j
    have := hm (j % n) (Finset.mem_range.2 (Nat.mod_lt _ h.pos))
    simpa only [h.map_mod] using this
  -- main identity for three vectors of the plane
  have key : ∀ a b c : ℂ, f (b - a) * cross b c x - f (c - b) * cross a b x
      + f (x - b) * cross a b c = 0 := by
    intro a b c
    rw [hf (b - a), hf (c - b), hf (x - b)]
    unfold cross
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hj : ∃ j, ¬ f (v m) ≤ f (v j) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ j, f (v j) = f (v m) := fun j => le_antisymm (hmax j) (hcon j)
    have := key (v 0) (v 1) (v 2)
    rw [map_sub, map_sub, map_sub, h0 0, h0 1, h0 2, sub_self, zero_mul, zero_mul, sub_zero, zero_add] at this
    have h3 := h.strict 0
    have h4 := hlt m
    have : 0 < (f x - f (v m)) * cross (v 0) (v 1) (v 2) := mul_pos (by linarith) h3
    linarith
  obtain ⟨j, hj⟩ := hj
  obtain ⟨k, hk1, hk2⟩ := h.exists_step (fun z => f (v m) ≤ f z) hj le_rfl
  have hk := key (v k) (v (k + 1)) (v (k + 2))
  rw [map_sub, map_sub, map_sub] at hk
  have a1 : 0 < f (v (k + 1)) - f (v k) := by linarith [not_le.1 hk1]
  have a2 : f (v (k + 2)) - f (v (k + 1)) ≤ 0 := by linarith [hmax (k + 2)]
  have a3 : 0 < f x - f (v (k + 1)) := by linarith [hlt (k + 1)]
  have b1 := mul_nonneg a1.le (hx (k + 1))
  have b2 := mul_nonneg (neg_nonneg.2 a2) (hx k)
  have b3 := mul_pos a3 (h.strict k)
  have e : k + 1 + 1 = k + 2 := rfl
  rw [e] at b1
  linarith

end RoundLean
