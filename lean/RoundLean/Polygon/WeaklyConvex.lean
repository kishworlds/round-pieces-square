/-
Weakly convex polygons: vertices with angle 180° are allowed.  `ConvPoly` asks three consecutive vertices to turn left; `WeakPoly`
only asks that every vertex is on the left of (or on) every edge line and that not all vertices are on one line.
The three properties of the crossing number `cnt` are proved as for `ConvPoly`.  (A sequence that runs twice around is not excluded.)
-/
import RoundLean.Polygon.Aspect

open Metric Set

namespace RoundLean

/-- a weakly convex counterclockwise polygon, as an `n`-periodic sequence of vertices -/
structure WeakPoly (n : ℕ) (v : ℕ → ℂ) : Prop where
  pos : 0 < n
  per : ∀ k, v (k + n) = v k
  nonneg : ∀ i j, 0 ≤ cross (v i) (v (i + 1)) (v j)
  exists_pos : ∃ i j, 0 < cross (v i) (v (i + 1)) (v j)

theorem ConvPoly.weak {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) : WeakPoly n v :=
  ⟨h.pos, h.per, h.nonneg, 0, 2, h.strict 0⟩

theorem WeakPoly.map_mod {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (k : ℕ) : v (k % n) = v k :=
  Function.Periodic.map_mod_nat (f := v) h.per k

theorem WeakPoly.map_mod_succ {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (k : ℕ) :
    v (k % n + 1) = v (k + 1) := by
  rw [← h.map_mod (k % n + 1), Nat.mod_add_mod, h.map_mod]

theorem WeakPoly.per_mul {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (k m : ℕ) : v (k + m * n) = v k := by
  rw [← h.map_mod (k + m * n), Nat.add_mul_mod_self_right, h.map_mod]

/-- a property that fails somewhere and holds somewhere switches on at some step -/
theorem WeakPoly.exists_step {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (p : ℂ → Prop) {j m : ℕ}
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

theorem WeakPoly.range_eq {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) :
    range v = ((Finset.range n).image v : Finset ℂ) := by
  ext z
  simp only [mem_range, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % n, Nat.mod_lt _ h.pos, h.map_mod k⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

theorem WeakPoly.isClosed {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) : IsClosed (hull v) := by
  unfold hull
  rw [h.range_eq]
  exact (Finset.finite_toSet _).isClosed_convexHull ℝ

theorem WeakPoly.cross_hull {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (k : ℕ) {x : ℂ} (hx : x ∈ hull v) :
    0 ≤ cross (v k) (v (k + 1)) x := by
  have : hull v ⊆ {x | 0 ≤ cross (v k) (v (k + 1)) x} := by
    apply convexHull_min _ (convex_cross_nonneg _ _)
    rintro _ ⟨j, rfl⟩
    exact h.nonneg k j
  exact this hx

theorem WeakPoly.sum_ab {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (x : ℂ) :
    ∑ k ∈ Finset.range n, (ab x (v (k + 1)) - ab x (v k)) = 0 := by
  rw [Finset.sum_range_sub (fun k => ab x (v k))]
  have := h.per 0
  rw [zero_add] at this
  rw [this, sub_self]

/-- the crossing point of every downward edge is weakly left of that of every upward edge -/
theorem WeakPoly.down_le_up {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) {x : ℂ} {k l : ℕ}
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

/-- the crossing number is never negative -/
theorem WeakPoly.cnt_nonneg {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (x : ℂ) : 0 ≤ cnt n v x := by
  by_cases hd : ∃ l, Up (v (l + 1)) (v l) x ∧ cross (v l) (v (l + 1)) x < 0
  · obtain ⟨l, hl, hl2⟩ := hd
    rw [← h.sum_ab x]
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
theorem WeakPoly.mem_of_cnt {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) {x : ℂ} (hx : 1 ≤ cnt n v x) :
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
      rw [← h.sum_ab x]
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

/-- the crossing number is at least 1 at interior points -/
theorem WeakPoly.one_le_cnt {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) {x : ℂ} (hx : x ∈ interior (hull v)) :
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

/-- three points on the line through `a ≠ b` have cross product zero -/
theorem collinear_cross {a b p q r : ℂ} (hab : b ≠ a) (hp : cross a b p = 0) (hq : cross a b q = 0)
    (hr : cross a b r = 0) : cross p q r = 0 := by
  have hN : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
    intro h0
    apply hab
    apply Complex.ext <;> nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)]
  have : ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) * cross p q r = 0 := by
    unfold cross at *
    linear_combination
      ((b.re - a.re) * (r.re - q.re) + (b.im - a.im) * (r.im - q.im)) * hp
      + ((b.re - a.re) * (p.re - r.re) + (b.im - a.im) * (p.im - r.im)) * hq
      + ((b.re - a.re) * (q.re - p.re) + (b.im - a.im) * (q.im - p.im)) * hr
  exact (mul_eq_zero.1 this).resolve_left hN

/-! ### the interior is not empty -/

/-- barycentric coordinates in the triangle `a b c` -/
theorem mem_of_barycentric {K : Set ℂ} (hK : Convex ℝ K) {a b c x : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h : 0 < cross a b c) (h1 : 0 ≤ cross b c x) (h2 : 0 ≤ cross c a x) (h3 : 0 ≤ cross a b x) : x ∈ K := by
  have hs : cross b c x + cross c a x + cross a b x = cross a b c := by unfold cross; ring
  have := hK.sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![cross b c x / cross a b c, cross c a x / cross a b c, cross a b x / cross a b c]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp only [Fin.sum_univ_three]; simp; field_simp; linarith)
    (by intro i _; fin_cases i <;> simpa)
  convert this using 1
  simp only [Fin.sum_univ_three]
  have hne := h.ne'
  apply Complex.ext
  · simp [Complex.add_re, Complex.real_smul, Complex.mul_re]
    field_simp
    unfold cross; ring
  · simp [Complex.add_im, Complex.real_smul, Complex.mul_im]
    field_simp
    unfold cross; ring

theorem continuous_cross (a b : ℂ) : Continuous fun x => cross a b x := by
  unfold cross; fun_prop

theorem WeakPoly.interior_nonempty {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) : (interior (hull v)).Nonempty := by
  obtain ⟨i, j, hij⟩ := h.exists_pos
  set a := v i
  set b := v (i + 1)
  set c := v j
  have hopen : IsOpen {x | 0 < cross b c x ∧ 0 < cross c a x ∧ 0 < cross a b x} := by
    have e : {x | 0 < cross b c x ∧ 0 < cross c a x ∧ 0 < cross a b x}
        = {x | 0 < cross b c x} ∩ ({x | 0 < cross c a x} ∩ {x | 0 < cross a b x}) := by ext x; simp
    rw [e]
    exact (isOpen_lt continuous_const (continuous_cross b c)).inter
      ((isOpen_lt continuous_const (continuous_cross c a)).inter (isOpen_lt continuous_const (continuous_cross a b)))
  refine ⟨(a + b + c) / 3, interior_maximal ?_ hopen ?_⟩
  · rintro x ⟨h1, h2, h3⟩
    exact mem_of_barycentric (convex_hull v) (mem_hull v _) (mem_hull v _) (mem_hull v _) hij h1.le h2.le h3.le
  · have e : ((a + b + c) / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) * (a + b + c) := by push_cast; ring
    have e1 : cross b c ((a + b + c) / 3) = cross a b c / 3 := by
      rw [e]; unfold cross; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have e2 : cross c a ((a + b + c) / 3) = cross a b c / 3 := by
      rw [e]; unfold cross; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have e3 : cross a b ((a + b + c) / 3) = cross a b c / 3 := by
      rw [e]; unfold cross; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    refine ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, e3] <;> positivity

theorem WeakPoly.isConvexPiece {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) : IsConvexPiece (hull v) := by
  refine ⟨⟨(Finset.range n).image v, ?_⟩, h.interior_nonempty⟩
  rw [← h.range_eq]; rfl

/-! ### the convex hull is the intersection of the half planes (consecutive vertices distinct) -/

theorem WeakPoly.hull_eq_halfplanes {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (hne : ∀ k, v k ≠ v (k + 1)) :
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
  have key : ∀ a b c y : ℂ, f (b - a) * cross b c y - f (c - b) * cross a b y
      + f (y - b) * cross a b c = 0 := by
    intro a b c y
    rw [hf (b - a), hf (c - b), hf (y - b)]
    unfold cross
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  obtain ⟨i0, j0, h00⟩ := h.exists_pos
  have hj : ∃ j, ¬ f (v m) ≤ f (v j) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ j, f (v j) = f (v m) := fun j => le_antisymm (hmax j) (hcon j)
    have := key (v i0) (v (i0 + 1)) (v j0) x
    rw [map_sub, map_sub, map_sub, h0 i0, h0 (i0 + 1), h0 j0, sub_self, zero_mul, zero_mul, sub_zero, zero_add] at this
    have h4 := hlt m
    have : 0 < (f x - f (v m)) * cross (v i0) (v (i0 + 1)) (v j0) := mul_pos (by linarith) h00
    linarith
  obtain ⟨j, hj⟩ := hj
  obtain ⟨k, hk1, hk2⟩ := h.exists_step (fun z => f (v m) ≤ f z) hj le_rfl
  have hk := key (v k) (v (k + 1)) (v (k + 2)) x
  have e : k + 1 + 1 = k + 2 := rfl
  have hne' := hne (k + 1)
  have hall := fun j => h.nonneg k j
  have hall' := fun j => h.nonneg (k + 1) j
  have hx1 := hx (k + 1)
  have hstep := h.nonneg k (k + 2)
  rw [e] at hx1 hne'
  simp only [e] at hall'
  have a1 : 0 < f (v (k + 1) - v k) := by rw [map_sub]; linarith [not_le.1 hk1]
  have a2 : f (v (k + 2) - v (k + 1)) ≤ 0 := by rw [map_sub]; linarith [hmax (k + 2)]
  have a3 : 0 < f (x - v (k + 1)) := by rw [map_sub]; linarith [hlt (k + 1)]
  have b1 := mul_nonneg a1.le hx1
  have b2 := mul_nonneg (neg_nonneg.2 a2) (hx k)
  have b3 := mul_nonneg a3.le hstep
  have c0 : cross (v k) (v (k + 1)) (v (k + 2)) = 0 := by
    have : f (x - v (k + 1)) * cross (v k) (v (k + 1)) (v (k + 2)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left a3.ne'
  have a2' : f (v (k + 2) - v (k + 1)) < 0 := by
    rcases a2.lt_or_eq with h1 | h1
    · exact h1
    exfalso
    -- `e` is parallel to `d` and `f e = 0`, `f d > 0`, hence `e = 0`
    rw [hf] at h1 a1
    unfold cross at c0
    simp only [Complex.sub_re, Complex.sub_im] at h1 a1
    apply hne'
    have r1 : ((v (k + 2)).re - (v (k + 1)).re) * (((v (k + 1)).re - (v k).re) * f 1 + ((v (k + 1)).im - (v k).im) * f Complex.I) = 0 := by
      linear_combination ((v (k + 1)).re - (v k).re) * h1 - f Complex.I * c0
    have r2 : ((v (k + 2)).im - (v (k + 1)).im) * (((v (k + 1)).re - (v k).re) * f 1 + ((v (k + 1)).im - (v k).im) * f Complex.I) = 0 := by
      linear_combination ((v (k + 1)).im - (v k).im) * h1 + f 1 * c0
    apply Complex.ext
    · linarith [(mul_eq_zero.1 r1).resolve_right a1.ne']
    · linarith [(mul_eq_zero.1 r2).resolve_right a1.ne']
  have hz : ∀ j, cross (v k) (v (k + 1)) (v j) = 0 := by
    intro j
    have h1 := key (v k) (v (k + 1)) (v (k + 2)) (v j)
    rw [c0, mul_zero, add_zero] at h1
    have h2 := mul_nonneg a1.le (hall' j)
    have h3 := mul_nonneg (neg_nonneg.2 a2) (hall j)
    have h4 : f (v (k + 2) - v (k + 1)) * cross (v k) (v (k + 1)) (v j) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left a2'.ne
  have hd : v (k + 1) ≠ v k := (hne k).symm
  have := collinear_cross hd (hz i0) (hz (i0 + 1)) (hz j0)
  linarith

theorem WeakPoly.closedBall_subset {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (hne : ∀ k, v k ≠ v (k + 1)) {c : ℂ} {r : ℝ}
    (hin : ∀ i, r * ‖v (i + 1) - v i‖ ≤ cross (v i) (v (i + 1)) c) : closedBall c r ⊆ hull v := by
  intro x hx
  rw [h.hull_eq_halfplanes hne]
  intro i
  have h1 := cross_ge (v i) (v (i + 1)) c x
  have h2 : ‖x - c‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (v (i + 1) - v i))
  linarith [hin i]

end RoundLean
