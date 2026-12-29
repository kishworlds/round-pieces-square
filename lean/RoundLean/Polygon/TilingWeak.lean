/-
The general tiling lemma: weakly convex counterclockwise polygons whose oriented edges add up to the boundary of a weakly
convex polygon with distinct vertices tile that polygon.
-/
import RoundLean.Polygon.WeaklyConvex
import RoundLean.Polygon.Tiling

open Metric Set

namespace RoundLean

/-! ### at most one upward edge at each height -/

/-- `v j` lies strictly inside the upward edge `v i → v (i+1)` -/
def Inside (v : ℕ → ℂ) (i j : ℕ) : Prop :=
  (v i).im < (v j).im ∧ (v j).im < (v (i + 1)).im ∧ cross (v i) (v (i + 1)) (v j) = 0

theorem eq_of_cross_of_im {a b p q : ℂ} (hab : a.im < b.im) (hp : cross a b p = 0) (hq : cross a b q = 0)
    (h : p.im = q.im) : p = q := by
  apply Complex.ext _ h
  unfold cross at hp hq
  have : (b.im - a.im) * (p.re - q.re) = 0 := by
    linear_combination hq - hp + (b.re - a.re) * h
  linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]

theorem WeakPoly.no_inside {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (hinj : InjOn v (Finset.range n : Set ℕ)) :
    ∀ i j, ¬ Inside v i j := by
  classical
  have hmod : ∀ a b, v a = v b → a % n = b % n := by
    intro a b hab
    apply hinj (by simpa using Nat.mod_lt _ h.pos) (by simpa using Nat.mod_lt _ h.pos)
    rw [h.map_mod, h.map_mod, hab]
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, j0, h0⟩ := hcon
  -- a bad pair whose inner vertex is lowest
  let S : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter fun p => Inside v p.1 p.2
  have hred : ∀ i j, Inside v i j → Inside v (i % n) (j % n) := by
    intro i j hij
    unfold Inside at *
    rw [h.map_mod_succ, h.map_mod, h.map_mod]; exact hij
  have hS : S.Nonempty := ⟨(i0 % n, j0 % n), by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ h.pos, Nat.mod_lt _ h.pos⟩, hred _ _ h0⟩⟩
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := Finset.exists_min_image S (fun p => (v p.2).im) hS
  have hij := (Finset.mem_filter.1 hij).2
  simp only at hij hmin
  have hlow : ∀ i' j', Inside v i' j' → (v j).im ≤ (v j').im := by
    intro i' j' h'
    have := hmin (i' % n, j' % n) (by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ h.pos, Nat.mod_lt _ h.pos⟩, hred _ _ h'⟩)
    simpa only [h.map_mod] using this
  -- the vertex before `v j`
  obtain ⟨p, hp⟩ : ∃ p, v (p + 1) = v j ∧ (p + 1) % n = j % n := by
    refine ⟨j + n - 1, ?_⟩
    have := h.pos
    rw [show j + n - 1 + 1 = j + n by omega]
    exact ⟨h.per j, Nat.add_mod_right j n⟩
  obtain ⟨hp, hpn⟩ := hp
  obtain ⟨h1, h2, h3⟩ := hij
  have f1 := h.nonneg p i
  have f2 := h.nonneg p (i + 1)
  rw [hp] at f1 f2
  -- both ends of the edge `i` are on the line `v p → v j`
  have hcomb : ((v (i + 1)).im - (v j).im) * cross (v p) (v j) (v i)
      + ((v j).im - (v i).im) * cross (v p) (v j) (v (i + 1)) = 0 := by
    unfold cross at *
    linear_combination ((v p).im - (v j).im) * h3
  have g1 := mul_nonneg (sub_nonneg.2 h2.le) f1
  have g2 := mul_nonneg (sub_nonneg.2 h1.le) f2
  have e1 : cross (v p) (v j) (v i) = 0 :=
    (mul_eq_zero.1 (by linarith : ((v (i + 1)).im - (v j).im) * cross (v p) (v j) (v i) = 0)).resolve_left (by linarith)
  have e2 : cross (v p) (v j) (v (i + 1)) = 0 :=
    (mul_eq_zero.1 (by linarith : ((v j).im - (v i).im) * cross (v p) (v j) (v (i + 1)) = 0)).resolve_left (by linarith)
  have hup : (v i).im < (v (i + 1)).im := h1.trans h2
  have hpL : cross (v i) (v (i + 1)) (v p) = 0 := by
    unfold cross at *
    linear_combination h3 + e2 - e1
  have hipne : v i ≠ v (i + 1) := fun h' => by rw [h'] at hup; exact lt_irrefl _ hup
  have hpj : v p ≠ v j := by
    intro h'
    have h5 := hmod p (p + 1) (h'.trans hp.symm)
    have h6 : n = 1 := by
      by_contra hn
      have h7 : 2 ≤ n := by have := h.pos; omega
      have h8 : (p + 1) ≡ p [MOD n] := h5.symm
      have h9 := (Nat.modEq_iff_dvd' (Nat.le_succ p)).1 h8.symm
      rw [show p + 1 - p = 1 by omega] at h9
      have := Nat.le_of_dvd one_pos h9
      omega
    subst h6
    apply hipne
    have := h.per i
    exact this.symm
  -- a vertex to the left of the edge `i`
  have hdir : (v p).im < (v j).im := by
    obtain ⟨a, b, hab⟩ := h.exists_pos
    have hex : ∃ m, 0 < cross (v i) (v (i + 1)) (v m) := by
      by_contra hc
      push Not at hc
      have hz : ∀ m, cross (v i) (v (i + 1)) (v m) = 0 := fun m => le_antisymm (hc m) (h.nonneg i m)
      have := collinear_cross hipne.symm (hz a) (hz (a + 1)) (hz b)
      linarith
    obtain ⟨m, hm⟩ := hex
    have h5 := h.nonneg p m
    rw [hp] at h5
    -- cross (v p) (v j) (v m) * (height of edge i) = cross (edge i) (v m) * (height of p → j)
    have h6 : ((v (i + 1)).im - (v i).im) * cross (v p) (v j) (v m)
        = ((v j).im - (v p).im) * cross (v i) (v (i + 1)) (v m) := by
      unfold cross at *
      linear_combination (-((v m).im - (v p).im)) * (h3 - hpL) - ((v j).im - (v p).im) * hpL
    have h7 : 0 ≤ ((v j).im - (v p).im) * cross (v i) (v (i + 1)) (v m) := by
      rw [← h6]; exact mul_nonneg (by linarith) h5
    have h8 : 0 ≤ (v j).im - (v p).im := nonneg_of_mul_nonneg_left h7 hm
    rcases h8.lt_or_eq with h9 | h9
    · linarith
    · exact absurd (eq_of_cross_of_im hup hpL h3 (by linarith)) hpj
  rcases lt_trichotomy (v p).im (v i).im with h5 | h5 | h5
  · -- `v i` is inside the edge `p`
    have := hlow p i ⟨h5, by rw [hp]; exact h1, by rw [hp]; exact e1⟩
    linarith
  · have h6 := eq_of_cross_of_im hup hpL (by unfold cross; ring : cross (v i) (v (i + 1)) (v i) = 0) h5
    have h7 : (p + 1) % n = (i + 1) % n := Nat.ModEq.add_right 1 (hmod _ _ h6)
    have h8 : v (i + 1) = v j := by rw [← h.map_mod (i + 1), ← h7, h.map_mod, hp]
    rw [h8] at h2
    exact lt_irrefl _ h2
  · have := hlow i p ⟨h5, hdir.trans h2, hpL⟩
    linarith

/-- at most one edge goes upward through each height -/
theorem WeakPoly.up_unique {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (hinj : InjOn v (Finset.range n : Set ℕ))
    {x : ℂ} {k l : ℕ} (hk : Up (v k) (v (k + 1)) x) (hl : Up (v l) (v (l + 1)) x) : k % n = l % n := by
  wlog hle : (v k).im ≤ (v l).im generalizing k l
  · exact (this hl hk (le_of_not_ge hle)).symm
  have hk' : (v k).im < (v (k + 1)).im := hk.1.trans_lt hk.2
  have hl' : (v l).im < (v (l + 1)).im := hl.1.trans_lt hl.2
  have m1 := cp_mem_up (convex_hull v) (mem_hull v k) (mem_hull v (k + 1)) hk
  have m2 := cp_mem_up (convex_hull v) (mem_hull v l) (mem_hull v (l + 1)) hl
  have h1 := h.cross_hull l m1
  have h2 := h.cross_hull k m2
  rw [cross_eq_cp (by linarith)] at h1 h2
  have h3 := nonneg_of_mul_nonneg_right h1 (by linarith)
  have h4 := nonneg_of_mul_nonneg_right h2 (by linarith)
  have e1 : (cp (v k) (v (k + 1)) x.im).im = x.im := rfl
  have e2 : (cp (v l) (v (l + 1)) x.im).im = x.im := rfl
  rw [e1] at h3
  rw [e2] at h4
  have heq : (cp (v k) (v (k + 1)) x.im).re = (cp (v l) (v (l + 1)) x.im).re := by linarith
  set P := cp (v k) (v (k + 1)) x.im with hP
  have hPl : P = cp (v l) (v (l + 1)) x.im := Complex.ext heq rfl
  have ck : cross (v k) (v (k + 1)) P = 0 := by rw [cross_eq_cp (by linarith), e1, ← hP]; ring
  have cl : cross (v l) (v (l + 1)) P = 0 := by rw [cross_eq_cp (by linarith), e1, ← hPl]; ring
  -- `v l` is on the line of the edge `k`
  have g1 := h.nonneg k l
  have g2 := h.nonneg k (l + 1)
  have hcomb : ((v (l + 1)).im - x.im) * cross (v k) (v (k + 1)) (v l)
      + (x.im - (v l).im) * cross (v k) (v (k + 1)) (v (l + 1)) = 0 := by
    have : ((v (l + 1)).im - (v l).im) * cross (v k) (v (k + 1)) P = 0 := by rw [ck, mul_zero]
    unfold cross at this cl ⊢
    rw [e1] at this cl
    linear_combination this - ((v (k + 1)).im - (v k).im) * cl
  have k1 := mul_nonneg (sub_nonneg.2 hl.2.le) g1
  have k2 := mul_nonneg (sub_nonneg.2 hl.1) g2
  have cz : cross (v k) (v (k + 1)) (v l) = 0 :=
    (mul_eq_zero.1 (by linarith : ((v (l + 1)).im - x.im) * cross (v k) (v (k + 1)) (v l) = 0)).resolve_left
      (by linarith [hl.2])
  rcases hle.lt_or_eq with h5 | h5
  · exact absurd ⟨h5, hl.1.trans_lt hk.2, cz⟩ (h.no_inside hinj k l)
  · have h6 := eq_of_cross_of_im hk' (by unfold cross; ring : cross (v k) (v (k + 1)) (v k) = 0) cz h5
    apply hinj (by simpa using Nat.mod_lt _ h.pos) (by simpa using Nat.mod_lt _ h.pos)
    rw [h.map_mod, h.map_mod, h6]

/-- a weakly convex polygon with distinct vertices winds around once -/
theorem WeakPoly.cnt_le_one {n : ℕ} {v : ℕ → ℂ} (h : WeakPoly n v) (hinj : InjOn v (Finset.range n : Set ℕ)) (x : ℂ) :
    cnt n v x ≤ 1 := by
  classical
  have h1 : cnt n v x ≤ ∑ k ∈ Finset.range n, if Up (v k) (v (k + 1)) x then (1:ℤ) else 0 := by
    apply Finset.sum_le_sum
    intro k _
    unfold chi Up
    split_ifs <;> first | (norm_num; done) | (exfalso; grind)
  refine h1.trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range n).filter fun k => Up (v k) (v (k + 1)) x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have := h.up_unique hinj ha.2 hb.2
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  exact_mod_cast this

/-! ### formal sums of oriented edges -/

/-- an oriented edge as a formal sum; the reverse edge is its negative -/
noncomputable def edge (a b : ℂ) : ℂ × ℂ →₀ ℤ := Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1

theorem edge_swap (a b : ℂ) : edge b a = -edge a b := by unfold edge; abel

/-- the boundary of a polygon as a formal sum of oriented edges -/
noncomputable def bdry (n : ℕ) (v : ℕ → ℂ) : ℂ × ℂ →₀ ℤ := ∑ k ∈ Finset.range n, edge (v k) (v (k + 1))

/-- crossing number of a formal sum of edges -/
noncomputable def chiHom (x : ℂ) : (ℂ × ℂ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun e => (AddMonoidHom.mulRight (chi e.1 e.2 x))

theorem chiHom_single (x : ℂ) (e : ℂ × ℂ) (m : ℤ) : chiHom x (Finsupp.single e m) = m * chi e.1 e.2 x := by
  unfold chiHom
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem chiHom_edge (x a b : ℂ) : chiHom x (edge a b) = 2 * chi a b x := by
  unfold edge
  rw [map_sub, chiHom_single, chiHom_single, chi_swap]; ring

theorem chiHom_bdry (x : ℂ) (n : ℕ) (v : ℕ → ℂ) : chiHom x (bdry n v) = 2 * cnt n v x := by
  unfold bdry cnt
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => chiHom_edge x _ _

/-- an edge may be cut at a point of it -/
theorem chi_cut {a b c : ℂ} (hb : b ∈ segment ℝ a c) (x : ℂ) : chi a c x = chi a b x + chi b c x := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hb
  obtain rfl : s = 1 - t := by linarith
  set b := (1 - t) • a + t • c with hb
  have him : b.im = a.im + t * (c.im - a.im) := by rw [hb]; simp; ring
  have hre : b.re = a.re + t * (c.re - a.re) := by rw [hb]; simp; ring
  have e1 : cross a b x = t * cross a c x := by unfold cross; rw [him, hre]; ring
  have e2 : cross b c x = (1 - t) * cross a c x := by unfold cross; rw [him, hre]; ring
  unfold chi
  rw [e1, e2]
  set d := cross a c x
  rcases ht.eq_or_lt with h0 | h0
  · subst h0
    have : b.im = a.im := by rw [him]; ring
    rw [this]
    simp only [zero_mul, sub_zero, one_mul, lt_irrefl, and_false, ite_false, zero_add]
  rcases hs.eq_or_lt with h1 | h1
  · have h1' : t = 1 := by linarith
    subst h1'
    have : b.im = c.im := by rw [him]; ring
    rw [this]
    simp only [one_mul, sub_self, zero_mul, lt_irrefl, and_false, ite_false, add_zero]
  have n0 : t * d < 0 ↔ d < 0 := ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg h0 h⟩
  have n1 : (1 - t) * d < 0 ↔ d < 0 := ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg h1 h⟩
  simp only [mul_pos_iff_of_pos_left h0, mul_pos_iff_of_pos_left h1, n0, n1]
  have h2 : (a.im < c.im → a.im < b.im ∧ b.im < c.im) ∧ (c.im < a.im → c.im < b.im ∧ b.im < a.im) ∧
      (a.im = c.im → b.im = a.im) := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
    · rw [him]; nlinarith
    · rw [him]; nlinarith
    · rw [him]; nlinarith
    · rw [him]; nlinarith
    · rw [him, h]; ring
  obtain ⟨h3, h4, h5⟩ := h2
  rcases lt_trichotomy a.im c.im with h | h | h
  · obtain ⟨h6, h7⟩ := h3 h
    split_ifs <;> first | (norm_num; done) | (exfalso; grind)
  · have := h5 h
    split_ifs <;> first | (norm_num; done) | (exfalso; grind)
  · obtain ⟨h6, h7⟩ := h4 h
    split_ifs <;> first | (norm_num; done) | (exfalso; grind)

/-- the formal sums that vanish when edges are cut at intermediate points -/
noncomputable def cutGroup : AddSubgroup (ℂ × ℂ →₀ ℤ) :=
  AddSubgroup.closure {e | ∃ a b c : ℂ, b ∈ segment ℝ a c ∧ e = edge a c - edge a b - edge b c}

theorem chiHom_cutGroup (x : ℂ) {e : ℂ × ℂ →₀ ℤ} (he : e ∈ cutGroup) : chiHom x e = 0 := by
  have : cutGroup ≤ (chiHom x).ker := by
    unfold cutGroup
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, b, c, hb, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, chiHom_edge]
    rw [chi_cut hb]; ring
  exact this he

/-! ### the tiling lemma -/

/-- **Tiling lemma T**, general form: the edges of the pieces add up to the boundary of the outer polygon, where edges may be
cut at intermediate points. -/
theorem tiling_of_edges_cancel' {ι : Type*} [Fintype ι] (n : ι → ℕ) (v : ι → ℕ → ℂ) (hv : ∀ i, WeakPoly (n i) (v i))
    {m : ℕ} {w : ℕ → ℂ} (hw : WeakPoly m w) (hinj : InjOn w (Finset.range m : Set ℕ))
    (h : ∑ i, bdry (n i) (v i) - bdry m w ∈ cutGroup) :
    IsConvexPartition (fun i => hull (v i)) (hull w) := by
  have hsum : ∀ x, ∑ i, cnt (n i) (v i) x = cnt m w x := by
    intro x
    have h1 := chiHom_cutGroup x h
    rw [map_sub, map_sum, chiHom_bdry] at h1
    simp only [chiHom_bdry] at h1
    rw [← Finset.mul_sum] at h1
    omega
  obtain ⟨h1, h2⟩ := tiling_core (fun i => hull (v i)) (hull w) (fun i => cnt (n i) (v i)) (cnt m w)
    (fun i => (hv i).isClosed) (fun i => convex_hull _) (fun i => (hv i).interior_nonempty) hw.isClosed (convex_hull w)
    hw.interior_nonempty (fun i x => (hv i).cnt_nonneg x) (fun i x hx => (hv i).one_le_cnt hx)
    (fun i x hx => (hv i).mem_of_cnt hx) (hw.cnt_le_one hinj) (fun x hx => hw.one_le_cnt hx)
    (fun x hx => hw.mem_of_cnt hx) hsum
  exact ⟨fun i => (hv i).isConvexPiece, h1, h2⟩

/-- **The general tiling lemma.** -/
theorem tiling_of_edges_cancel {ι : Type*} [Fintype ι] (n : ι → ℕ) (v : ι → ℕ → ℂ) (hv : ∀ i, WeakPoly (n i) (v i))
    {m : ℕ} {w : ℕ → ℂ} (hw : WeakPoly m w) (hinj : InjOn w (Finset.range m : Set ℕ))
    (h : ∑ i, bdry (n i) (v i) = bdry m w) :
    IsConvexPartition (fun i => hull (v i)) (hull w) :=
  tiling_of_edges_cancel' n v hv hw hinj (by rw [h, sub_self]; exact cutGroup.zero_mem)

end RoundLean
