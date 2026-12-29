/-
A closed polygon whose edges turn to the left, through one full turn at most, is weakly convex.
Straight angles and edges of length zero are allowed.  (Lemma "increasing directions" of the paper.)
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RoundLean.Polygon.WeaklyConvex

open Complex

namespace RoundLean

/-- the edges `v k → v (k+1)`, `k < n`, of a closed polygon have the directions `φ k` (and the lengths `ℓ k ≥ 0`), and these
directions increase from `φ 0` to at most `φ 0 + 2π` -/
structure Turning (n : ℕ) (v : ℕ → ℂ) (ℓ φ : ℕ → ℝ) : Prop where
  pos : 0 < n
  per : ∀ k, v (k + n) = v k
  edge : ∀ k < n, v (k + 1) - v k = ℓ k * exp (φ k * I)
  len : ∀ k < n, 0 ≤ ℓ k
  mono : ∀ k, k + 1 < n → φ k ≤ φ (k + 1)
  turn : φ (n - 1) ≤ φ 0 + 2 * Real.pi

/-- the directions, continued around the polygon: `2π` more after each turn -/
noncomputable def dirExt (n : ℕ) (φ : ℕ → ℝ) (k : ℕ) : ℝ := φ (k % n) + 2 * Real.pi * (k / n : ℕ)

namespace Turning

variable {n : ℕ} {v : ℕ → ℂ} {ℓ φ : ℕ → ℝ}

theorem map_mod (h : Turning n v ℓ φ) (k : ℕ) : v (k % n) = v k := Function.Periodic.map_mod_nat (f := v) h.per k

theorem dirExt_mono (h : Turning n v ℓ φ) : Monotone (dirExt n φ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hm := Nat.mod_lt k h.pos
  have hk := Nat.mod_add_div k n
  unfold dirExt
  by_cases h1 : k % n + 1 < n
  · have e0 : k + 1 = k % n + 1 + n * (k / n) := by omega
    have e1 : (k + 1) % n = k % n + 1 := by rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : (k + 1) / n = k / n := by rw [e0, Nat.add_mul_div_left _ _ h.pos, Nat.div_eq_of_lt h1, zero_add]
    rw [e1, e2]
    linarith [h.mono _ h1]
  · have e0 : k % n = n - 1 := by omega
    have e3 : k + 1 = n * (k / n + 1) := by rw [mul_add, mul_one]; omega
    have e1 : (k + 1) % n = 0 := by rw [e3]; exact Nat.mul_mod_right _ _
    have e2 : (k + 1) / n = k / n + 1 := by rw [e3]; exact Nat.mul_div_cancel_left _ h.pos
    rw [e1, e2, e0]
    push_cast
    linarith [h.turn]

theorem dirExt_add (h : Turning n v ℓ φ) (k : ℕ) : dirExt n φ (k + n) = dirExt n φ k + 2 * Real.pi := by
  unfold dirExt
  rw [Nat.add_mod_right, Nat.add_div_right _ h.pos]
  push_cast; ring

/-- the edges, all around -/
theorem edge_ext (h : Turning n v ℓ φ) (k : ℕ) : v (k + 1) - v k = ℓ (k % n) * exp (dirExt n φ k * I) := by
  have h1 := h.edge (k % n) (Nat.mod_lt _ h.pos)
  have h2 : v (k % n + 1) = v (k + 1) := by rw [← h.map_mod (k % n + 1), Nat.mod_add_mod, h.map_mod]
  rw [h.map_mod, h2] at h1
  rw [h1]
  congr 1
  have : ((dirExt n φ k : ℝ) : ℂ) * I = φ (k % n) * I + (k / n : ℕ) * (2 * Real.pi * I) := by
    unfold dirExt; push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem len_ext (h : Turning n v ℓ φ) (k : ℕ) : 0 ≤ ℓ (k % n) := h.len _ (Nat.mod_lt _ h.pos)

/-- one step of the vertex changes the cross product with an edge by `ℓ_i ℓ_k sin(φ_k - φ_i)` -/
theorem cross_step (h : Turning n v ℓ φ) (i k : ℕ) : cross (v i) (v (i + 1)) (v (k + 1)) - cross (v i) (v (i + 1)) (v k)
    = ℓ (i % n) * (ℓ (k % n) * Real.sin (dirExt n φ k - dirExt n φ i)) := by
  have hi := h.edge_ext i
  have hk := h.edge_ext k
  have hi1 := congrArg re hi
  have hi2 := congrArg im hi
  have hk1 := congrArg re hk
  have hk2 := congrArg im hk
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero] at hi1 hi2 hk1 hk2
  have e : cross (v i) (v (i + 1)) (v (k + 1)) - cross (v i) (v (i + 1)) (v k)
      = ((v (i + 1)).re - (v i).re) * ((v (k + 1)).im - (v k).im) - ((v (i + 1)).im - (v i).im) * ((v (k + 1)).re - (v k).re) := by
    unfold cross; ring
  rw [e, hi1, hi2, hk1, hk2, Real.sin_sub]
  ring

/-- **the polygon is weakly convex**: every vertex is on the left of every edge, or on its line -/
theorem cross_nonneg (h : Turning n v ℓ φ) (i j : ℕ) : 0 ≤ cross (v i) (v (i + 1)) (v j) := by
  -- the vertex `j` occurs among `i, …, i + n - 1`
  obtain ⟨m, hm, hmj⟩ : ∃ m, m < n ∧ v (i + m) = v j := by
    refine ⟨(j + (n - i % n)) % n, Nat.mod_lt _ h.pos, ?_⟩
    rw [← h.map_mod (i + _), ← h.map_mod j]
    congr 1
    have := Nat.mod_lt i h.pos
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show i % n + (j + (n - i % n)) = j + n by omega, Nat.add_mod_right]
  rw [← hmj]
  set f : ℕ → ℝ := fun t => cross (v i) (v (i + 1)) (v (i + t)) with hf
  have hstep : ∀ t, f (t + 1) - f t = ℓ (i % n) * (ℓ ((i + t) % n) * Real.sin (dirExt n φ (i + t) - dirExt n φ i)) :=
    fun t => h.cross_step i (i + t)
  have h0 : f 0 = 0 := by simp only [hf, add_zero]; unfold cross; ring
  have hn : f n = 0 := by simp only [hf, h.per]; unfold cross; ring
  have hlen : ∀ t, 0 ≤ ℓ (i % n) * ℓ ((i + t) % n) := fun t => mul_nonneg (h.len_ext _) (h.len_ext _)
  have hlow : ∀ t, 0 ≤ dirExt n φ (i + t) - dirExt n φ i := fun t => sub_nonneg.2 (h.dirExt_mono (Nat.le_add_right _ _))
  have hup : ∀ t ≤ n, dirExt n φ (i + t) - dirExt n φ i ≤ 2 * Real.pi := by
    intro t ht
    have := h.dirExt_mono (Nat.add_le_add_left ht i)
    rw [h.dirExt_add] at this
    linarith
  show 0 ≤ f m
  by_cases hc : dirExt n φ (i + m) - dirExt n φ i ≤ Real.pi
  · -- up to `m` the sum only grows
    have : ∀ t ≤ m, 0 ≤ f t := by
      intro t
      induction t with
      | zero => intro _; exact h0.ge
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := h.dirExt_mono (show i + t ≤ i + m by omega)
        have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (hlow t) (by linarith)
        have h4 := mul_nonneg (hlen t) h3
        have h5 := hstep t
        rw [← mul_assoc] at h5
        linarith
    exact this m le_rfl
  · -- from `m` on the sum only decreases, and it ends at zero
    have : ∀ s, m + s ≤ n → f (m + s) ≤ f m := by
      intro s
      induction s with
      | zero => intro _; exact le_rfl
      | succ s ih =>
        intro hs
        have h1 := ih (by omega)
        have h2 := h.dirExt_mono (show i + m ≤ i + (m + s) by omega)
        have h3 : Real.sin (dirExt n φ (i + (m + s)) - dirExt n φ i) ≤ 0 := by
          have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := dirExt n φ (i + (m + s)) - dirExt n φ i - Real.pi)
            (by linarith [not_le.1 hc]) (by linarith [hup (m + s) (by omega)])
          rw [Real.sin_sub_pi] at h4
          linarith
        have h4 := mul_nonpos_of_nonneg_of_nonpos (hlen (m + s)) h3
        have h5 := hstep (m + s)
        rw [← mul_assoc] at h5
        show f (m + s + 1) ≤ f m
        linarith
    have := this (n - m) (by omega)
    rw [Nat.add_sub_cancel' hm.le, hn] at this
    exact this

/-- if two edges of positive length are not parallel, some vertex is strictly to the left of some edge -/
theorem exists_pos (h : Turning n v ℓ φ) {a b : ℕ} (ha : a < n) (hb : b < n) (hla : 0 < ℓ a) (hlb : 0 < ℓ b)
    (hab : Real.sin (φ b - φ a) ≠ 0) : ∃ i j, 0 < cross (v i) (v (i + 1)) (v j) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j, cross (v a) (v (a + 1)) (v j) = 0 := fun j => le_antisymm (hcon a j) (h.cross_nonneg a j)
  have h2 := h.cross_step a b
  rw [h1, h1, sub_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  unfold dirExt at h2
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h2
  simp only [Nat.cast_zero, mul_zero, add_zero] at h2
  exact mul_ne_zero hla.ne' (mul_ne_zero hlb.ne' hab) h2.symm

/-- the form that the tiling lemma `tiling_of_edges_cancel` asks for -/
theorem weakPoly (h : Turning n v ℓ φ) {a b : ℕ} (ha : a < n) (hb : b < n) (hla : 0 < ℓ a) (hlb : 0 < ℓ b)
    (hab : Real.sin (φ b - φ a) ≠ 0) : WeakPoly n v :=
  ⟨h.pos, h.per, h.cross_nonneg, h.exists_pos ha hb hla hlb hab⟩

end Turning

end RoundLean
