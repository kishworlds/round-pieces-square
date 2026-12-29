/-
An upper bound for the aspect ratio of a polygon from one disk inside it and one disk that contains it.
-/
import Mathlib.Analysis.Normed.Module.Convex
import RoundLean.Polygon.ConvexPolygon

open Metric Set

namespace RoundLean

theorem cross_ge (a b c x : ℂ) : cross a b c - ‖b - a‖ * ‖x - c‖ ≤ cross a b x := by
  have h : |(b.re - a.re) * (x.im - c.im) - (b.im - a.im) * (x.re - c.re)| ≤ ‖b - a‖ * ‖x - c‖ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg ((b.re - a.re) * (x.re - c.re) + (b.im - a.im) * (x.im - c.im))]
  have h2 := (abs_le.1 h).1
  unfold cross
  nlinarith

/-- the inner circle: at distance at least `r` from every edge line, hence inside the polygon -/
theorem ConvPoly.closedBall_subset {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) {c : ℂ} {r : ℝ}
    (hin : ∀ i, r * ‖v (i + 1) - v i‖ ≤ cross (v i) (v (i + 1)) c) : closedBall c r ⊆ hull v := by
  intro x hx
  rw [h.hull_eq_halfplanes]
  intro i
  have h1 := cross_ge (v i) (v (i + 1)) c x
  have h2 : ‖x - c‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (v (i + 1) - v i))
  linarith [hin i]

/-- the outer circle -/
theorem hull_subset_closedBall {v : ℕ → ℂ} {o : ℂ} {R : ℝ} (hout : ∀ i, ‖v i - o‖ ≤ R) :
    hull v ⊆ closedBall o R := by
  apply convexHull_min _ (convex_closedBall o R)
  rintro _ ⟨i, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  exact hout i

theorem radius_le {c o : ℂ} {r R : ℝ} (hr : 0 ≤ r) (h : closedBall c r ⊆ closedBall o R) : r ≤ R := by
  have h1 : c + (r : ℂ) ∈ closedBall o R := h (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr])
  have h2 : c - (r : ℂ) ∈ closedBall o R := h (by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr])
  have h3 := dist_triangle_right (c + (r : ℂ)) (c - (r : ℂ)) o
  rw [mem_closedBall] at h1 h2
  have h4 : dist (c + (r : ℂ)) (c - (r : ℂ)) = 2 * r := by
    rw [dist_eq_norm, show c + (r : ℂ) - (c - (r : ℂ)) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- general form: the two radii are really compared (no empty `sInf`/`sSup`, no division by zero) -/
theorem radii_of_disks {P : Set ℂ} {c o : ℂ} {r R : ℝ} (hr : 0 < r)
    (h1 : closedBall c r ⊆ P) (h2 : P ⊆ closedBall o R) : r ≤ inRadius P ∧ outRadius P ≤ R := by
  constructor
  · apply le_csSup
    · refine ⟨R, ?_⟩
      rintro r' ⟨hr', c', hc'⟩
      exact radius_le hr' (hc'.trans h2)
    · exact ⟨hr.le, c, h1⟩
  · apply csInf_le
    · exact ⟨0, fun R' h => h.1⟩
    · exact ⟨hr.le.trans (radius_le hr.le (h1.trans h2)), o, h2⟩

theorem aspect_le_of_disks {P : Set ℂ} {c o : ℂ} {r R γ : ℝ} (hr : 0 < r)
    (h1 : closedBall c r ⊆ P) (h2 : P ⊆ closedBall o R) (hγ : R ≤ γ * r) : aspect P ≤ γ := by
  obtain ⟨h3, h4⟩ := radii_of_disks hr h1 h2
  have h5 : 0 ≤ R := hr.le.trans (radius_le hr.le (h1.trans h2))
  have h6 : 0 ≤ γ := nonneg_of_mul_nonneg_left (h5.trans hγ) hr
  unfold aspect
  rw [div_le_iff₀ (hr.trans_le h3)]
  exact h4.trans (hγ.trans (mul_le_mul_of_nonneg_left h3 h6))

theorem aspect_le_of_circles {n : ℕ} {v : ℕ → ℂ} (h : ConvPoly n v) {c o : ℂ} {r R γ : ℝ} (hr : 0 < r)
    (hin : ∀ i, r * ‖v (i + 1) - v i‖ ≤ cross (v i) (v (i + 1)) c) (hout : ∀ i, ‖v i - o‖ ≤ R)
    (hγ : R ≤ γ * r) : aspect (hull v) ≤ γ :=
  aspect_le_of_disks hr (h.closedBall_subset hin) (hull_subset_closedBall hout) hγ

theorem interior_nonempty_of_disk {P : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (h1 : closedBall c r ⊆ P) :
    (interior P).Nonempty :=
  ⟨c, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (closedBall_mem_nhds c hr) h1)⟩

/-! ### the definitions are not degenerate -/

theorem IsConvexPiece.disks {P : Set ℂ} (h : IsConvexPiece P) :
    ∃ (c o : ℂ) (r R : ℝ), 0 < r ∧ closedBall c r ⊆ P ∧ P ⊆ closedBall o R := by
  obtain ⟨⟨s, rfl⟩, ⟨c, hc⟩⟩ := h
  obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hb : Bornology.IsBounded (convexHull ℝ (s : Set ℂ)) :=
    ((s.finite_toSet).isCompact_convexHull ℝ).isBounded
  obtain ⟨R, h2⟩ := hb.subset_closedBall 0
  exact ⟨c, 0, r, R, hr, h1, h2⟩

/-- the inner radius of a convex piece is positive, so `aspect` is a genuine quotient -/
theorem IsConvexPiece.inRadius_pos {P : Set ℂ} (h : IsConvexPiece P) : 0 < inRadius P := by
  obtain ⟨c, o, r, R, hr, h1, h2⟩ := h.disks
  exact hr.trans_le (radii_of_disks hr h1 h2).1

/-- the aspect ratio of a convex piece is at least 1 -/
theorem IsConvexPiece.one_le_aspect {P : Set ℂ} (h : IsConvexPiece P) : 1 ≤ aspect P := by
  have hpos := h.inRadius_pos
  obtain ⟨c, o, r, R, hr, h1, h2⟩ := h.disks
  unfold aspect
  rw [one_le_div hpos]
  unfold inRadius outRadius
  refine csSup_le ?_ ?_
  · exact ⟨r, hr.le, c, h1⟩
  rintro r' ⟨hr', c', hc'⟩
  refine le_csInf ?_ ?_
  · exact ⟨R, hr.le.trans (radius_le hr.le (h1.trans h2)), o, h2⟩
  rintro R' ⟨_, o', ho'⟩
  exact radius_le hr' (hc'.trans ho')

end RoundLean
