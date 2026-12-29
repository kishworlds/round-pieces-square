/-
If the oriented edges of finitely many strictly convex polygons cancel, except for the boundary of the unit square, then the
polygons tile the unit square.  The proof counts crossings (`cnt`); the unit square enters as an outer region.
-/
import RoundLean.Polygon.ConvexPolygon

open Metric Set

namespace RoundLean

/-- If integer-valued functions `N i` "count" closed convex sets `P i` with non-empty interior, `NS` counts `S`,
and `∑ N i = NS` at every point, then the `P i` tile `S`. -/
theorem tiling_core {ι : Type*} [Fintype ι] (P : ι → Set ℂ) (S : Set ℂ) (N : ι → ℂ → ℤ) (NS : ℂ → ℤ)
    (hcl : ∀ i, IsClosed (P i)) (hcv : ∀ i, Convex ℝ (P i)) (hint : ∀ i, (interior (P i)).Nonempty)
    (hScl : IsClosed S) (hScv : Convex ℝ S) (hSint : (interior S).Nonempty)
    (p1 : ∀ i x, 0 ≤ N i x) (p2 : ∀ i, ∀ x ∈ interior (P i), 1 ≤ N i x) (p3 : ∀ i x, 1 ≤ N i x → x ∈ P i)
    (s1 : ∀ x, NS x ≤ 1) (s2 : ∀ x ∈ interior S, 1 ≤ NS x) (s3 : ∀ x, 1 ≤ NS x → x ∈ S)
    (hsum : ∀ x, ∑ i, N i x = NS x) :
    (Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) ∧ ⋃ i, P i = S := by
  classical
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have h1 := p2 i x hi
    have h2 := p2 j x hj
    have h3 : ∑ k ∈ ({i, j} : Finset ι), N k x ≤ ∑ k, N k x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => p1 k x)
    rw [Finset.sum_pair hij, hsum] at h3
    linarith [s1 x]
  · apply iUnion_subset
    intro i
    have h1 : interior (P i) ⊆ S := by
      intro x hx
      apply s3
      rw [← hsum]
      exact (p2 i x hx).trans (Finset.single_le_sum (f := fun k => N k x) (fun k _ => p1 k x) (Finset.mem_univ i))
    calc P i ⊆ closure (P i) := subset_closure
      _ = closure (interior (P i)) := ((hcv i).closure_interior_eq_closure_of_nonempty_interior (hint i)).symm
      _ ⊆ S := closure_minimal h1 hScl
  · have h1 : interior S ⊆ ⋃ i, P i := by
      intro x hx
      have h2 := s2 x hx
      rw [← hsum] at h2
      by_contra hcon
      have h3 : ∑ i, N i x ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        by_contra h4
        exact hcon (mem_iUnion.2 ⟨i, p3 i x (by omega)⟩)
      omega
    calc S ⊆ closure S := subset_closure
      _ = closure (interior S) := (hScv.closure_interior_eq_closure_of_nonempty_interior hSint).symm
      _ ⊆ ⋃ i, P i := closure_minimal h1 (isClosed_iUnion_of_finite hcl)

/-! ### the unit square -/

theorem unitSquare_eq : unitSquare = Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1 := by
  ext z; rw [Complex.mem_reProdIm]; rfl

theorem isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_eq]; exact isClosed_Icc.reProdIm isClosed_Icc

theorem interior_unitSquare : interior unitSquare = Ioo (0:ℝ) 1 ×ℂ Ioo (0:ℝ) 1 := by
  rw [unitSquare_eq, Complex.interior_reProdIm, interior_Icc]

theorem interior_unitSquare_nonempty : (interior unitSquare).Nonempty := by
  rw [interior_unitSquare]
  exact ⟨⟨1/2, 1/2⟩, by rw [Complex.mem_reProdIm]; constructor <;> constructor <;> norm_num⟩

theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy s t hs ht hst
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hy
  have e1 : (s • x + t • y).re = s * x.re + t * y.re := by simp
  have e2 : (s • x + t • y).im = s * x.im + t * y.im := by simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; positivity
  · rw [e1]; nlinarith
  · rw [e2]; positivity
  · rw [e2]; nlinarith

open Classical in
/-- the half-open square, as a counting function -/
noncomputable def cntSquare (x : ℂ) : ℤ := if 0 ≤ x.re ∧ x.re < 1 ∧ 0 ≤ x.im ∧ x.im < 1 then 1 else 0

theorem cntSquare_le (x : ℂ) : cntSquare x ≤ 1 := by unfold cntSquare; split_ifs <;> norm_num

theorem mem_of_cntSquare (x : ℂ) (h : 1 ≤ cntSquare x) : x ∈ unitSquare := by
  unfold cntSquare at h
  split_ifs at h with h1
  · exact ⟨⟨h1.1, h1.2.1.le⟩, h1.2.2.1, h1.2.2.2.le⟩
  · norm_num at h

theorem one_le_cntSquare (x : ℂ) (h : x ∈ interior unitSquare) : 1 ≤ cntSquare x := by
  rw [interior_unitSquare, Complex.mem_reProdIm] at h
  unfold cntSquare
  rw [ite_eq_left ⟨h.1.1.le, h.1.2, h.2.1.le, h.2.2⟩]

/-- **Tiling of the unit square.**  Convex polygons whose crossing numbers add up to those of the square tile it. -/
theorem partition_of_cnt {ι : Type*} [Fintype ι] (n : ι → ℕ) (v : ι → ℕ → ℂ)
    (hv : ∀ i, ConvPoly (n i) (v i)) (hint : ∀ i, (interior (hull (v i))).Nonempty)
    (hsum : ∀ x, ∑ i, cnt (n i) (v i) x = cntSquare x) :
    IsConvexPartition (fun i => hull (v i)) unitSquare := by
  obtain ⟨h1, h2⟩ := tiling_core (fun i => hull (v i)) unitSquare (fun i => cnt (n i) (v i)) cntSquare
    (fun i => (hv i).isClosed) (fun i => convex_hull _) hint isClosed_unitSquare convex_unitSquare
    interior_unitSquare_nonempty (fun i x => (hv i).cnt_nonneg x) (fun i x hx => (hv i).one_le_cnt hx)
    (fun i x hx => (hv i).mem_of_cnt hx) cntSquare_le one_le_cntSquare mem_of_cntSquare hsum
  refine ⟨fun i => ⟨⟨(Finset.range (n i)).image (v i), ?_⟩, hint i⟩, h1, h2⟩
  rw [← (hv i).range_eq]
  rfl

end RoundLean
