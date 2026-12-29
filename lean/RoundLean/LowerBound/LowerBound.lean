/-
Theorem 1(i) of the paper: every finite convex partition of the unit square has a piece with aspect ratio above `γ*`.
-/
import RoundLean.LowerBound.Sides
import RoundLean.Polygon.Tiling

open Metric Set Filter Topology

namespace RoundLean

/-! ### the reflection in the diagonal -/

/-- `(x, y) ↦ (y, x)` -/
noncomputable def sw : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' t x := by apply Complex.ext <;> simp
  left_inv z := rfl
  right_inv z := rfl
  norm_map' z := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    exact add_comm _ _

theorem sw_mem {P : Set ℂ} (x y : ℝ) : (⟨x, y⟩ : ℂ) ∈ sw '' P ↔ (⟨y, x⟩ : ℂ) ∈ P := by
  constructor
  · rintro ⟨z, hz, h⟩
    have h1 : z.im = x := congrArg Complex.re h
    have h2 : z.re = y := congrArg Complex.im h
    rwa [← h1, ← h2]
  · intro h
    exact ⟨_, h, rfl⟩

theorem outRadius_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) (P : Set ℂ) : outRadius (e '' P) = outRadius P := by
  unfold outRadius
  congr 1
  ext R
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨o, ho⟩
    refine ⟨e.symm o, ?_⟩
    rw [← e.preimage_closedBall]
    exact image_subset_iff.1 ho
  · rintro ⟨o, ho⟩
    refine ⟨e o, ?_⟩
    rw [← e.image_closedBall]
    exact image_mono ho

theorem inRadius_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) (P : Set ℂ) : inRadius (e '' P) = inRadius P := by
  unfold inRadius
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, ?_⟩
    have h1 : e '' closedBall (e.symm c) r ⊆ e '' P := by
      rw [e.image_closedBall, e.apply_symm_apply]; exact hc
    exact (image_subset_image_iff e.injective).1 h1
  · rintro ⟨c, hc⟩
    refine ⟨e c, ?_⟩
    rw [← e.image_closedBall]
    exact image_mono hc

theorem aspect_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) (P : Set ℂ) : aspect (e '' P) = aspect P := by
  unfold aspect; rw [outRadius_image, inRadius_image]

theorem interior_image (e : ℂ ≃ₗᵢ[ℝ] ℂ) (P : Set ℂ) : interior (e '' P) = e '' interior P :=
  (e.toHomeomorph.image_interior P).symm

theorem IsConvexPiece.image {P : Set ℂ} (h : IsConvexPiece P) (e : ℂ ≃ₗᵢ[ℝ] ℂ) : IsConvexPiece (e '' P) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨s, rfl⟩, _⟩ := h
    refine ⟨s.image e, ?_⟩
    rw [Finset.coe_image]
    exact (e.toLinearEquiv.toLinearMap.image_convexHull (s : Set ℂ)).symm
  · rw [interior_image]
    exact h.2.image _

theorem IsConvexPartition.swap {ι : Type*} {P : ι → Set ℂ} (h : IsConvexPartition P unitSquare) :
    IsConvexPartition (fun i => sw '' P i) unitSquare := by
  refine ⟨fun i => (h.piece i).image sw, fun i j hij => ?_, ?_⟩
  · simp only [interior_image]
    exact (disjoint_image_iff sw.injective).2 (h.disj hij)
  · rw [← image_iUnion, h.cover]
    ext z
    rw [show z = ⟨z.re, z.im⟩ from rfl, sw_mem]
    exact and_comm

/-! ### pieces on the bottom side -/

section
variable {ι : Type*} {P : ι → Set ℂ}

theorem IsConvexPartition.subset (h : IsConvexPartition P unitSquare) (i : ι) : P i ⊆ unitSquare := by
  rw [← h.cover]; exact subset_iUnion P i

theorem IsConvexPartition.up (h : IsConvexPartition P unitSquare) (i : ι) : ∀ p ∈ P i, 0 ≤ p.im :=
  fun _ hp => (h.subset i hp).2.1

/-- the points of the bottom line in a set -/
def bot (P : Set ℂ) : Set ℝ := {x | (⟨x, 0⟩ : ℂ) ∈ P}

theorem isClosed_bot {P : Set ℂ} (h : IsClosed P) : IsClosed (bot P) :=
  h.preimage Complex.continuous_ofReal

theorem IsConvexPartition.isCompact_bot (h : IsConvexPartition P unitSquare) (i : ι) : IsCompact (bot (P i)) :=
  (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset (isClosed_bot (h.piece i).isCompact.isClosed)
    (fun _ hx => (h.subset i hx).1)

/-- to the right of every point `x₀ < 1` of the bottom side starts a segment of the side inside one piece -/
theorem IsConvexPartition.cover_right [Finite ι] (h : IsConvexPartition P unitSquare) {x₀ : ℝ} (h0 : 0 ≤ x₀)
    (h1 : x₀ < 1) : ∃ i x₁, x₀ < x₁ ∧ x₀ ∈ bot (P i) ∧ x₁ ∈ bot (P i) := by
  by_contra hcon
  push Not at hcon
  have h2 : ∀ i, ∀ᶠ x in 𝓝[>] x₀, x ∉ bot (P i) := by
    intro i
    by_cases h3 : x₀ ∈ bot (P i)
    · filter_upwards [self_mem_nhdsWithin] with x hx hx'
      exact hcon i x hx h3 hx'
    · exact nhdsWithin_le_nhds ((isClosed_bot (h.piece i).isCompact.isClosed).isOpen_compl.mem_nhds h3)
  have h4 : ∀ᶠ x in 𝓝[>] x₀, x ∈ Ioo x₀ 1 := Ioo_mem_nhdsGT h1
  obtain ⟨x, h5, h6⟩ := ((eventually_all.2 h2).and h4).exists
  have h7 : (⟨x, 0⟩ : ℂ) ∈ unitSquare :=
    ⟨⟨by linarith [h6.1], h6.2.le⟩, le_rfl, zero_le_one⟩
  rw [← h.cover] at h7
  obtain ⟨i, hi⟩ := mem_iUnion.1 h7
  exact h5 i hi

/-- piece `i` has a segment of the bottom side with right end `w`, where its angle is at least `π - θ*` -/
def Good (P : ι → Set ℂ) (i : ι) (w : ℝ) : Prop :=
  ∃ a, a < w ∧ a ∈ bot (P i) ∧ IsGreatest (bot (P i)) w ∧
    ∃ l v, kStar ≤ l ∧ v ∈ P i ∧ 0 < v.im ∧ v.re - w = l * v.im

/-- the right end of a piece on the bottom side -/
theorem IsConvexPartition.right_end (h : IsConvexPartition P unitSquare) (i : ι) {x : ℝ} (hx : x ∈ bot (P i)) :
    ∃ w l v, IsGreatest (bot (P i)) w ∧ v ∈ P i ∧ 0 < v.im ∧ v.re - w = l * v.im ∧
      ∀ p ∈ P i, p.re - w ≤ l * p.im := by
  obtain ⟨w, hw⟩ := (h.isCompact_bot i).exists_isGreatest ⟨x, hx⟩
  obtain ⟨k, v, hv, hv0, hvk, hall⟩ := (h.piece i).exists_end_slope (h.up i) (-1) w (fun p hp hp0 => by
    have : p.re ≤ w := hw.2 (by
      change (⟨p.re, 0⟩ : ℂ) ∈ P i
      rw [← hp0]; exact hp)
    linarith)
  exact ⟨w, -k, v, hw, hv, hv0, by linarith, fun p hp => by linarith [hall p hp]⟩

/-- if the left angle is at most `θ*` then so is the angle that is left over at the right end -/
theorem IsConvexPartition.good_of_left (h : IsConvexPartition P unitSquare) {i : ι} (hi : aspect (P i) ≤ gammaStar)
    {a x k : ℝ} (ha : a ∈ bot (P i)) (hx : x ∈ bot (P i)) (hax : a < x) (hks : kStar ≤ k)
    (hk : ∀ p ∈ P i, k * p.im ≤ p.re - a) : ∃ w, x ≤ w ∧ Good P i w := by
  obtain ⟨w, l, v, hw, hv, hv0, hvl, hall⟩ := h.right_end i hx
  have hxw : x ≤ w := hw.2 hx
  refine ⟨w, hxw, a, hax.trans_le hxw, ha, hw, l, v, ?_, hv, hv0, hvl⟩
  by_contra hcon
  have hlk : l ≤ k := by linarith [not_le.1 hcon]
  linarith [side_piece (h.piece i) (h.up i) ha hw.1 hk hall hlk hks]

/-- one step of the walk along the bottom side -/
theorem IsConvexPartition.step [Finite ι] (h : IsConvexPartition P unitSquare)
    (hle : ∀ i, aspect (P i) ≤ gammaStar) {i : ι} {w : ℝ} (hg : Good P i w) : ∃ j w', w < w' ∧ Good P j w' := by
  obtain ⟨a, haw, ha, hw, l, v, hl, hv, hv0, hvl⟩ := hg
  have hsq := h.subset i hw.1
  have hw1 : w < 1 := by
    have h1 : w ≤ 1 := hsq.1.2
    rcases h1.lt_or_eq with h2 | h2
    · exact h2
    · have h3 : v.re ≤ 1 := (h.subset i hv).1.2
      have h4 := mul_pos (kStar_pos.trans_le hl) hv0
      linarith
  have hw0 : 0 ≤ w := hsq.1.1
  obtain ⟨j, x, hwx, hj, hjx⟩ := h.cover_right hw0 hw1
  have hij : i ≠ j := by
    rintro rfl
    linarith [hw.2 hjx]
  have hd := h.disj hij
  obtain ⟨k, v', hv', hv0', hvk, hall⟩ := (h.piece j).exists_end_slope (h.up j) 1 w (fun p hp hp0 => by
    by_contra hcon
    have h1 : p.re < w := by linarith [not_le.1 hcon]
    have h2 : (⟨p.re, 0⟩ : ℂ) ∈ P j := by rw [← hp0]; exact hp
    exact no_overlap (h.piece i) (h.piece j) hd (h.up i) (h.up j) ha hw.1 h2 hj haw h1)
  have hlk : l ≤ k := slope_le (h.piece i) (h.piece j) hd ha haw hw.1 hj hjx hwx hv hv0 hvl hv' hv0' (by linarith)
  obtain ⟨w', h1, h2⟩ := h.good_of_left (hle j) hj hjx hwx (hl.trans hlk) (fun p hp => by linarith [hall p hp])
  exact ⟨j, w', hwx.trans_le h1, h2⟩

/-- the walk along the bottom side cannot start -/
theorem IsConvexPartition.not_good [Finite ι] (h : IsConvexPartition P unitSquare)
    (hle : ∀ i, aspect (P i) ≤ gammaStar) (i : ι) (w : ℝ) : ¬ Good P i w := by
  classical
  intro hg
  have hfin : {w | ∃ i, Good P i w}.Finite := by
    apply (Set.finite_range (fun i => sSup (bot (P i)))).subset
    rintro w ⟨i, _, _, _, hw, _⟩
    exact ⟨i, hw.csSup_eq⟩
  obtain ⟨m, ⟨j, hj⟩, hmax⟩ := Set.exists_max_image _ id hfin ⟨w, i, hg⟩
  obtain ⟨j', w', h1, h2⟩ := h.step hle hj
  have := hmax w' ⟨j', h2⟩
  simp only [id_eq] at this
  linarith

/-- the piece at the lower left corner on the bottom side -/
theorem IsConvexPartition.start [Finite ι] (h : IsConvexPartition P unitSquare)
    (hle : ∀ i, aspect (P i) ≤ gammaStar) : ∃ i x k v w l, 0 < x ∧ (0:ℝ) ∈ bot (P i) ∧ x ∈ bot (P i) ∧
      v ∈ P i ∧ 0 < v.im ∧ v.re = k * v.im ∧ 0 ≤ k ∧ k < kStar ∧
      w ∈ bot (P i) ∧ l < kStar ∧ ∀ p ∈ P i, p.re - w ≤ l * p.im := by
  obtain ⟨i, x, hx, h0, h1⟩ := h.cover_right le_rfl one_pos
  obtain ⟨k, v, hv, hv0, hvk, hall⟩ := (h.piece i).exists_end_slope (h.up i) 1 0 (fun p hp _ => by
    have := (h.subset i hp).1.1
    linarith)
  have hvk' : v.re = k * v.im := by linarith
  have hk0 : 0 ≤ k := by
    by_contra hcon
    have h2 := mul_pos (neg_pos.2 (not_le.1 hcon)) hv0
    have h3 := (h.subset i hv).1.1
    linarith
  obtain ⟨w, l, v', hw, hv', hv0', hvl, hall'⟩ := h.right_end i h1
  refine ⟨i, x, k, v, w, l, hx, h0, h1, hv, hv0, hvk', hk0, ?_, hw.1, ?_, hall'⟩
  · by_contra hcon
    obtain ⟨w', _, h3⟩ := h.good_of_left (hle i) h0 h1 hx (not_lt.1 hcon) (fun p hp => by linarith [hall p hp])
    exact h.not_good hle i w' h3
  · by_contra hcon
    exact h.not_good hle i w ⟨0, hx.trans_le (hw.2 h1), h0, hw, l, v', not_lt.1 hcon, hv', hv0', hvl⟩

end

/-- **Theorem 1(i) of the paper.** Every convex partition of the unit square into finitely many pieces has a piece whose aspect
ratio is greater than `γ*`. -/
theorem lower_bound {ι : Type*} [Finite ι] {P : ι → Set ℂ} (h : IsConvexPartition P unitSquare) :
    ∃ i, gammaStar < aspect (P i) := by
  by_contra hcon
  push Not at hcon
  have h' := h.swap
  have hcon' : ∀ i, aspect (sw '' P i) ≤ gammaStar := fun i => by rw [aspect_image]; exact hcon i
  obtain ⟨i, x, k, v, w, l, hx, h0, h1, hv, hv0, hvk, hk0, hks, hw, hls, hall⟩ := h.start hcon
  obtain ⟨j, y, k', v', w', l', hy, g0, g1, hv', hv0', hvk', hk0', hks', hw', hls', hall'⟩ := h'.start hcon'
  have hk1 : kStar < 1 := kStar_lt.trans (by norm_num)
  have g0' : (⟨0, 0⟩ : ℂ) ∈ P j := (sw_mem _ _).1 g0
  have g1' : (⟨0, y⟩ : ℂ) ∈ P j := (sw_mem _ _).1 g1
  have g2' : (⟨0, w'⟩ : ℂ) ∈ P j := (sw_mem _ _).1 hw'
  have g3 : (⟨v'.im, v'.re⟩ : ℂ) ∈ P j := (sw_mem _ _).1 hv'
  by_cases hij : i = j
  · subst hij
    have g4 : ∀ p ∈ P i, p.im - w' ≤ l' * p.re := fun p hp => hall' ⟨p.im, p.re⟩ ⟨p, hp, rfl⟩
    linarith [hcon i, corner_piece (h.piece i) (h.up i) (fun p hp => (h.subset i hp).1.1) hw g2' hall g4 hls hls']
  · rcases corner_slopes (h.piece i) (h.piece j) (h.disj hij) h0 h1 hx g0' g1' hy hv hv0 hvk g3 hv0' hvk' hk0 hk0'
      with h9 | h9 <;> linarith

/-- the same with the largest aspect ratio -/
theorem gammaStar_lt_iSup {ι : Type*} [Finite ι] {P : ι → Set ℂ} (h : IsConvexPartition P unitSquare) :
    gammaStar < ⨆ i, aspect (P i) := by
  obtain ⟨i, hi⟩ := lower_bound h
  exact hi.trans_le (le_ciSup (Set.finite_range fun i => aspect (P i)).bddAbove i)

end RoundLean
