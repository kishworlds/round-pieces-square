/-
Finitely many charts cover the closed disk (`AtlasStmt`), and the transition between a flat chart and a cone chart (`ConeTransitionStmt`).
-/
import RoundLean.FlatSurface.ChartExists
import RoundLean.FlatSurface.ConeChart

open Metric Set Filter Topology

namespace RoundLean.Assembly

variable {K : ℕ}

/-! ### the transition to a cone chart -/

/-- **the transition between a flat chart and a cone chart** -/
theorem coneTransitionStmt : ConeTransitionStmt := by
  intro K p δ _ hL c c' y l hk hk' hA hA' z hz w h1 h2 h3 e
  have hδ := hL.pos
  obtain ⟨-, hA'⟩ := hA'
  obtain ⟨-, hA⟩ := hA
  have hS := c'.spec
  rw [hk'] at hA' hS
  obtain ⟨d1, d2, -, -, d5⟩ := hS
  rcases hk with hk | hk
  · rw [hk] at hA hz ⊢
    have hA : PlaneChart (diskR (sextic p)) (lattSet δ p) δ y c.rad (c.al y) := hA
    have hM : ModelChart (diskR (sextic p)) univ (ball y c.rad) (c.al y) := by
      refine ⟨isOpen_univ, convex_univ, isOpen_ball, convex_ball _ _, hA.flat.diff.continuousOn.mono inter_subset_right,
        hA.flat.diff.mono inter_subset_right, fun z hz => hA.flat.flat z hz.2, fun z hz => hA.inner z hz.2, fun z hz => ?_⟩
      rw [frontier_univ] at hz; exact absurd hz.1 (notMem_empty z)
    exact cone_transition hδ hM (fun z hz => hA.latt z hz.2) c'.rad_pos d1 d2 d5 hA' hz h1 h2 h3 e
  · rw [hk] at hA hz ⊢
    have hA : HalfChart (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ y c.rad (c.al y) := hA
    exact cone_transition hδ hA.toModelChart (fun z hz => hA.latt z hz.2 hz.1) c'.rad_pos d1 d2 d5 hA' hz h1 h2 h3 e

/-! ### the finite atlas -/

/-- a chart is continuous at its centre -/
theorem LocalChart.cont_zero {p : Par K} (c : LocalChart p) : ContinuousWithinAt c.χ (closure c.kind.M) 0 := by
  have hball := ball_mem_nhds (0 : ℂ) c.rad_pos
  have key : ∀ M : Set ℂ, ModelChart (diskR (sextic p)) M (ball 0 c.rad) c.χ → (0 : ℂ) ∈ closure M → ContinuousWithinAt c.χ (closure M) 0 :=
    fun M h h0 => (h.cont 0 ⟨h0, mem_ball_self c.rad_pos⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hball)
  have h0 := c.kind.zero_mem
  have hs := c.spec
  revert h0 hs
  cases c.kind with
  | plane => exact fun h0 hs => key _ hs h0
  | half => exact fun h0 hs => key _ hs.1 h0
  | wedge i => exact fun h0 hs => key _ hs.1 h0
  | cone l => exact fun _ hs => (hs.1.differentiableAt hball).continuousAt.continuousWithinAt

/-- the corners and the cone points in the disk -/
noncomputable def tipSet (p : Par K) : Set ℂ := range (fun i => cay (p.1 i)) ∪ range fun l => cay (p.2.1 l)

theorem tipSet_finite (p : Par K) : (tipSet p).Finite := (finite_range _).union (finite_range _)

/-- the centre of a chart of the kind wedge is the corner -/
theorem LocalChart.wedge_center {p : Par K} (c : LocalChart p) {i : Fin (K + 6 + 1)} (h : c.kind = .wedge i) : c.χ 0 = cay (p.1 i) := by
  have hs := c.spec
  rw [h] at hs
  obtain ⟨-, j, -, hj⟩ := hs
  have h0 : (0 : ℂ) ∈ closure wedgeM := (Kind.wedge i : Kind K).zero_mem
  have := hj.self_of_nhdsWithin h0
  rw [this, Complex.zero_cpow (by exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≠ 0))]
  simp

theorem LocalChart.tip_center {p : Par K} (c : LocalChart p) (h : c.kind.IsTip) : c.χ 0 ∈ tipSet p := by
  cases hk : c.kind with
  | plane => rw [hk] at h; exact h.elim
  | half => rw [hk] at h; exact h.elim
  | wedge i => exact Or.inl ⟨i, (c.wedge_center hk).symm⟩
  | cone l =>
    have hs := c.spec
    rw [hk] at hs
    exact Or.inr ⟨l, hs.2.2.1.symm⟩

/-- a finite atlas; the radii can be prescribed -/
theorem atlasStmt : AtlasStmt := by
  intro K p hp r hr
  obtain ⟨U, hU, hUd⟩ := (tipSet_finite p).t2_separation
  -- for each point of the disk: a chart and a radius
  have h1 : ∀ q : ℂ, ∃ (c : LocalChart p) (ϱ : ℝ), 0 < ϱ ∧ ϱ ≤ c.rad ∧ ϱ ≤ r c ∧
      c.χ '' (closure c.kind.M ∩ ball 0 ϱ) ⊆ U (c.χ 0) ∧ (q ∈ closedBall (0 : ℂ) 1 → c.χ 0 = q) := by
    intro q
    obtain ⟨c, hc⟩ : ∃ c : LocalChart p, q ∈ closedBall (0 : ℂ) 1 → c.χ 0 = q := by
      by_cases hq : q ∈ closedBall (0 : ℂ) 1
      · obtain ⟨c, hc⟩ := chartStmt K p hp q hq; exact ⟨c, fun _ => hc⟩
      · obtain ⟨c, -⟩ := chartStmt K p hp 0 (by simp); exact ⟨c, fun h => absurd h hq⟩
    have h2 := c.cont_zero.eventually ((hU (c.χ 0)).2.mem_nhds (hU (c.χ 0)).1)
    obtain ⟨ϱ, hϱ, hB⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h2)
    refine ⟨c, min ϱ (min c.rad (r c)), lt_min hϱ (lt_min c.rad_pos (hr c)), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), ?_, hc⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hB z (ball_subset_ball (min_le_left _ _) hz.2) hz.1
  choose C ϱ h2 h3 h4 h5 h6 using h1
  obtain ⟨t, ht, hcov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_nhdsWithin_subcover
    (fun q => (C q).χ '' (closure (C q).kind.M ∩ ball 0 (ϱ q / 2))) fun q hq => by
      have := (C q).near (ϱ q / 2) (half_pos (h2 q)) ((half_le_self (h2 q).le).trans (h3 q))
      rwa [h6 q hq] at this
  let pt : Fin t.card → ℂ := fun i => (t.equivFin.symm i : ℂ)
  have hpt : ∀ i, pt i ∈ t := fun i => (t.equivFin.symm i).2
  have hcen : ∀ i, (C (pt i)).χ 0 = pt i := fun i => h6 _ (ht _ (hpt i))
  have hinj : ∀ i i', pt i = pt i' → i = i' := fun i i' h => t.equivFin.symm.injective (Subtype.ext h)
  refine ⟨⟨t.card, fun i => C (pt i), fun i => ϱ (pt i), fun i => h2 _, fun i => h3 _, ?_, ?_, ?_⟩, fun i => h4 _⟩
  · intro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcov hq)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    have : pt (t.equivFin ⟨x, hx⟩) = x := by simp [pt]
    simp only [this]; exact hqx
  · intro i i' h
    rw [hcen, hcen] at h
    exact hinj i i' h
  · intro i i' hne hi hi'
    have h7 := (C (pt i)).tip_center hi
    have h8 := (C (pt i')).tip_center hi'
    refine (hUd h7 h8 fun h => hne ?_).mono (h5 _) (h5 _)
    rw [hcen, hcen] at h
    exact hinj i i' h

end RoundLean.Assembly
