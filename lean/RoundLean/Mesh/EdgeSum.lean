/-
The sum of the edges of the mesh.  Each oriented edge of the mesh is in one cell only (`mesh_matched`); the edges
whose reverse is also in the mesh cancel, and what remains is the sum over the edges on the walls (`sum_edges`).
-/
import RoundLean.Mesh.Finite

open Metric Set Filter Topology

namespace RoundLean.Assembly.Walls

/-! ### 1. sums over lists of edges -/

theorem sum_range_list {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) : ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

theorem bdry_map (V : Vx → ℂ) (L : List Vx) :
    bdry (L.map V).length (poly (L.map V)) = ((cyc L).map fun e => edge (V e.1) (V e.2)).sum := by
  have h : ∀ M : List ℂ, bdry M.length (poly M) = ((cyc M).map fun e => edge e.1 e.2).sum := by
    intro M
    unfold bdry
    rw [sum_range_list, cyc_eq M 0, List.map_map]; rfl
  rw [h, cyc_map, List.map_map]; rfl

theorem cyc_nodup {α : Type} {L : List α} (h : L.Nodup) : (cyc L).Nodup := by
  have e : (cyc L).map Prod.fst = L := by
    cases L with
    | nil => rfl
    | cons a t => exact List.map_fst_zip (by simp)
  exact List.Nodup.of_map Prod.fst (by rw [e]; exact h)

/-- the sum of the edges of a family of lists: the edges with a reverse cancel -/
theorem sum_edges {F : Finset (List Vx)} (hnd : ∀ L ∈ F, L.Nodup) (hu : ∀ L ∈ F, ∀ L' ∈ F, ∀ e, e ∈ cyc L → e ∈ cyc L' → L = L')
    {ι : Type*} {I : Finset ι} {e : ι → Vx × Vx} (he : InjOn e I) (h1 : ∀ x ∈ I, ∃ L ∈ F, e x ∈ cyc L)
    (h2 : ∀ x ∈ I, ∀ L ∈ F, (e x).swap ∉ cyc L) (h3 : ∀ L ∈ F, ∀ a ∈ cyc L, (∃ L' ∈ F, a.swap ∈ cyc L') ∨ ∃ x ∈ I, a = e x) (V : Vx → ℂ) :
    ∑ L ∈ F, bdry (L.map V).length (poly (L.map V)) = ∑ x ∈ I, edge (V (e x).1) (V (e x).2) := by
  classical
  set g : Vx × Vx → (ℂ × ℂ →₀ ℤ) := fun a => edge (V a.1) (V a.2) with hg
  set E : Finset (Vx × Vx) := F.biUnion fun L => (cyc L).toFinset with hE
  have mE : ∀ a, a ∈ E ↔ ∃ L ∈ F, a ∈ cyc L := fun a => by simp [hE]
  have s1 : ∑ L ∈ F, bdry (L.map V).length (poly (L.map V)) = ∑ a ∈ E, g a := by
    rw [hE, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun L hL => ?_
      rw [bdry_map, List.sum_toFinset _ (cyc_nodup (hnd L hL))]
    · intro L hL L' hL' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      exact hne (hu L hL L' hL' a (List.mem_toFinset.1 ha) (List.mem_toFinset.1 ha'))
  rw [s1, ← Finset.sum_filter_add_sum_filter_not E fun a => a.swap ∈ E]
  have s2 : ∑ a ∈ E with a.swap ∈ E, g a = 0 := by
    refine Finset.sum_involution (fun a _ => a.swap) (fun a _ => ?_) (fun a _ h0 h => ?_) (fun a ha => ?_) (fun a _ => Prod.swap_swap a)
    · show edge (V a.1) (V a.2) + edge (V a.2) (V a.1) = 0
      rw [edge_swap (V a.1)]; exact add_neg_cancel _
    · apply h0
      have h4 : a.2 = a.1 := congrArg Prod.fst h
      show edge (V a.1) (V a.2) = 0
      rw [h4]; unfold edge; exact sub_self _
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.2, by rw [Prod.swap_swap]; exact ha.1⟩
  have s3 : (E.filter fun a => a.swap ∉ E) = I.image e := by
    ext a
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h4, h5⟩
      obtain ⟨L, hL, ha⟩ := (mE a).1 h4
      rcases h3 L hL a ha with h6 | ⟨x, hx, rfl⟩
      · exact absurd ((mE _).2 h6) h5
      · exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(mE _).2 (h1 x hx), fun h => ?_⟩
      obtain ⟨L, hL, ha⟩ := (mE _).1 h
      exact h2 x hx L hL ha
  rw [s2, zero_add, s3, Finset.sum_image fun x hx x' hx' h => he hx hx' h]

/-- representatives up to rotation -/
theorem exists_reps {α : Type*} {S : Set (List α)} (hS : S.Finite) : ∃ F : Finset (List α), (∀ L ∈ F, L ∈ S) ∧ (∀ L ∈ S, ∃ L' ∈ F, L' ~r L) ∧
    ∀ L ∈ F, ∀ L' ∈ F, L ~r L' → L = L' := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨F, f1, f2, f3⟩ := ih
    by_cases h : ∃ L' ∈ F, L' ~r a
    · refine ⟨F, fun L hL => mem_insert_of_mem _ (f1 L hL), ?_, f3⟩
      rintro L (rfl | hL)
      · exact h
      · exact f2 L hL
    · refine ⟨insert a F, fun L hL => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.1 hL with rfl | hL
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (f1 L hL)
      · rintro L (rfl | hL)
        · exact ⟨L, Finset.mem_insert_self _ _, List.IsRotated.refl _⟩
        · obtain ⟨L', h1, h2⟩ := f2 L hL
          exact ⟨L', Finset.mem_insert_of_mem h1, h2⟩
      · intro L hL L' hL' hr
        rcases Finset.mem_insert.1 hL with e | m <;> rcases Finset.mem_insert.1 hL' with e' | m'
        · rw [e, e']
        · exact absurd ⟨L', m', by rw [← e]; exact hr.symm⟩ h
        · exact absurd ⟨L, m, by rw [← e']; exact hr⟩ h
        · exact f3 L m L' m' hr

/-! ### 2. the cells of the patterns have distinct vertices -/

theorem hexAt_nodup (q : ℂ) : (hexAt q).Nodup := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  unfold hexAt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, add_right_inj, Complex.mk.injEq, not_or, not_and, List.nodup_nil,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals first
    | (intro _ h; linarith)
    | (intro h; norm_num at h)

theorem pat_nodup {K : ℕ} {κ : Kind K} {T : List PV} (hT : T ∈ κ.pat) : T.Nodup := by
  rcases κ with _ | _ | j | l
  · obtain ⟨_, ⟨u, v, rfl⟩, rfl⟩ := hT
    exact (hexAt_nodup _).map Sum.inl_injective
  · obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hT
    refine List.Nodup.map Sum.inl_injective (List.Nodup.map (add_left_injective _) ?_)
    exact (SC.verts_nodup hc).map_on fun v hv w hw h => SV.pos_inj (SC.verts_ok hc hv) (SC.verts_ok hc hw) h
  · obtain ⟨c, hc, rfl⟩ := hT
    exact (CC.verts_nodup hc).map_on fun v hv w hw h => cornerPV_inj (verts_ok hc v hv) (verts_ok hc w hw) h
  · obtain ⟨c, hc, rfl⟩ := hT
    refine List.Nodup.map Sum.inl_injective ?_
    by_cases h : c = .apex
    · subst h
      exact List.Nodup.map (fun v w h => NV.pos_inj h) (by simp [NC.verts]; decide)
    · obtain ⟨s, q, -, hre, e⟩ := patFacts.cone_all c hc h
      rw [e]
      refine (hexAt_nodup q).map_on fun z hz w hw h => pow67_inj (hre z hz) (hre w hw) ?_
      exact mul_left_cancel₀ (norm_pos_iff.1 (by rw [norm_e7]; exact one_pos)) h

/-! ### 3. the edges of the mesh, seen in the charts -/

variable {K : ℕ} {p : Par K} {A : Atlas p} {δ : ℝ} {y : Fin A.num → ℂ}

/-- the vertex is in three quarters of the ball (a tabulated vertex always is) -/
def In (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) (i : Fin A.num) (a : PV) : Prop :=
  ∀ z, a = .inl z → ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i

/-- a cell with a vertex off the walls, in three quarters of the ball, is a cell of the mesh -/
theorem offwall_mesh (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {i : Fin A.num} {T : List PV} (hT : T ∈ (A.ch i).kind.pat) {c : PV}
    (hc : c ∈ T) (hcn : In A δ y i c) (hco : (A.ch i).kind.OffWall c) :
    ∃ L ∈ meshCells A δ y, L ~r T.map ((A.ch i).place δ (y i)) := by
  have hδ := hG.pos
  rcases c with z | v
  · have hzM : z ∈ (A.ch i).kind.M := hco
    have hzn := hcn z rfl
    have hrp := A.rad_pos i
    have h1 := put_open hδ (hA i).1 hzM
    have h2 := (A.ch i).norm_lt_iff (subset_closure h1) (by linarith [A.rad_le i])
    obtain ⟨i', t', ⟨ht'1, ht'2⟩, ht'3⟩ := mem_iUnion.1 (A.cover (mem_closedBall_zero_iff.2 h2.1))
    have ht'2 := mem_ball_zero_iff.1 ht'2
    have hr'p := A.rad_pos i'
    obtain ⟨T₃, hT₃, ⟨z₃, h3, h4⟩, h5⟩ := transfer hG hA hT hc hzn ht'1 (by linarith) ht'3.symm
    have h6 : t' ∈ (A.ch i').kind.M := by
      rw [← ((A.ch i').norm_lt_iff ht'1 (by linarith [A.rad_le i'])).2, ht'3]; exact h2.2.2 h1
    exact ⟨_, ⟨i', T₃, hT₃, Or.inr ⟨z₃, h3, by rw [h4]; exact h6, by rw [h4]; exact ht'2⟩, rfl⟩, h5.symm⟩
  · exact ⟨_, ⟨i, T, hT, Or.inl ⟨v, hc⟩, rfl⟩, List.IsRotated.refl _⟩

/-- an edge of the mesh is an edge of a pattern in a chart; it is on a wall, or its reverse is in the mesh -/
theorem mesh_edge (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {L : List Vx} (hL : L ∈ meshCells A δ y) {u w : Vx}
    (huw : (u, w) ∈ cyc L) : ∃ i, ∃ T ∈ (A.ch i).kind.pat, ∃ a b, (a, b) ∈ cyc T ∧ In A δ y i a ∧ In A δ y i b ∧
      u = (A.ch i).place δ (y i) a ∧ w = (A.ch i).place δ (y i) b ∧ ((A.ch i).kind.WallEdge a b ∨ ∃ L' ∈ meshCells A δ y, (w, u) ∈ cyc L') := by
  have hδ := hG.pos
  obtain ⟨i, T, hT, ht, rfl⟩ := hL
  rw [cyc_map] at huw
  obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.1 huw
  obtain ⟨ha, hb⟩ := mem_of_cyc hab
  have hin := inside_of_touch hδ (hA i).1 (hG.scale i) (A.rad_pos i) hT ht
  have han : In A δ y i a := by rintro z rfl; exact hin z ha
  have hbn : In A δ y i b := by rintro z rfl; exact hin z hb
  refine ⟨i, T, hT, a, b, hab, han, hbn, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm, ?_⟩
  rcases (patMatched K (A.ch i).kind T hT a b hab).2 with ⟨hW, -⟩ | ⟨hW, T', hT', -, hba, -⟩
  · exact Or.inl hW
  · right
    obtain ⟨hb', ha'⟩ := mem_of_cyc hba
    obtain ⟨L', hL', hr'⟩ : ∃ L' ∈ meshCells A δ y, L' ~r T'.map ((A.ch i).place δ (y i)) := by
      rcases edgeOffWall K (A.ch i).kind T hT a b hab hW with h | h
      · exact offwall_mesh hG hA hT' ha' han h
      · exact offwall_mesh hG hA hT' hb' hbn h
    refine ⟨L', hL', (cyc_isRotated hr').mem_iff.2 ?_⟩
    rw [cyc_map]
    exact List.mem_map.2 ⟨_, hba, Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩

/-- the reverse of an edge on a wall is not in the mesh -/
theorem wall_no_reverse (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {i : Fin A.num} {T : List PV} (hT : T ∈ (A.ch i).kind.pat)
    {a b : PV} (hab : (a, b) ∈ cyc T) (han : In A δ y i a) (hW : (A.ch i).kind.WallEdge a b) :
    ∀ L ∈ meshCells A δ y, ((A.ch i).place δ (y i) b, (A.ch i).place δ (y i) a) ∉ cyc L := by
  intro L hL h
  have hδ := hG.pos
  obtain ⟨ha, hb⟩ := mem_of_cyc hab
  obtain ⟨T', hT', ha', h1⟩ := cell_view hG hA hT ha han hL (mem_of_cyc h).2
  have h2 := (cyc_isRotated h1).mem_iff.1 h
  rw [cyc_map] at h2
  obtain ⟨⟨b', a'⟩, h3, h4⟩ := List.mem_map.1 h2
  obtain ⟨m1, m2⟩ := mem_of_cyc h3
  have i1 := inside_of_vertex hδ (hA i).1 (hG.scale i) (A.rad_pos i) hT ha han
  have i2 := inside_of_vertex hδ (hA i).1 (hG.scale i) (A.rad_pos i) hT' ha' han
  obtain rfl := place_inj hδ (hA i).1 (A.rad_le i) hT' hT i2 i1 m1 hb (congrArg Prod.fst h4)
  obtain rfl := place_inj hδ (hA i).1 (A.rad_le i) hT' hT i2 i1 m2 ha (congrArg Prod.snd h4)
  rcases (patMatched K (A.ch i).kind T hT _ _ hab).2 with ⟨-, hno⟩ | ⟨hW', -⟩
  · exact hno T' hT' h3
  · exact hW' hW

/-- the cells of the mesh have distinct vertices -/
theorem mesh_nodup (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {L : List Vx} (hL : L ∈ meshCells A δ y) : L.Nodup := by
  have hδ := hG.pos
  obtain ⟨i, T, hT, ht, rfl⟩ := hL
  have hin := inside_of_touch hδ (hA i).1 (hG.scale i) (A.rad_pos i) hT ht
  have hin1 : (A.ch i).Inside δ (y i) (A.rad i) T := fun z hz => (hin z hz).trans (by linarith [A.rad_pos i])
  exact (pat_nodup hT).map_on fun a ha b hb h => place_inj hδ (hA i).1 (A.rad_le i) hT hT hin1 hin1 ha hb h

/-- **the finite mesh**, with the sum of its edges, as soon as the edges on the walls are listed: `e x`, `x ∈ I` -/
theorem mesh_sum (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {ι : Type*} {I : Finset ι} {e : ι → Vx × Vx} (he : InjOn e I)
    (h1 : ∀ x ∈ I, ∃ i, ∃ T ∈ (A.ch i).kind.pat, ∃ a b c, (a, b) ∈ cyc T ∧ In A δ y i a ∧ (A.ch i).kind.WallEdge a b ∧
      e x = ((A.ch i).place δ (y i) a, (A.ch i).place δ (y i) b) ∧ c ∈ T ∧ In A δ y i c ∧ (A.ch i).kind.OffWall c)
    (h3 : ∀ i, ∀ T ∈ (A.ch i).kind.pat, ∀ a b, (a, b) ∈ cyc T → In A δ y i a → In A δ y i b → (A.ch i).kind.WallEdge a b →
      ∃ x ∈ I, e x = ((A.ch i).place δ (y i) a, (A.ch i).place δ (y i) b)) :
    ∃ F : Finset (List Vx), (∀ L ∈ F, ∃ i y', ∃ T ∈ (A.ch i).kind.pat, (A.ch i).kind.OffsetOk y' ∧ (A.ch i).Inside δ y' (A.rad i) T ∧
      L = T.map ((A.ch i).place δ y')) ∧
      ∀ V : Vx → ℂ, ∑ L ∈ F, bdry (L.map V).length (poly (L.map V)) = ∑ x ∈ I, edge (V (e x).1) (V (e x).2) := by
  have hδ := hG.pos
  obtain ⟨F, f1, f2, f3⟩ := exists_reps (mesh_finite A hδ y)
  have back : ∀ a, (∃ L ∈ meshCells A δ y, a ∈ cyc L) → ∃ L ∈ F, a ∈ cyc L := by
    rintro a ⟨L, hL, ha⟩
    obtain ⟨L', h4, h5⟩ := f2 L hL
    exact ⟨L', h4, (cyc_isRotated h5).mem_iff.2 ha⟩
  refine ⟨F, fun L hL => ?_, sum_edges (fun L hL => mesh_nodup hG hA (f1 L hL)) (fun L hL L' hL' a ha ha' => ?_) he (fun x hx => ?_)
    (fun x hx L hL h => ?_) fun L hL a ha => ?_⟩
  · obtain ⟨i, T, hT, ht, rfl⟩ := f1 L hL
    have hin := inside_of_touch hδ (hA i).1 (hG.scale i) (A.rad_pos i) hT ht
    exact ⟨i, y i, T, hT, (hA i).1, fun z hz => (hin z hz).trans (by linarith [A.rad_pos i]), rfl⟩
  · obtain ⟨u, w⟩ := a
    exact f3 L hL L' hL' ((mesh_matched hG hA (f1 L' hL') ha').1 L (f1 L hL) ha)
  · obtain ⟨i, T, hT, a, b, c, hab, han, hW, hx', hc, hcn, hco⟩ := h1 x hx
    obtain ⟨L, hL, hr⟩ := offwall_mesh hG hA hT hc hcn hco
    refine back _ ⟨L, hL, (cyc_isRotated hr).mem_iff.2 ?_⟩
    rw [cyc_map, hx']; exact List.mem_map.2 ⟨_, hab, rfl⟩
  · obtain ⟨i, T, hT, a, b, c, hab, han, hW, hx', -⟩ := h1 x hx
    rw [hx'] at h
    exact wall_no_reverse hG hA hT hab han hW L (f1 L hL) h
  · obtain ⟨u, w⟩ := a
    obtain ⟨i, T, hT, a, b, hab, han, hbn, rfl, rfl, h4⟩ := mesh_edge hG hA (f1 L hL) ha
    rcases h4 with h4 | h4
    · obtain ⟨x, hx, h5⟩ := h3 i T hT a b hab han hbn h4
      exact Or.inr ⟨x, hx, h5.symm⟩
    · exact Or.inl (back _ h4)

end RoundLean.Assembly.Walls
