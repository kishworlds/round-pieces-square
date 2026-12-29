/-
Each edge of the mesh, also on the walls, is in one cell only, and its reverse is in exactly one other cell, or in none if it is a
boundary edge.  Cells are counted up to the place where the list begins.
-/
import RoundLean.Mesh.CommonCells

open Metric Set Filter Topology

namespace RoundLean.Assembly

variable {K : ℕ} {p : Par K}

/-- inside points of the chart are inside points of the disk, points of the walls are on the circle -/
theorem LocalChart.norm_lt_iff (c : LocalChart p) {t : ℂ} (ht : t ∈ closure c.kind.M) (hr : ‖t‖ < c.rad) :
    ‖c.χ t‖ ≤ 1 ∧ (‖c.χ t‖ < 1 ↔ t ∈ c.kind.M) := by
  have key : ∀ {M : Set ℂ} {rad : ℝ} {χ : ℂ → ℂ}, ModelChart (diskR (sextic p)) M (ball 0 rad) χ → t ∈ closure M → ‖t‖ < rad →
      ‖χ t‖ ≤ 1 ∧ (‖χ t‖ < 1 ↔ t ∈ M) := by
    intro M rad χ h ht hr
    have hb : t ∈ ball (0:ℂ) rad := mem_ball_zero_iff.2 hr
    by_cases hM : t ∈ M
    · have := h.inner t ⟨hM, hb⟩; exact ⟨this.le, fun _ => hM, fun _ => this⟩
    · have := h.wall t ⟨⟨ht, by rwa [h.openM.interior_eq]⟩, hb⟩
      exact ⟨this.le, fun h1 => absurd h1 (by rw [this]; exact lt_irrefl _), fun h1 => absurd h1 hM⟩
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · exact key (show ModelChart _ univ (ball 0 rad) χ from spec) ht hr
  · exact key spec.1 ht hr
  · exact key spec.1 ht hr
  · have h1 : ‖χ t‖ < 1 := mem_ball_zero_iff.1 (spec.2.1 (mem_ball_zero_iff.2 hr))
    exact ⟨h1.le, fun _ => mem_univ t, fun _ => h1⟩

theorem put_open {c : LocalChart p} {δ : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) {z : ℂ} (hz : z ∈ c.kind.M) :
    c.put δ y z ∈ c.kind.M := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · exact mem_univ _
  · have hy : y.im = 0 := hy
    show 0 < ((δ:ℂ) * z - y).im
    rw [Complex.sub_im, hy, sub_zero, Complex.im_ofReal_mul]; exact mul_pos hδ hz
  · have hy : y = 0 := hy
    subst hy
    show (δ:ℂ) * z - 0 ∈ wedgeM
    rw [sub_zero]
    obtain ⟨h1, h2⟩ := hz
    refine ⟨by rw [Complex.im_ofReal_mul]; exact mul_pos hδ h1, ?_⟩
    rw [mir120_im] at h2 ⊢
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have : (√3 * (δ * z.re) + δ * z.im) / 2 = δ * ((√3 * z.re + z.im) / 2) := by ring
    rw [this]; exact mul_pos hδ h2
  · exact mem_univ _

/-- a cell with a vertex in three quarters of the ball, or with a tabulated vertex, is inside the ball -/
theorem inside_of_vertex {c : LocalChart p} {δ r : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) (hs : c.kind.scale δ * 12 ≤ r / 4)
    (hr : 0 < r) {T : List PV} (hT : T ∈ c.kind.pat) {a : PV} (ha : a ∈ T) (ht : ∀ z, a = .inl z → ‖c.put δ y z‖ < 3 / 4 * r) :
    c.Inside δ y r T := by
  intro z hz
  have hsp := scale_pos c.kind hδ
  obtain ⟨h1, h2⟩ := cell_near hT hz
  have hn : ∀ z : ℂ, ‖(c.kind.scale δ : ℂ) * z‖ = c.kind.scale δ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le]
  rcases a with z' | v
  · have hz'r := ht z' rfl
    rcases h1 z' ha with h3 | ⟨h3, h4⟩
    · have e : c.put δ y z = (c.kind.scale δ : ℂ) * (z - z') + c.put δ y z' := by unfold LocalChart.put; ring
      rw [e]
      have h5 := norm_add_le ((c.kind.scale δ : ℂ) * (z - z')) (c.put δ y z')
      rw [hn] at h5
      nlinarith [mul_le_mul_of_nonneg_left h3 hsp.le]
    · unfold LocalChart.put at hz'r ⊢
      rw [offset_tip h3 hy, sub_zero, hn] at hz'r ⊢
      rcases h4 with h4 | h4 <;> nlinarith [mul_le_mul_of_nonneg_left h4 hsp.le]
  · obtain ⟨h3, h4⟩ := h2 ⟨v, ha⟩
    unfold LocalChart.put
    rw [offset_tip h3 hy, sub_zero, hn]
    nlinarith [mul_le_mul_of_nonneg_left h4 hsp.le]

/-- different vertices of the pattern inside the ball are different vertices of the mesh -/
theorem place_inj {c : LocalChart p} {δ r : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) (hr : r ≤ c.rad) {T T' : List PV}
    (hT : T ∈ c.kind.pat) (hT' : T' ∈ c.kind.pat) (hi : c.Inside δ y r T) (hi' : c.Inside δ y r T') {a b : PV} (ha : a ∈ T) (hb : b ∈ T')
    (h : c.place δ y a = c.place δ y b) : a = b := by
  rcases a with z | v <;> rcases b with z' | v'
  · have h1 : c.χ (c.put δ y z) = c.χ (c.put δ y z') := Sum.inl_injective h
    have h2 := c.inj ⟨put_mem hδ hy hT ha, mem_ball_zero_iff.2 ((hi z ha).trans_le hr)⟩
      ⟨put_mem hδ hy hT' hb, mem_ball_zero_iff.2 ((hi' z' hb).trans_le hr)⟩ h1
    have h3 : (c.kind.scale δ : ℂ) * z = c.kind.scale δ * z' := sub_left_injective h2
    rw [mul_left_cancel₀ (by exact_mod_cast (scale_pos c.kind hδ).ne') h3]
  · exact absurd h (by simp [LocalChart.place])
  · exact absurd h (by simp [LocalChart.place])
  · have h1 : (c.kind.cornerNo, v) = (c.kind.cornerNo, v') := Sum.inr_injective h
    rw [(Prod.mk.inj h1).2]

theorem inr_wedge {κ : Kind K} {T : List PV} (hT : T ∈ κ.pat) {v : CV} (hv : .inr v ∈ T) : ∃ j, κ = .wedge j := by
  rcases κ with _ | _ | j | l
  · obtain ⟨L, -, rfl⟩ := hT; obtain ⟨_, -, h⟩ := List.mem_map.1 hv; cases h
  · obtain ⟨L, -, rfl⟩ := hT; obtain ⟨_, -, h⟩ := List.mem_map.1 hv; cases h
  · exact ⟨j, rfl⟩
  · obtain ⟨c, -, rfl⟩ := hT; obtain ⟨_, -, h⟩ := List.mem_map.1 hv; cases h

variable {A : Atlas p} {δ : ℝ} {y : Fin A.num → ℂ}

/-- each cell of the mesh with a vertex `a` of a chart is a cell of the pattern of this chart, with the vertex `a` -/
theorem cell_view (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {i : Fin A.num} {T : List PV} (hT : T ∈ (A.ch i).kind.pat)
    {a : PV} (ha : a ∈ T) (han : ∀ z, a = .inl z → ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i) {L : List Vx} (hL : L ∈ meshCells A δ y)
    (haL : (A.ch i).place δ (y i) a ∈ L) : ∃ T' ∈ (A.ch i).kind.pat, a ∈ T' ∧ L ~r T'.map ((A.ch i).place δ (y i)) := by
  have hδ := hG.pos
  obtain ⟨i', T₁, hT₁, ht, rfl⟩ := hL
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 haL
  rcases a with z | v <;> rcases b with z' | v'
  · have e : (A.ch i').χ ((A.ch i').put δ (y i') z') = (A.ch i).χ ((A.ch i).put δ (y i) z) := Sum.inl_injective hba
    obtain ⟨T', hT', ⟨z'', h1, h2⟩, h3⟩ := transfer hG hA hT₁ hb
      (inside_of_touch hδ (hA i').1 (hG.scale i') (A.rad_pos i') hT₁ ht z' hb) (put_mem hδ (hA i).1 hT ha) (han z rfl) e
    have h4 : ((A.ch i).kind.scale δ : ℂ) * z'' = (A.ch i).kind.scale δ * z := sub_left_injective h2
    rw [mul_left_cancel₀ (by exact_mod_cast (scale_pos _ hδ).ne') h4] at h1
    exact ⟨T', hT', h1, h3⟩
  · exact absurd hba (by simp [LocalChart.place])
  · exact absurd hba (by simp [LocalChart.place])
  · have h1 : ((A.ch i').kind.cornerNo, v') = ((A.ch i).kind.cornerNo, v) := Sum.inr_injective hba
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    obtain ⟨j, hj⟩ := inr_wedge hT ha
    obtain ⟨j', hj'⟩ := inr_wedge hT₁ hb
    rw [hj, hj'] at h2
    obtain rfl : j' = j := Fin.ext h2
    obtain rfl := A.center i' i (by rw [(A.ch i').center_corner hj', (A.ch i).center_corner hj])
    exact ⟨T₁, hT₁, hb, List.IsRotated.refl _⟩

/-- **the edges of the mesh are matched** -/
theorem mesh_matched (hG : Good A δ) (hA : ∀ i, Aligned δ (A.ch i) (y i)) {L : List Vx} (hL : L ∈ meshCells A δ y) {u w : Vx}
    (huw : (u, w) ∈ cyc L) :
    (∀ L' ∈ meshCells A δ y, (u, w) ∈ cyc L' → L' ~r L) ∧
    (((∃ i a b, (A.ch i).kind.WallEdge a b ∧ u = (A.ch i).place δ (y i) a ∧ w = (A.ch i).place δ (y i) b) ∧
        ∀ L' ∈ meshCells A δ y, (w, u) ∉ cyc L') ∨
      ∃ L' ∈ meshCells A δ y, (w, u) ∈ cyc L' ∧ ¬ L' ~r L ∧ ∀ L'' ∈ meshCells A δ y, (w, u) ∈ cyc L'' → L'' ~r L') := by
  have hδ := hG.pos
  obtain ⟨i, T, hT, ht, rfl⟩ := hL
  set g := (A.ch i).place δ (y i) with hg
  rw [cyc_map] at huw
  obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.1 huw
  obtain rfl : g a = u := congrArg Prod.fst e
  obtain rfl : g b = w := congrArg Prod.snd e
  obtain ⟨ha, hb⟩ := mem_of_cyc hab
  have hrp := A.rad_pos i
  have hin := inside_of_touch hδ (hA i).1 (hG.scale i) hrp hT ht
  have hin1 : (A.ch i).Inside δ (y i) (A.rad i) T := fun z hz => (hin z hz).trans (by linarith)
  have han : ∀ z, a = .inl z → ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i := by rintro z rfl; exact hin z ha
  have hbn : ∀ z, b = .inl z → ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i := by rintro z rfl; exact hin z hb
  -- edges between `a` and `b` in cells of the chart
  have ins : ∀ T' ∈ (A.ch i).kind.pat, a ∈ T' → (A.ch i).Inside δ (y i) (A.rad i) T' := fun T' hT' ha' =>
    inside_of_vertex hδ (hA i).1 (hG.scale i) hrp hT' ha' han
  have pull : ∀ T' ∈ (A.ch i).kind.pat, a ∈ T' → ∀ c ∈ T, ∀ d ∈ T, (g c, g d) ∈ cyc (T'.map g) → (c, d) ∈ cyc T' := by
    intro T' hT' ha' c hc d hd h
    rw [cyc_map] at h
    obtain ⟨⟨c', d'⟩, h1, h2⟩ := List.mem_map.1 h
    obtain ⟨m1, m2⟩ := mem_of_cyc h1
    obtain rfl := place_inj hδ (hA i).1 (A.rad_le i) hT' hT (ins T' hT' ha') hin1 m1 hc (congrArg Prod.fst h2)
    obtain rfl := place_inj hδ (hA i).1 (A.rad_le i) hT' hT (ins T' hT' ha') hin1 m2 hd (congrArg Prod.snd h2)
    exact h1
  obtain ⟨hu, hr⟩ := patMatched K (A.ch i).kind T hT a b hab
  constructor
  · intro L' hL' h
    obtain ⟨T', hT', ha', h1⟩ := cell_view hG hA hT ha han hL' (mem_of_cyc h).1
    have h2 := pull T' hT' ha' a ha b hb ((cyc_isRotated h1).mem_iff.1 h)
    rw [hu T' hT' h2] at h1; exact h1
  · rcases hr with ⟨hW, hno⟩ | ⟨hW, T', hT', hne, hba, hu'⟩
    · refine Or.inl ⟨⟨i, a, b, hW, rfl, rfl⟩, fun L' hL' h => ?_⟩
      obtain ⟨T', hT', ha', h1⟩ := cell_view hG hA hT ha han hL' (mem_of_cyc h).2
      exact hno T' hT' (pull T' hT' ha' b hb a ha ((cyc_isRotated h1).mem_iff.1 h))
    · right
      obtain ⟨hb', ha'⟩ := mem_of_cyc hba
      -- the partner in the pattern is a cell of the mesh
      obtain ⟨L', hL', hr'⟩ : ∃ L' ∈ meshCells A δ y, L' ~r T'.map g := by
        obtain ⟨c, hcT, hcT', hcn, hco⟩ : ∃ c, c ∈ T ∧ c ∈ T' ∧ (∀ z, c = .inl z → ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i) ∧
            (A.ch i).kind.OffWall c := by
          rcases edgeOffWall K (A.ch i).kind T hT a b hab hW with h | h
          · exact ⟨a, ha, ha', han, h⟩
          · exact ⟨b, hb, hb', hbn, h⟩
        rcases c with z | v
        · have hzM : z ∈ (A.ch i).kind.M := hco
          have hzn := hcn z rfl
          have h1 := put_open hδ (hA i).1 hzM
          have h2 := (A.ch i).norm_lt_iff (subset_closure h1) (by linarith [A.rad_le i])
          obtain ⟨i', t', ⟨ht'1, ht'2⟩, ht'3⟩ := mem_iUnion.1 (A.cover (mem_closedBall_zero_iff.2 h2.1))
          have ht'2 := mem_ball_zero_iff.1 ht'2
          have hr'p := A.rad_pos i'
          obtain ⟨T₃, hT₃, ⟨z₃, h3, h4⟩, h5⟩ := transfer hG hA hT' hcT' hzn ht'1 (by linarith) ht'3.symm
          have h6 : t' ∈ (A.ch i').kind.M := by
            rw [← ((A.ch i').norm_lt_iff ht'1 (by linarith [A.rad_le i'])).2, ht'3]; exact h2.2.2 h1
          exact ⟨_, ⟨i', T₃, hT₃, Or.inr ⟨z₃, h3, by rw [h4]; exact h6, by rw [h4]; exact ht'2⟩, rfl⟩, h5.symm⟩
        · exact ⟨_, ⟨i, T', hT', Or.inl ⟨v, hcT'⟩, rfl⟩, List.IsRotated.refl _⟩
      refine ⟨L', hL', ?_, ?_, ?_⟩
      · apply (cyc_isRotated hr').mem_iff.2
        rw [cyc_map]; exact List.mem_map.2 ⟨_, hba, rfl⟩
      · intro hsame
        apply hne
        refine hu T' hT' (pull T' hT' ha' a ha b hb ?_)
        apply (cyc_isRotated (hr'.symm.trans hsame)).mem_iff.2
        rw [cyc_map]; exact List.mem_map.2 ⟨_, hab, rfl⟩
      · intro L'' hL'' h
        obtain ⟨T₄, hT₄, ha₄, h1⟩ := cell_view hG hA hT ha han hL'' (mem_of_cyc h).2
        have h2 := pull T₄ hT₄ ha₄ b hb a ha ((cyc_isRotated h1).mem_iff.1 h)
        rw [hu' T₄ hT₄ h2] at h1
        exact h1.trans hr'.symm

/-- for all large odd `q`, the size `δ₀/q` is small enough for `mesh_matched` -/
theorem good_large {δ₀ : ℝ} (h0 : 0 < δ₀) (A : Atlas p) : ∃ q₀ : ℕ, ∀ q : ℕ, Odd q → q₀ ≤ q → Good A (δ₀ / q) :=
  exists_large h0 (eventually_good A)

end RoundLean.Assembly
