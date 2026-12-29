/-
Different charts of an atlas see the same cells (`MeshViewStmt` in `Assembly/Steps.lean`), and the matching of the edges of the mesh.
The main step (`Seen.eq`) also covers common vertices on the walls.  Main definition: `Seen`.
-/
import RoundLean.Mesh.PatternFacts
import RoundLean.Mesh.ChartKinds

open Metric Set Filter Topology

namespace RoundLean.Assembly

variable {K : ℕ} {p : Par K}

theorem wedge_closure : closure wedgeM = {z | 0 ≤ z.im ∧ 0 ≤ (mir120 z).im} := by
  apply closure_wedge_sub.antisymm
  rintro z ⟨h1, h2⟩
  have hc : Tendsto (fun t : ℝ => z + t * zeta) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t * zeta := by fun_prop
    have h3 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs : 0 < √3 := by positivity
  have h3 : (z + t * zeta).im = z.im + t * (√3 / 2) := by simp [zeta]
  have h4 : (z + t * zeta).re = z.re + t / 2 := by simp [zeta]; ring
  constructor
  · show 0 < (z + t * zeta).im
    rw [h3]; positivity
  · show 0 < (mir120 (z + t * zeta)).im
    rw [mir120_im] at h2 ⊢
    rw [h3, h4]
    have : (√3 * (z.re + t / 2) + (z.im + t * (√3 / 2))) / 2 = (√3 * z.re + z.im) / 2 + t * (√3 / 2) := by ring
    rw [this]; positivity

/-! ### the pieces at a point, seen by a chart -/

/-- the pieces of the pattern of the chart that have the vertex `t`, as lists of points of the surface -/
def Seen (c : LocalChart p) (δ : ℝ) (y t : ℂ) : Set (List ℂ) :=
  {ℓ | ∃ T ∈ c.kind.pat, (∃ z : ℂ, .inl z ∈ T ∧ c.put δ y z = t) ∧ (ℓ.map .inl : List Vx) ~r T.map (c.place δ y)}

/-- the point `t` of the chart is far enough from the rim and, at a corner or a cone point, from the centre -/
def Win (c : LocalChart p) (δ : ℝ) (t : ℂ) : Prop :=
  match c.kind with
  | .plane => ‖t‖ < c.rad - 30 * δ
  | .half => ‖t‖ < c.rad - 20 * δ
  | .wedge _ => ‖t‖ < c.rad - 30 * δ ∧ 100 * δ ≤ ‖t‖
  | .cone _ => 200 * δ ≤ ‖t‖ ^ (7 / 6 : ℝ) ∧ (‖t‖ ^ (7 / 6 : ℝ) + 40 * δ) ^ (6 / 7 : ℝ) < c.rad

theorem map_inl_iff {L : List ℂ} {ℓ : List ℂ} {f : ℂ → ℂ} {g : PV → Vx} (h : ∀ z, g (.inl z) = .inl (f z)) :
    (ℓ.map .inl : List Vx) ~r (L.map .inl).map g ↔ ℓ ~r L.map f := by
  have e : (L.map .inl).map g = (L.map f).map .inl := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun z _ => h z
  rw [e]
  exact ⟨isRotated_of_map Sum.inl_injective, fun h => h.map _⟩

/-- each chart sees the pieces at a point as a half-plane chart does -/
theorem Seen.view {c : LocalChart p} {δ : ℝ} {y t : ℂ} (hδ : 0 < δ) (hA : Aligned δ c y) (ht : t ∈ closure c.kind.M) (hw : Win c δ t) :
    HalfView (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ (c.χ t) (Seen c δ y t) := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  obtain ⟨hy, hA⟩ := hA
  rcases kind with _ | _ | j | l
  · -- plane
    have hA : PlaneChart (diskR (sextic p)) (lattSet δ p) δ y rad fun z => χ (z - y) := hA
    have hw : ‖t‖ < rad - 30 * δ := hw
    have hsub : ball (0:ℂ) rad ⊆ closure (univ : Set ℂ) ∩ ball 0 rad := fun z hz => ⟨subset_closure (mem_univ z), hz⟩
    have hinj : InjOn χ (ball 0 rad) := inj.mono hsub
    have V := plane_view (feetSet δ p) hδ hA (fun z hz w hw h => by
      have hs : ∀ z ∈ ball y rad, z - y ∈ ball 0 rad := fun z hz => by
        rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hz
      exact sub_left_injective (hinj (hs z hz) (hs w hw) h)) (t := t + y) (by rw [mem_ball_iff_norm, add_sub_cancel_right]; exact hw)
    simp only [add_sub_cancel_right] at V
    convert V using 1
    ext ℓ; constructor
    · rintro ⟨_, ⟨L, hL, rfl⟩, ⟨z, hz, hzt⟩, hr⟩
      obtain ⟨z', hz', e⟩ := List.mem_map.1 hz
      cases e
      have hzt : (δ:ℂ) * z - y = t := hzt
      exact ⟨L, hL, ⟨z, hz', by rw [← hzt]; ring⟩, (map_inl_iff fun z => rfl).1 hr⟩
    · rintro ⟨L, hL, ⟨u, hu, hut⟩, hr⟩
      exact ⟨_, ⟨L, hL, rfl⟩, ⟨u, List.mem_map_of_mem hu, by show (δ:ℂ) * u - y = t; rw [hut]; ring⟩,
        (map_inl_iff fun z => rfl).2 hr⟩
  · -- half-plane
    have hA : HalfChart (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ y rad fun z => χ (z - y) := hA
    have hw : ‖t‖ < rad - 20 * δ := hw
    have hy : y.im = 0 := hy
    have ht : t ∈ closure upH := ht
    have hinj : InjOn χ (closure upH ∩ ball 0 rad) := inj
    refine ⟨y, rad, fun z => χ (z - y), t + y, hA, fun z hz w hw h => ?_, ?_, ?_, by simp, ?_⟩
    · have hs : ∀ z ∈ closure upH ∩ ball y rad, z - y ∈ closure upH ∩ ball 0 rad := fun z hz => by
        rw [closure_upH] at hz ⊢
        refine ⟨?_, by rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hz.2⟩
        show 0 ≤ (z - y).im
        rw [Complex.sub_im, hy, sub_zero]; exact hz.1
      exact sub_left_injective (hinj (hs z hz) (hs w hw) h)
    · rw [mem_ball_iff_norm, add_sub_cancel_right]; exact hw
    · rw [closure_upH] at ht
      rw [Complex.add_im, hy, add_zero]; exact ht
    · ext ℓ; constructor
      · rintro ⟨_, ⟨L, hL, rfl⟩, ⟨z, hz, hzt⟩, hr⟩
        obtain ⟨z', hz', e⟩ := List.mem_map.1 hz
        cases e
        have hzt : (δ:ℂ) * z - y = t := hzt
        exact ⟨L, hL, ⟨z, hz', by rw [← hzt]; ring⟩, (map_inl_iff fun z => rfl).1 hr⟩
      · rintro ⟨L, hL, ⟨u, hu, hut⟩, hr⟩
        exact ⟨_, ⟨L, hL, rfl⟩, ⟨u, List.mem_map_of_mem hu, by show (δ:ℂ) * u - y = t; rw [hut]; ring⟩,
          (map_inl_iff fun z => rfl).2 hr⟩
  · -- wedge
    have hy : y = 0 := hy
    subst hy
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hw1, hw2⟩ : ‖t‖ < rad - 30 * δ ∧ 100 * δ ≤ ‖t‖ := hw
    have V := wedge_view (Λ := lattSet δ p) (Φ := feetSet δ p) hδ (show ModelChart (diskR (sextic p)) wedge (ball 0 rad) χ from spec.1)
      inj hA1 hA2 ht hw1 hw2
    convert V using 1
    have h100 : ∀ z : ℂ, (δ:ℂ) * z = t → 100 ≤ ‖z‖ := by
      intro z hz
      rw [← hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at hw2; nlinarith
    ext ℓ; constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, ⟨z, hz, hzt⟩, hr⟩
      have hzt : (δ:ℂ) * z = t := by rw [← hzt]; show _ = (δ:ℂ) * z - 0; rw [sub_zero]
      obtain ⟨v, hv, hvz⟩ := List.mem_map.1 hz
      obtain ⟨hvt, hvf⟩ := cornerPV_inl.1 hvz
      have hnt : ∀ w ∈ c.verts, ¬ w.Tabulated := by
        intro w hw hwt
        have h1 := RoundLean.wedge_tab hc ⟨w, hw, hwt⟩ v hv hvt
        rw [hvf] at h1; linarith [h100 z hzt]
      rw [flat_list hnt] at hz hr
      obtain ⟨z', hz', e⟩ := List.mem_map.1 hz
      cases e
      exact ⟨_, ⟨c, hc, hnt, List.IsRotated.refl _⟩, ⟨z, hz', hzt⟩,
        (map_inl_iff (f := fun p => χ (δ * p)) fun z => by show (Sum.inl (χ ((δ:ℂ) * z - 0)) : Vx) = _; rw [sub_zero]).1 hr⟩
    · rintro ⟨T, ⟨c, hc, hnt, hT⟩, ⟨u, hu, hut⟩, hr⟩
      refine ⟨_, ⟨c, hc, rfl⟩, ⟨u, ?_, by show (δ:ℂ) * u - 0 = t; rw [sub_zero, hut]⟩, ?_⟩
      · rw [flat_list hnt]; exact List.mem_map_of_mem (hT.mem_iff.1 hu)
      · rw [flat_list hnt]
        exact (map_inl_iff (f := fun p => χ (δ * p)) fun z => by
          show (Sum.inl (χ ((δ:ℂ) * z - 0)) : Vx) = _; rw [sub_zero]).2 (hr.trans (hT.map _))
  · -- cone
    have hy : y = 0 := hy
    subst hy
    have s1 := spec.1
    have s2 := spec.2.1
    have s5 := spec.2.2.2.2
    have hsub : ball (0:ℂ) rad ⊆ closure (univ : Set ℂ) ∩ ball 0 rad := fun z hz => ⟨subset_closure (mem_univ z), hz⟩
    obtain ⟨hw1, hw2⟩ : 200 * δ ≤ ‖t‖ ^ (7 / 6 : ℝ) ∧ (‖t‖ ^ (7 / 6 : ℝ) + 40 * δ) ^ (6 / 7 : ℝ) < rad := hw
    have hC : ConeChart (diskR (sextic p)) (lattSet δ p) δ rad χ :=
      ⟨s1, s2, s5, inj.mono hsub, hA⟩
    have V := hC.view (feetSet δ p) hδ hw1 hw2
    convert V using 1
    ext ℓ; constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, ⟨z, hz, hzt⟩, hr⟩
      obtain ⟨z', hz', e⟩ := List.mem_map.1 hz
      cases e
      refine ⟨c, hc, ⟨z, hz', by rw [← hzt]; show _ = ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * z - 0; rw [sub_zero]⟩, ?_⟩
      exact (map_inl_iff (f := fun q => χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * q)) fun z => by
        show (Sum.inl (χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * z - 0)) : Vx) = _; rw [sub_zero]).1 hr
    · rintro ⟨c, hc, ⟨u, hu, hut⟩, hr⟩
      refine ⟨_, ⟨c, hc, rfl⟩, ⟨u, List.mem_map_of_mem hu, by show ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * u - 0 = t; rw [sub_zero, hut]⟩, ?_⟩
      exact (map_inl_iff (f := fun q => χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * q)) fun z => by
        show (Sum.inl (χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * z - 0)) : Vx) = _; rw [sub_zero]).2 hr

/-- **two charts see the same pieces at a common point** (also on a wall) -/
theorem Seen.eq {c c' : LocalChart p} {δ : ℝ} {y y' t t' : ℂ} (hδ : 0 < δ) (hA : Aligned δ c y) (hA' : Aligned δ c' y')
    (ht : t ∈ closure c.kind.M) (ht' : t' ∈ closure c'.kind.M) (hw : Win c δ t) (hw' : Win c' δ t') (e : c.χ t = c'.χ t') :
    Seen c δ y t = Seen c' δ y' t' := by
  have h := Seen.view hδ hA ht hw
  rw [e] at h
  exact h.unique hδ (Seen.view hδ hA' ht' hw')

/-- a piece with a vertex in the window has no tabulated vertex -/
theorem Seen.of_mem {c : LocalChart p} {δ : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) {T : List PV} (hT : T ∈ c.kind.pat) {z : ℂ}
    (hz : .inl z ∈ T) (hw : Win c δ (c.put δ y z)) : ∃ ℓ : List ℂ, (ℓ.map .inl : List Vx) = T.map (c.place δ y) ∧ ℓ ∈ Seen c δ y (c.put δ y z) := by
  suffices h : ∃ L : List ℂ, T = L.map .inl by
    obtain ⟨L, rfl⟩ := h
    have e : ((L.map fun z => c.χ (c.put δ y z)).map .inl : List Vx) = (L.map .inl).map (c.place δ y) := by
      rw [List.map_map, List.map_map]; rfl
    exact ⟨_, e, _, hT, ⟨z, hz, rfl⟩, by rw [e]⟩
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · obtain ⟨L, -, h⟩ := hT; exact ⟨L, h⟩
  · obtain ⟨L, -, h⟩ := hT; exact ⟨L, h⟩
  · obtain ⟨c, hc, rfl⟩ := hT
    have hy : y = 0 := hy
    subst hy
    obtain ⟨-, hw⟩ := hw
    have hw : 100 * δ ≤ ‖(δ:ℂ) * z - 0‖ := hw
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at hw
    obtain ⟨v, hv, hvz⟩ := List.mem_map.1 hz
    obtain ⟨hvt, hvf⟩ := cornerPV_inl.1 hvz
    refine ⟨_, flat_list fun w hw' hwt => ?_⟩
    have h1 := RoundLean.wedge_tab hc ⟨w, hw', hwt⟩ v hv hvt
    rw [hvf] at h1; nlinarith
  · obtain ⟨c, -, h⟩ := hT; exact ⟨_, h⟩

/-! ### the size of the cells -/

theorem scale_pos (κ : Kind K) {δ : ℝ} (hδ : 0 < δ) : 0 < κ.scale δ := by
  rcases κ with _ | _ | j | l
  exacts [hδ, hδ, hδ, Real.rpow_pos_of_pos hδ _]

theorem scale_tendsto (κ : Kind K) : Tendsto (fun δ => κ.scale δ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rcases κ with _ | _ | j | l
  · exact h1
  · exact h1
  · exact h1
  · have h2 : ContinuousAt (fun δ : ℝ => δ ^ (6 / 7 : ℝ)) 0 := Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
    have h3 := h2.tendsto
    rw [Real.zero_rpow (by norm_num)] at h3
    exact h3.comp h1

/-- the vertices of a cell of the wedge without tabulated vertices are at most 3 apart, or near the corner -/
theorem wcell_near {T : List ℂ} (h : WCell T) {z z' : ℂ} (hz : z ∈ T) (hz' : z' ∈ T) (h0 : 0 ≤ z.im ∧ 0 ≤ (mir120 z).im) :
    ‖z‖ ≤ ‖z'‖ + 3 ∨ ‖z‖ ≤ 12 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have tri : ‖z - z'‖ ≤ 3 → ‖z‖ ≤ ‖z'‖ + 3 := fun h => by
    have : ‖z‖ ≤ ‖z'‖ + ‖z - z'‖ := by simpa using norm_add_le z' (z - z')
    linarith
  by_cases h1 : 5 ≤ (mir120 z).im
  · obtain ⟨T', hT', hr⟩ := h.one hz h1
    exact Or.inl (tri (halfPat_diam hT' (hr.mem_iff.1 hz) (hr.mem_iff.1 hz')))
  · by_cases h2 : 5 ≤ z.im ∧ 10 < ‖z‖
    · obtain ⟨T', hT', hr⟩ := (WCell.two_iff hz h2.2 h2.1).1 h
      left; apply tri
      have h3 := halfPat_diam hT' (hr.mem_iff.1 (List.mem_map_of_mem hz)) (hr.mem_iff.1 (List.mem_map_of_mem hz'))
      have e : zeta * z + 1 - (zeta * z' + 1) = zeta * (z - z') := by ring
      rwa [e, norm_mul, sixth_norm zeta_primitive.pow_eq_one, one_mul] at h3
    · right
      by_cases h3 : 10 < ‖z‖
      · have h4 : z.im < 5 := by by_contra hcon; exact h2 ⟨not_lt.1 hcon, h3⟩
        push Not at h1
        obtain ⟨h5, h6⟩ := h0
        rw [mir120_im] at h1 h6
        have h7 := Complex.norm_le_abs_re_add_abs_im z
        have h8 : |z.re| ≤ 6 := by rw [abs_le]; constructor <;> nlinarith
        rw [abs_of_nonneg h5] at h7; linarith
      · linarith

theorem rpow67_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ (6 / 7 : ℝ) ≤ a ^ (6 / 7 : ℝ) + b ^ (6 / 7 : ℝ) := by
  have := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ (p := 6 / 7) (by norm_num) (by norm_num)
  exact_mod_cast this

/-- the vertices of a cell, in units of the pattern: at most 3 farther from the centre than another vertex, or within 12 -/
theorem cell_near {κ : Kind K} {T : List PV} (hT : T ∈ κ.pat) {z : ℂ} (hz : .inl z ∈ T) :
    (∀ z' : ℂ, .inl z' ∈ T → ‖z - z'‖ ≤ 3 ∨ (κ.IsTip ∧ (‖z‖ ≤ ‖z'‖ + 3 ∨ ‖z‖ ≤ 12))) ∧ ((∃ v, .inr v ∈ T) → κ.IsTip ∧ ‖z‖ ≤ 8) := by
  have inl : ∀ {L : List ℂ} {z : ℂ}, (.inl z : PV) ∈ L.map .inl → z ∈ L := fun h => by
    obtain ⟨z', h1, h2⟩ := List.mem_map.1 h; cases h2; exact h1
  have inr : ∀ {L : List ℂ} {v : CV}, (.inr v : PV) ∉ L.map .inl := fun h => by
    obtain ⟨z', h1, h2⟩ := List.mem_map.1 h; cases h2
  rcases κ with _ | _ | j | l
  · obtain ⟨_, ⟨u, v, rfl⟩, rfl⟩ := hT
    refine ⟨fun z' hz' => Or.inl ?_, fun ⟨v, hv⟩ => (inr hv).elim⟩
    have h1 := hexAt_near (inl hz)
    have h2 := hexAt_near (inl hz')
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (u + v * zeta) z'
    rw [norm_sub_rev (u + v * zeta : ℂ) z'] at h3; linarith
  · obtain ⟨L, hL, rfl⟩ := hT
    exact ⟨fun z' hz' => Or.inl (halfPat_diam hL (inl hz) (inl hz')), fun ⟨v, hv⟩ => (inr hv).elim⟩
  · obtain ⟨c, hc, rfl⟩ := hT
    obtain ⟨v, hv, hvz⟩ := List.mem_map.1 hz
    obtain ⟨hvt, hvf⟩ := cornerPV_inl.1 hvz
    constructor
    · intro z' hz'
      refine Or.inr ⟨trivial, ?_⟩
      by_cases ht : ∃ w ∈ c.verts, w.Tabulated
      · right; have := RoundLean.wedge_tab hc ht v hv hvt; rw [hvf] at this; linarith
      · push Not at ht
        rw [flat_list ht] at hz hz'
        have h0 := (flat_mem (verts_ok hc v hv) hvt).1
        rw [hvf] at h0
        exact wcell_near ⟨c, hc, ht, List.IsRotated.refl _⟩ (inl hz) (inl hz') h0
    · rintro ⟨w, hw⟩
      obtain ⟨w', hw', e⟩ := List.mem_map.1 hw
      have := RoundLean.wedge_tab hc ⟨w', hw', (cornerPV_inr.1 e).1⟩ v hv hvt
      rw [hvf] at this; exact ⟨trivial, this⟩
  · obtain ⟨c, hc, rfl⟩ := hT
    refine ⟨fun z' hz' => Or.inr ⟨trivial, ?_⟩, fun ⟨v, hv⟩ => (inr hv).elim⟩
    by_cases hap : c = .apex
    · subst hap; right; linarith [apex_norm (inl hz)]
    · left
      obtain ⟨s, u, v, -, -, -, h2⟩ := RoundLean.cone_all hc hap
      rw [h2] at hz hz'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (inl hz)
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 (inl hz')
      rw [norm_mul, norm_mul, norm_e7, one_mul, one_mul, norm_pow67, norm_pow67]
      have h3 : ‖x‖ ≤ ‖x'‖ + 2 := by
        have h1 := hexAt_near hx
        have h2 := hexAt_near hx'
        have h3 := norm_sub_le_norm_sub_add_norm_sub x (u + v * zeta) x'
        rw [norm_sub_rev (u + v * zeta : ℂ) x'] at h3
        have : ‖x‖ ≤ ‖x'‖ + ‖x - x'‖ := by simpa using norm_add_le x' (x - x')
        linarith
      have h4 := Real.rpow_le_rpow (norm_nonneg x) h3 (by norm_num : (0:ℝ) ≤ 6 / 7)
      have h5 := rpow67_add (norm_nonneg x') (by norm_num : (0:ℝ) ≤ 2)
      have h6 : (2:ℝ) ^ (6 / 7 : ℝ) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith

/-- positions of the pattern are in the closed model -/
theorem put_mem {c : LocalChart p} {δ : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) {T : List PV} (hT : T ∈ c.kind.pat) {z : ℂ}
    (hz : .inl z ∈ T) : c.put δ y z ∈ closure c.kind.M := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · exact subset_closure (mem_univ _)
  · obtain ⟨L, hL, rfl⟩ := hT
    obtain ⟨z', h1, h2⟩ := List.mem_map.1 hz
    cases h2
    have hy : y.im = 0 := hy
    show (δ:ℂ) * z - y ∈ closure upH
    rw [closure_upH]
    show 0 ≤ ((δ:ℂ) * z - y).im
    rw [Complex.sub_im, hy, sub_zero, Complex.im_ofReal_mul]
    exact mul_nonneg hδ.le (halfPat_im hL h1)
  · obtain ⟨c, hc, rfl⟩ := hT
    have hy : y = 0 := hy
    subst hy
    obtain ⟨v, hv, hvz⟩ := List.mem_map.1 hz
    obtain ⟨hvt, hvf⟩ := cornerPV_inl.1 hvz
    have h0 := (flat_mem (verts_ok hc v hv) hvt).1
    rw [hvf] at h0
    show (δ:ℂ) * z - 0 ∈ closure wedgeM
    rw [wedge_closure, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [Complex.im_ofReal_mul]; exact mul_nonneg hδ.le h0.1
    · have h1 := h0.2
      rw [mir120_im] at h1 ⊢
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have : (√3 * (δ * z.re) + δ * z.im) / 2 = δ * ((√3 * z.re + z.im) / 2) := by ring
      rw [this]; exact mul_nonneg hδ.le h1
  · exact subset_closure (mem_univ _)

theorem offset_tip {κ : Kind K} (h : κ.IsTip) {y : ℂ} (hy : κ.OffsetOk y) : y = 0 := by
  rcases κ with _ | _ | j | l
  exacts [h.elim, h.elim, hy, hy]

/-- a cell that touches the half ball is inside three quarters of the ball -/
theorem inside_of_touch {c : LocalChart p} {δ r : ℝ} {y : ℂ} (hδ : 0 < δ) (hy : c.kind.OffsetOk y) (hs : c.kind.scale δ * 12 ≤ r / 4)
    (hr : 0 < r) {T : List PV} (hT : T ∈ c.kind.pat) (ht : c.Touch δ y (r / 2) T) : c.Inside δ y (3 / 4 * r) T := by
  intro z hz
  have hsp := scale_pos c.kind hδ
  obtain ⟨h1, h2⟩ := cell_near hT hz
  have hn : ∀ z : ℂ, ‖(c.kind.scale δ : ℂ) * z‖ = c.kind.scale δ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le]
  rcases ht with ht | ⟨z', hz', -, hz'r⟩
  · obtain ⟨h3, h4⟩ := h2 ht
    unfold LocalChart.put
    rw [offset_tip h3 hy, sub_zero, hn]
    nlinarith [mul_le_mul_of_nonneg_left h4 hsp.le]
  · rcases h1 z' hz' with h3 | ⟨h3, h4⟩
    · have e : c.put δ y z = (c.kind.scale δ : ℂ) * (z - z') + c.put δ y z' := by unfold LocalChart.put; ring
      rw [e]
      have h5 := norm_add_le ((c.kind.scale δ : ℂ) * (z - z')) (c.put δ y z')
      rw [hn] at h5
      nlinarith [mul_le_mul_of_nonneg_left h3 hsp.le]
    · unfold LocalChart.put at hz'r ⊢
      rw [offset_tip h3 hy, sub_zero, hn] at hz'r ⊢
      rcases h4 with h4 | h4 <;> nlinarith [mul_le_mul_of_nonneg_left h4 hsp.le]

/-! ### corners and cone points are seen only by their own charts -/

theorem LocalChart.zero_mem (c : LocalChart p) : (0:ℂ) ∈ closure c.kind.M := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · exact subset_closure (mem_univ _)
  · show (0:ℂ) ∈ closure upH; rw [closure_upH]; exact le_refl (0:ℝ)
  · show (0:ℂ) ∈ closure wedgeM; rw [wedge_closure]; simp [mir120]
  · exact subset_closure (mem_univ _)

theorem LocalChart.cont (c : LocalChart p) : ContinuousOn c.χ (closure c.kind.M ∩ ball 0 c.rad) := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  rcases kind with _ | _ | j | l
  · exact (show ModelChart _ univ (ball 0 rad) χ from spec).cont
  · exact spec.1.cont
  · exact spec.1.cont
  · exact spec.1.continuousOn.mono inter_subset_right

theorem LocalChart.center_corner (c : LocalChart p) {j} (h : c.kind = .wedge j) : c.χ 0 = cay (p.1 j) := by
  have h0 := c.zero_mem
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  subst h
  obtain ⟨J, -, hJ⟩ := spec.2
  have := hJ.self_of_nhdsWithin h0
  simpa using this

theorem LocalChart.center_apex (c : LocalChart p) {l} (h : c.kind = .cone l) : c.χ 0 = cay (p.2.1 l) := by
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  subst h; exact spec.2.2.1

/-- near a corner or a cone point, the points of its chart are not in the balls of the plane and half-plane charts -/
theorem tip_far {c c' : LocalChart p} (h : c.kind.IsTip) (h' : ¬ c'.kind.IsTip) {r' : ℝ} (hr' : r' < c'.rad) :
    ∃ r₀ > 0, ∀ t ∈ closure c.kind.M, ‖t‖ < r₀ → ∀ t' ∈ closure c'.kind.M, ‖t'‖ ≤ r' → c.χ t ≠ c'.χ t' := by
  set Q : Set ℂ := closedBall 0 r' ∩ closure c'.kind.M with hQ
  have hQc : IsClosed (c'.χ '' Q) := by
    refine (((isCompact_closedBall 0 r').inter_right isClosed_closure).image_of_continuousOn (c'.cont.mono fun z hz => ⟨hz.2, ?_⟩)).isClosed
    exact closedBall_subset_ball hr' hz.1
  have h0 : c.χ 0 ∉ c'.χ '' Q := by
    rintro ⟨z, hz, e⟩
    have hz' : z ∈ closure c'.kind.M ∩ ball 0 c'.rad := ⟨hz.2, closedBall_subset_ball hr' hz.1⟩
    rcases hk : c.kind with _ | _ | j | l
    · rw [hk] at h; exact h
    · rw [hk] at h; exact h
    · rw [c.center_corner hk] at e
      have := (c'.corner z hz' j e).2; rw [this] at h'; exact h' trivial
    · rw [c.center_apex hk] at e
      have := (c'.apex z hz' l e).2; rw [this] at h'; exact h' trivial
  have hc := c.cont 0 ⟨c.zero_mem, mem_ball_self c.rad_pos⟩
  have hev := hc.eventually (hQc.isOpen_compl.mem_nhds h0)
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min d c.rad, lt_min hd c.rad_pos, fun t ht htn t' ht' htn' e => ?_⟩
  have h1 : c.χ t ∈ (c'.χ '' Q)ᶜ := hD ⟨mem_ball_zero_iff.2 (htn.trans_le (min_le_left _ _)), ht,
    mem_ball_zero_iff.2 (htn.trans_le (min_le_right _ _))⟩
  exact h1 ⟨t', ⟨mem_closedBall_zero_iff.2 htn', ht'⟩, e.symm⟩

/-! ### small `δ` -/

/-- all smallness conditions on `δ` for an atlas -/
structure Good (A : Atlas p) (δ : ℝ) : Prop where
  pos : 0 < δ
  scale : ∀ i, (A.ch i).kind.scale δ * 12 ≤ A.rad i / 4
  win : ∀ i, ¬ (A.ch i).kind.IsTip → ∀ t, ‖t‖ < 3 / 4 * A.rad i → Win (A.ch i) δ t
  win_tip : ∀ i i', (A.ch i).kind.IsTip → ¬ (A.ch i').kind.IsTip → ∀ t ∈ closure (A.ch i).kind.M, ‖t‖ < 3 / 4 * A.rad i →
    ∀ t' ∈ closure (A.ch i').kind.M, ‖t'‖ < 3 / 4 * A.rad i' → (A.ch i).χ t = (A.ch i').χ t' → Win (A.ch i) δ t

theorem eventually_good (A : Atlas p) : ∀ᶠ δ in 𝓝[>] 0, Good A δ := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ δ in 𝓝[>] (0:ℝ), a * δ < b := fun a b hb => by
    have := hid.const_mul a; rw [mul_zero] at this; exact this.eventually (gt_mem_nhds hb)
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, (A.ch i).kind.scale δ * 12 ≤ A.rad i / 4 := by
    rw [eventually_all]; intro i
    have h := (scale_tendsto (A.ch i).kind).mul_const 12
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds (show 0 < A.rad i / 4 by linarith [A.rad_pos i]))).mono fun δ h => h.le
  have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, 30 * δ < A.rad i / 4 := by
    rw [eventually_all]; exact fun i => small 30 _ (by linarith [A.rad_pos i])
  have h2' : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, (40 * δ) ^ (6 / 7 : ℝ) < A.rad i / 4 := by
    rw [eventually_all]; intro i
    have h : ContinuousAt (fun δ : ℝ => (40 * δ) ^ (6 / 7 : ℝ)) 0 :=
      (continuousAt_const.mul continuousAt_id).rpow_const (Or.inr (by norm_num))
    have h3 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [mul_zero] at h3
    rw [Real.zero_rpow (by norm_num)] at h3
    exact h3.eventually (gt_mem_nhds (by linarith [A.rad_pos i]))
  have h3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i i', (A.ch i).kind.IsTip → ¬ (A.ch i').kind.IsTip → ∃ r₀ > 0, 100 * δ < r₀ ∧ 200 * δ < r₀ ^ (7 / 6 : ℝ) ∧
      ∀ t ∈ closure (A.ch i).kind.M, ‖t‖ < r₀ → ∀ t' ∈ closure (A.ch i').kind.M, ‖t'‖ ≤ 3 / 4 * A.rad i' → (A.ch i).χ t ≠ (A.ch i').χ t' := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro i'
    by_cases h : (A.ch i).kind.IsTip ∧ ¬ (A.ch i').kind.IsTip
    · obtain ⟨r₀, hr₀, hr⟩ := tip_far h.1 h.2 (r' := 3 / 4 * A.rad i') (by linarith [A.rad_pos i', A.rad_le i'])
      filter_upwards [small 100 r₀ hr₀, small 200 (r₀ ^ (7 / 6 : ℝ)) (Real.rpow_pos_of_pos hr₀ _)] with δ h4 h5
      exact fun _ _ => ⟨r₀, hr₀, h4, h5, hr⟩
    · exact Eventually.of_forall fun δ h4 h5 => (h ⟨h4, h5⟩).elim
  filter_upwards [h1, h2, h2', h3, self_mem_nhdsWithin] with δ h1 h2 h2' h3 hδ
  have hδ : 0 < δ := hδ
  refine ⟨hδ, h1, fun i hi t ht => ?_, fun i i' hi hi' t ht htn t' ht' htn' e => ?_⟩
  · have h4 := h2 i
    have h5 := A.rad_le i
    unfold Win
    rcases hk : (A.ch i).kind with _ | _ | j | l
    · show ‖t‖ < _; linarith
    · show ‖t‖ < _; linarith
    · rw [hk] at hi; exact (hi trivial).elim
    · rw [hk] at hi; exact (hi trivial).elim
  · obtain ⟨r₀, hr₀, h4, h5, h6⟩ := h3 i i' hi hi'
    have h7 : r₀ ≤ ‖t‖ := by
      by_contra hcon; exact h6 t ht (not_le.1 hcon) t' ht' htn'.le e
    have h8 := h2 i
    have h9 := A.rad_le i
    unfold Win
    rcases hk : (A.ch i).kind with _ | _ | j | l
    · rw [hk] at hi; exact hi.elim
    · rw [hk] at hi; exact hi.elim
    · exact ⟨by linarith, by linarith⟩
    · have h10 := Real.rpow_le_rpow hr₀.le h7 (by norm_num : (0:ℝ) ≤ 7 / 6)
      refine ⟨by linarith, ?_⟩
      have h11 := rpow67_add (Real.rpow_nonneg (norm_nonneg t) (7 / 6 : ℝ)) (by positivity : 0 ≤ 40 * δ)
      rw [← Real.rpow_mul (norm_nonneg t), show (7 / 6 : ℝ) * (6 / 7) = 1 by norm_num, Real.rpow_one] at h11
      linarith [h2' i]

/-! ### the mesh -/

/-- **two charts see the same cell, also at common vertices on the walls**: a cell of the chart `i`, and one of its vertices in three quarters of the ball, seen in the
chart `i'` at a point `t'` of three quarters of the ball: the cell is a cell of the pattern of the chart `i'`, with a vertex at `t'` -/
theorem transfer {A : Atlas p} {δ : ℝ} (hG : Good A δ) {y : Fin A.num → ℂ} (hA : ∀ i, Aligned δ (A.ch i) (y i)) {i i' : Fin A.num}
    {T : List PV} (hT : T ∈ (A.ch i).kind.pat) {z : ℂ} (hz : .inl z ∈ T) (hin : ‖(A.ch i).put δ (y i) z‖ < 3 / 4 * A.rad i)
    {t' : ℂ} (ht' : t' ∈ closure (A.ch i').kind.M) (htn' : ‖t'‖ < 3 / 4 * A.rad i') (e : (A.ch i).χ ((A.ch i).put δ (y i) z) = (A.ch i').χ t') :
    ∃ T' ∈ (A.ch i').kind.pat, (∃ z' : ℂ, .inl z' ∈ T' ∧ (A.ch i').put δ (y i') z' = t') ∧
      T.map ((A.ch i).place δ (y i)) ~r T'.map ((A.ch i').place δ (y i')) := by
  have hδ := hG.pos
  have hcl := put_mem hδ (hA i).1 hT hz
  by_cases hii : i = i'
  · subst hii
    have h1 := (A.ch i).inj ⟨hcl, mem_ball_zero_iff.2 (by linarith [A.rad_le i, A.rad_pos i])⟩
      ⟨ht', mem_ball_zero_iff.2 (by linarith [A.rad_le i, A.rad_pos i])⟩ e
    exact ⟨T, hT, ⟨z, hz, h1⟩, List.IsRotated.refl _⟩
  · have hw : Win (A.ch i) δ ((A.ch i).put δ (y i) z) ∧ Win (A.ch i') δ t' := by
      by_cases h1 : (A.ch i).kind.IsTip
      · by_cases h2 : (A.ch i').kind.IsTip
        · exfalso
          exact Set.disjoint_left.1 (A.tips i i' hii h1 h2) ⟨_, ⟨hcl, mem_ball_zero_iff.2 (by linarith [A.rad_pos i])⟩, rfl⟩
            ⟨t', ⟨ht', mem_ball_zero_iff.2 (by linarith [A.rad_pos i'])⟩, e.symm⟩
        · exact ⟨hG.win_tip i i' h1 h2 _ hcl hin _ ht' htn' e, hG.win i' h2 _ htn'⟩
      · by_cases h2 : (A.ch i').kind.IsTip
        · exact ⟨hG.win i h1 _ hin, hG.win_tip i' i h2 h1 _ ht' htn' _ hcl hin e.symm⟩
        · exact ⟨hG.win i h1 _ hin, hG.win i' h2 _ htn'⟩
    obtain ⟨ℓ, h1, h2⟩ := Seen.of_mem hδ (hA i).1 hT hz hw.1
    rw [Seen.eq hδ (hA i) (hA i') hcl ht' hw.1 hw.2 e] at h2
    obtain ⟨T', hT', h3, h4⟩ := h2
    exact ⟨T', hT', h3, by rw [← h1]; exact h4⟩

theorem exists_large {δ₀ : ℝ} (h0 : 0 < δ₀) {P : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), P δ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, Odd q → q₀ ≤ q → P (δ₀ / q) := by
  have h1 : Tendsto (fun q : ℕ => δ₀ / (q:ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat δ₀, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with q hq
    exact div_pos h0 (Nat.cast_pos.2 hq)
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (h1.eventually h)
  exact ⟨q₀, fun q _ hq => hq₀ q hq⟩

/-- **different charts see the same cells** (`MeshViewStmt`) -/
theorem meshView : MeshViewStmt := by
  intro K p δ₀ _ hL A
  obtain ⟨q₀, hq₀⟩ := exists_large hL.pos (eventually_good A)
  refine ⟨q₀, fun q hq hq' y hy => ?_⟩
  have hG := hq₀ q hq hq'
  constructor
  · intro i T hT ht z hz
    have := inside_of_touch hG.pos (hy i).2.1 (hG.scale i) (A.rad_pos i) hT ht z hz
    linarith [A.rad_pos i]
  · intro i i' T hT ht z hz _ z' hz' e
    obtain ⟨T', hT', ⟨z'', h1, h2⟩, h3⟩ := transfer hG (fun i => (hy i).2) hT hz
      (inside_of_touch hG.pos (hy i).2.1 (hG.scale i) (A.rad_pos i) hT ht z hz) (subset_closure hz'.1)
      (by linarith [mem_ball_zero_iff.1 hz'.2, A.rad_pos i']) e
    exact ⟨T', hT', Or.inr ⟨z'', h1, by rw [h2]; exact hz'.1, by rw [h2]; exact mem_ball_zero_iff.1 hz'.2⟩, h3, z'', h1, h2⟩

end RoundLean.Assembly
