/-
Images of cells at a corner: the closed wedge, the flat positions of the vertices, all charts at a corner have the same leading
coefficient, the form `v + Λ z^{9/10} (1 + E(z^{3/2}))` with a factor that depends on the chart only through `j(0)`, and the cells near a
corner, with and without tabulated vertices.
-/
import RoundLean.CellImages.Correction

open Metric Set Filter Topology

namespace RoundLean.Assembly.Images

/-! ### 1. the wedge -/

theorem mir_im (z : ℂ) : (mir120 z).im = (√3 * z.re + z.im) / 2 := by simp [mir120, omega]; ring

/-- the closed wedge -/
theorem closure_wedgeM : closure wedgeM = {z | 0 ≤ z.im ∧ 0 ≤ (mir120 z).im} := by
  have hc : Continuous fun z : ℂ => (mir120 z).im := by
    have : (fun z : ℂ => (mir120 z).im) = fun z => (√3 * z.re + z.im) / 2 := funext mir_im
    rw [this]; fun_prop
  apply Subset.antisymm
  · refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const hc)
  · rintro z ⟨h1, h2⟩
    have h3 : (0:ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    have ht : Tendsto (fun t : ℝ => z + t * zeta) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + t * zeta := by fun_prop
      have h4 := this.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht0 : (0:ℝ) < t := ht0
    have e1 : (z + t * zeta).im = z.im + t * (√3 / 2) := by simp [zeta]
    have e2 : (z + t * zeta).re = z.re + t * (1 / 2) := by simp [zeta]
    rw [mir_im] at h2
    refine ⟨?_, ?_⟩
    · show 0 < (z + t * zeta).im
      rw [e1]; positivity
    · rw [mir_im, e1, e2]
      have := mul_pos ht0 h3
      nlinarith

theorem arg_wedge {z : ℂ} (h1 : 0 ≤ z.im) (h2 : 0 ≤ (mir120 z).im) : 0 ≤ z.arg ∧ z.arg ≤ 2 * Real.pi / 3 := by
  refine ⟨Complex.arg_nonneg_iff.2 h1, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  have h3 : 0 < Real.sin (z.arg - 2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Complex.arg_le_pi z])
  have h4 : z ≠ 0 := by rintro rfl; rw [Complex.arg_zero] at hcon; linarith
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Real.sin_sub, c1, c2] at h3
  have h5 := mul_pos (norm_pos_iff.2 h4) h3
  have e1 := Complex.norm_mul_cos_arg z
  have e2 := Complex.norm_mul_sin_arg z
  rw [mir_im, ← e1, ← e2] at h2
  linarith

theorem zero_mem_wedge : (0:ℂ) ∈ closure wedgeM := by rw [closure_wedgeM]; simp [mir120]

theorem isOpen_wedgeM : IsOpen wedgeM := by
  have hc : Continuous fun z : ℂ => (mir120 z).im := by
    have : (fun z : ℂ => (mir120 z).im) = fun z => (√3 * z.re + z.im) / 2 := funext mir_im
    rw [this]; fun_prop
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | 0 < (mir120 z).im} := isOpen_lt continuous_const hc
  exact h1.inter h2

theorem wedge_scale {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (h : z ∈ closure wedgeM) : (δ : ℂ) * z ∈ closure wedgeM := by
  rw [closure_wedgeM] at h ⊢
  obtain ⟨h1, h2⟩ := h
  rw [mir_im] at h2
  refine ⟨?_, ?_⟩
  · show 0 ≤ ((δ : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hδ.le h1
  · rw [mir_im, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
    have := mul_nonneg hδ.le h2
    linarith

/-! ### 2. the flat positions are in the closed wedge -/

theorem strip_wedge {v : CV} (hv : v.Ok) : v.strip ∈ closure wedgeM := by
  rw [closure_wedgeM]
  refine ⟨v.strip_im_nonneg, ?_⟩
  have h0 := v.strip_im_nonneg
  have h3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [mir_im]
  have key : 0 ≤ v.strip.re → 0 ≤ (√3 * v.strip.re + v.strip.im) / 2 := fun h => by positivity
  have e : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  have e' : (3 / 2 : ℂ).im = 0 := by norm_num
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp [CV.strip]
  · apply key; simp only [CV.strip, SV.pos, Complex.add_re, e]; push_cast; positivity
  · apply key; simp only [CV.strip, SV.pos, Complex.add_re, e]; push_cast; positivity
  · apply key; simp only [CV.strip, SV.pos, Complex.add_re, e]; push_cast; positivity
  · apply key; simp only [CV.strip, SV.pos, Complex.add_re, e]; push_cast
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · obtain ⟨ha, hb⟩ := hv
    have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
    by_cases h5 : 5 ≤ b
    · rw [strip_regular_up a b h5]
      simp [omega]
      have : 0 ≤ √3 * a := by positivity
      have : 0 ≤ (√3)⁻¹ := by positivity
      nlinarith
    · apply key
      have : b = 3 ∨ b = 4 := by omega
      rcases this with rfl | rfl <;> simp only [CV.strip, SV.pos, Complex.add_re, e] <;> norm_num <;> split_ifs <;> simp <;> linarith
  · obtain ⟨ha, hb⟩ := hv
    have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
    by_cases h5 : 5 ≤ b
    · rw [strip_regular_dn a b h5]
      simp [omega]
      have : 0 ≤ √3 * a := by positivity
      have : 0 ≤ (√3)⁻¹ := by positivity
      nlinarith
    · apply key
      have : b = 3 ∨ b = 4 := by omega
      rcases this with rfl | rfl <;> simp only [CV.strip, SV.pos, Complex.add_re, e] <;> norm_num <;> split_ifs <;> simp <;> linarith

theorem mir_wedge {z : ℂ} (h : z ∈ closure wedgeM) : mir120 z ∈ closure wedgeM := by
  rw [closure_wedgeM] at h ⊢
  exact ⟨h.2, by rw [mir120_mir120]; exact h.1⟩

/-- all flat positions are in the closed wedge -/
theorem flat_wedge {v : CV} (hv : v.Ok) : v.flat ∈ closure wedgeM := by
  rcases v with _ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact strip_wedge (v := .tip) hv
  · exact strip_wedge (v := .foot .one k) trivial
  · exact mir_wedge (strip_wedge (v := .foot .one k) trivial)
  · exact strip_wedge (v := .ridge .one k) trivial
  · exact mir_wedge (strip_wedge (v := .ridge .one k) trivial)
  · exact strip_wedge (v := .eaveL .one k) trivial
  · exact mir_wedge (strip_wedge (v := .eaveL .one k) trivial)
  · exact strip_wedge (v := .eaveR .one k) trivial
  · exact mir_wedge (strip_wedge (v := .eaveR .one k) trivial)
  · by_cases h : 5 ≤ a
    · rw [flat_up h]; exact strip_wedge hv
    · simp only [CV.flat, h, false_and, ite_false]
      exact mir_wedge (strip_wedge (v := .dn b a) ⟨hv.2, hv.1⟩)
  · by_cases h : 5 ≤ a
    · rw [flat_dn h]; exact strip_wedge hv
    · simp only [CV.flat, h, false_and, ite_false]
      exact mir_wedge (strip_wedge (v := .up b a) ⟨hv.2, hv.1⟩)

theorem pos_of_not_tab {v : CV} (h : ¬ v.Tabulated) : v.pos = 10 / 9 * v.flat ^ (9 / 10 : ℂ) := by
  unfold CV.Tabulated at h
  push Not at h
  unfold CV.pos
  rw [ite_eq_right h.1, h.2.1, h.2.2]

/-! ### 3. finitely many cells have a tabulated vertex -/

theorem tab_finite : {v : CV | v.Tabulated}.Finite := by
  have h : {v : CV | v.Tabulated} ⊆
      {v | v ∈ CV.tip :: (cornerTable.map Prod.fst ++ (cornerTable.map Prod.fst).map CV.mirror)} := by
    have key : ∀ v : CV, v.tab ≠ none → v ∈ cornerTable.map Prod.fst := by
      intro v hv
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hv
      exact List.mem_map.2 ⟨_, lookup_mem _ _ _ hq, rfl⟩
    rintro v (h | h | h)
    · rw [Set.mem_ofPred_eq, h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (key v h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨_, key _ h, v.mirror_mirror⟩))
  exact (List.finite_toSet _).subset h

theorem mem_cells {c : CC} (hc : c.Valid) {v : CV} (hv : v ∈ c.verts) : c ∈ v.cells := by
  have h1 : v.cells ∈ c.triples := by rw [← CC.corner_names hc]; exact List.mem_map.2 ⟨v, hv, rfl⟩
  obtain ⟨e, -, he⟩ := List.mem_map.1 h1
  rw [← he]; exact Finset.mem_insert_self _ _

theorem near_finite : {c : CC | c.Valid ∧ ∃ v ∈ c.verts, v.Tabulated}.Finite := by
  refine (tab_finite.biUnion fun v _ => v.cells.finite_toSet).subset ?_
  rintro c ⟨hc, v, hv, ht⟩
  exact mem_iUnion₂.2 ⟨v, ht, mem_cells hc hv⟩

theorem outRadius_pos {T : List ℂ} (hT : IsGadgetCell T) : 0 < outRadius (cell T) := by
  have hs := (gadget_ratio hT).1
  obtain ⟨i, j, hij⟩ := hs.exists_ne
  have := (norm_pos_iff.2 (sub_ne_zero.2 hij)).trans_le (poly_dist_le hs.pos i j)
  linarith

/-- one bound for all cells with a tabulated vertex -/
theorem near_bound : ∃ η : ℝ, 0 < η ∧ ∀ c : CC, c.Valid → (∃ v ∈ c.verts, v.Tabulated) → ∀ v ∈ c.verts,
    ‖v.pos‖ * η ≤ 1 / 1000 * outRadius (cell c.poly) := by
  have key : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ c ∈ {c : CC | c.Valid ∧ ∃ v ∈ c.verts, v.Tabulated}, ∀ v ∈ {v | v ∈ c.verts},
      ‖v.pos‖ * η ≤ 1 / 1000 * outRadius (cell c.poly) := by
    rw [near_finite.eventually_all]
    intro c hc
    rw [(List.finite_toSet c.verts).eventually_all]
    intro v _
    have hR := outRadius_pos (IsGadgetCell.corner c hc.1)
    have ht : Tendsto (fun η : ℝ => ‖v.pos‖ * η) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun η : ℝ => ‖v.pos‖ * η := by fun_prop
      have h2 := h1.tendsto 0
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds (show 0 < 1 / 1000 * outRadius (cell c.poly) by positivity))).mono fun _ h => h.le
  obtain ⟨η, h1, h2⟩ := (key.and self_mem_nhdsWithin).exists
  exact ⟨η, h2, fun c hc ht v hv => h1 c ⟨hc, ht⟩ v hv⟩

/-! ### 4. the cells near a corner -/

theorem poly_map' {α : Type} {L : List α} (hL : 0 < L.length) (i : ℕ) :
    ∃ u ∈ L, ∀ F : α → ℂ, poly (L.map F) i = F u := by
  have h1 : i % L.length < L.length := Nat.mod_lt _ hL
  refine ⟨L[i % L.length], List.getElem_mem h1, fun F => ?_⟩
  rw [← poly_mod (L.map F) i]
  simp only [List.length_map]
  rw [poly_lt (by simpa using h1), List.getElem_map]

theorem tendsto_pow32 : Tendsto (fun z : ℂ => z ^ ((3 / 2 : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_cpow_real]
  have h1 : ContinuousAt (fun ζ : ℂ => ‖ζ‖ ^ (3 / 2 : ℝ)) 0 := continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num))
  have h2 := h1.tendsto
  rwa [norm_zero, Real.zero_rpow (by norm_num)] at h2

open Classical in
/-- **cells near a corner**: `Ψ = v + Λ z^{9/10} (1 + E(z^{3/2}))` in the closed wedge.  The tabulated vertices are placed by the similarity
`y ↦ v + Λ (9/10) δ^{9/10} y`.  One radius works for all cells and all `δ`; only the vertices that are not tabulated have to be inside. -/
theorem corner_good {Ψ E : ℂ → ℂ} {v Λ : ℂ} (hΛ : Λ ≠ 0) (hEa : AnalyticAt ℂ E 0) (hE0 : E 0 = 0)
    (hΨ : ∀ᶠ z in 𝓝[closure wedgeM] 0, Ψ z = v + Λ * z ^ (9 / 10 : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ)))) :
    ∃ ρ > 0, ∀ c : CC, c.Valid → ∀ δ : ℝ, 0 < δ → (∀ u ∈ c.verts, ¬ u.Tabulated → ‖(δ : ℂ) * u.flat‖ < ρ) →
      GoodCell (c.verts.map fun u => if u.Tabulated then v + Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.pos else Ψ (δ * u.flat)) := by
  have he : ((9 / 10 : ℝ) : ℂ) = 9 / 10 := by push_cast; ring
  obtain ⟨η, hη, hnear⟩ := near_bound
  set K := ‖deriv E 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hEt : Tendsto (fun z => ‖E z‖) (𝓝 0) (𝓝 0) := by
    have := hEa.continuousAt.norm.tendsto
    rwa [hE0, norm_zero] at this
  have ev1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖E z‖ ≤ 1 / 2 :=
    (hEt.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).mono fun _ h => h.le
  have ev2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv E z‖ ≤ K :=
    (hEa.deriv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖deriv E 0‖ < K by linarith))).mono fun _ h => h.le
  have ev3 : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ E z := hEa.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r₁, hr₁, hall⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and ev3))
  have ev4 : ∀ᶠ z : ℂ in 𝓝 0, ‖E (z ^ ((3 / 2 : ℝ) : ℂ))‖ ≤ η :=
    ((hEt.comp tendsto_pow32).eventually (gt_mem_nhds hη)).mono fun _ h => h.le
  obtain ⟨r₂, hr₂, hall'⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 hΨ).and ev4)
  set ρ := min 1 (min (r₁ / 2) (min (r₂ / 2) (1 / (10000 * K)))) with hρ
  have p1 : ρ ≤ 1 := min_le_left _ _
  have p2 : ρ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : ρ ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p4 : ρ ≤ 1 / (10000 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < ρ := lt_min one_pos (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
  refine ⟨ρ, hρ0, fun c hc δ hδ hin => ?_⟩
  have hok := verts_ok hc
  have hT : IsGadgetCell c.poly := .corner c hc
  by_cases ht : ∃ u ∈ c.verts, u.Tabulated
  · -- with a tabulated vertex
    have hδ' : 0 < δ ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hδ _
    have hα : Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) ≠ 0 := mul_ne_zero hΛ (by
      have : 0 < 9 / 10 * δ ^ (9 / 10 : ℝ) := by positivity
      exact_mod_cast this.ne')
    have hL : 0 < c.verts.length := by have := (gadget_ratio hT).1.pos; unfold CC.poly at this; rwa [List.length_map] at this
    refine gadget_margin_similar hT hα v (by unfold CC.poly; rw [List.length_map, List.length_map]) fun i => ?_
    obtain ⟨u, hu, hF⟩ := poly_map' hL i
    rw [hF]
    have hF' : poly c.poly i = u.pos := hF CV.pos
    rw [hF']
    by_cases hut : u.Tabulated
    · rw [ite_eq_left hut, show v + Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.pos
        - (Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.pos + v) = 0 by ring, norm_zero]
      have := outRadius_nonneg (cell c.poly)
      positivity
    · rw [ite_eq_right hut]
      have h1 := hin u hu hut
      obtain ⟨h2, h3⟩ := hall' (δ * u.flat) (by rw [mem_ball_zero_iff]; linarith)
      have h4 : ((δ : ℂ) * u.flat) ^ (9 / 10 : ℂ) = ((δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.flat ^ (9 / 10 : ℂ) := by
        rw [← he, real_mul_cpow hδ (by norm_num)]
      rw [h2 (wedge_scale hδ (flat_wedge (hok u hu))), h4]
      have e : v + Λ * (((δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.flat ^ (9 / 10 : ℂ)) * (1 + E ((δ * u.flat) ^ ((3 / 2 : ℝ) : ℂ)))
          - (Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.pos + v)
          = Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * (u.pos * E ((δ * u.flat) ^ ((3 / 2 : ℝ) : ℂ))) := by
        rw [pos_of_not_tab hut]; push_cast; ring
      rw [e, norm_mul]
      have h5 : ‖u.pos * E ((δ * u.flat) ^ ((3 / 2 : ℝ) : ℂ))‖ ≤ 1 / 1000 * outRadius (cell c.poly) := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (hnear c hc ht u hu)
      calc _ ≤ ‖Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ)‖ * (1 / 1000 * outRadius (cell c.poly)) :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = _ := by ring
  · -- without tabulated vertices
    push Not at ht
    have e1 : (c.verts.map fun u => if u.Tabulated then v + Λ * ((9 / 10 * δ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * u.pos else Ψ (δ * u.flat))
        = (c.verts.map CV.flat).map fun z => Ψ (δ * z) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      simp only [Function.comp, ite_eq_right (ht u hu)]
    have e2 : c.poly = (c.verts.map CV.flat).map fun z => (10 / 9 : ℂ) * z ^ (((9 / 10 : ℝ) : ℝ) : ℂ) := by
      unfold CC.poly
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      simp only [Function.comp]
      rw [he, pos_of_not_tab (ht u hu)]
    rw [e1]
    have hpow : ρ ^ (3 / 2 : ℝ) ≤ ρ := by
      have := Real.rpow_le_rpow_of_exponent_ge hρ0 p1 (show (1:ℝ) ≤ 3 / 2 by norm_num)
      rwa [Real.rpow_one] at this
    have hin' : ∀ u : ℂ, ‖u‖ ≤ ρ ^ (3 / 2 : ℝ) → u ∈ ball (0:ℂ) r₁ := fun u hu => by
      rw [mem_ball_zero_iff]; linarith
    -- the form of `Ψ` in the closed wedge, given by the argument
    have hwedge : ∀ z : ℂ, 0 ≤ z.arg → z.arg ≤ 2 * Real.pi / 3 → z ∈ closure wedgeM := by
      intro z h1 h2
      rw [closure_wedgeM]
      refine ⟨Complex.arg_nonneg_iff.1 h1, ?_⟩
      have hpi := Real.pi_pos
      have h3 : 0 ≤ Real.sin (2 * Real.pi / 3 - z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      have c2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [Real.sin_sub, c1, c2] at h3
      have h5 := mul_nonneg (norm_nonneg z) h3
      show 0 ≤ (mir120 z).im
      rw [mir_im, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
      linarith
    refine corner_gadget (E := E) (p := v) (K := K) (ρ := ρ) (e := 9 / 10) (κ := 10 / 9) (by norm_num) (by norm_num) hΛ hK0.le
      (fun z h1 h2 h3 => ?_) (fun u hu => (hall u (hin' u hu)).1) (fun u u' hu hu' => ?_) ?_ (by norm_num) (by rw [← e2]; exact hT) hδ ?_ ?_
    · rw [he]
      exact (hall' z (by rw [mem_ball_zero_iff]; linarith)).1 (hwedge z h1 h2)
    · refine (convex_closedBall (0 : ℂ) (ρ ^ (3 / 2 : ℝ))).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => (hall v (hin' v (by simpa using hv))).2.2) (fun v hv => (hall v (hin' v (by simpa using hv))).2.1)
        (by simpa using hu') (by simpa using hu)
    · have h1 := mul_le_mul_of_nonneg_left (hpow.trans p4) (show 0 ≤ 6 * K by positivity)
      have e1 : 6 * K * (1 / (10000 * K)) = 6 / 10000 := by field_simp
      rw [e1] at h1
      linarith
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      have := flat_wedge (hok u hu)
      rw [closure_wedgeM] at this
      exact arg_wedge this.1 this.2
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      exact (hin u hu (ht u hu)).le

/-! ### 5. the factor at a corner -/

/-- a power of a coordinate, with the factor `k(0)^e` (`AxisCoord.power` does not tell the factor) -/
theorem axis_power {k : ℂ → ℂ} (h : AxisCoord k) {e : ℝ} (he : 0 < e) : ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
    ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, (z * k z) ^ (e : ℂ) = (((k 0).re ^ e : ℝ) : ℂ) * z ^ (e : ℂ) * (1 + E z) := by
  have hkr : k 0 = ((k 0).re : ℂ) := Complex.ext (by simp) (by simpa using h.im_zero)
  set r : ℝ := (k 0).re ^ e with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h.pos e
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hpow : k 0 ^ (e : ℂ) = (r : ℂ) := by
    conv_lhs => rw [hkr]
    rw [hr, Complex.ofReal_cpow h.pos.le]
  have hre : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (k z).re :=
    ((Complex.continuous_re.tendsto _).comp h.analytic.continuousAt.tendsto).eventually (lt_mem_nhds h.pos)
  refine ⟨fun x => k x ^ (e : ℂ) / r - 1, ?_, ?_, ?_⟩
  · exact ((h.analytic.cpow analyticAt_const (Or.inl h.pos)).div_const).sub analyticAt_const
  · show k 0 ^ (e : ℂ) / r - 1 = 0
    rw [hpow, div_self hrC, sub_self]
  · filter_upwards [eventually_nhdsWithin_iff.2 h.upper, mem_nhdsWithin_of_mem_nhds hre, self_mem_nhdsWithin] with z h1 h2 h3
    rw [mul_cpow_upper h3 h2 h1 he]
    field_simp
    ring

theorem pow32_upper {z : ℂ} (hz : z ∈ closure wedgeM) : 0 ≤ (z ^ ((3 / 2 : ℝ) : ℂ)).im ∧
    ∀ e : ℝ, 0 < e → (z ^ ((3 / 2 : ℝ) : ℂ)) ^ (e : ℂ) = z ^ ((3 / 2 * e : ℝ) : ℂ) := by
  rw [closure_wedgeM] at hz
  obtain ⟨h2, h3⟩ := arg_wedge hz.1 hz.2
  have hpi := Real.pi_pos
  have him : (Complex.log z * ((3 / 2 : ℝ) : ℂ)).im = z.arg * (3 / 2) := by rw [Complex.im_mul_ofReal, Complex.log_im]
  constructor
  · by_cases h0 : z = 0
    · rw [h0, Complex.zero_cpow (by norm_num)]; simp
    · rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_im, him]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
  · intro e he
    rw [Complex.ofReal_mul, Complex.cpow_mul]
    · rw [him]; linarith
    · rw [him]; linarith

/-- **the form at a corner**: the factor `R` belongs to the map `f`; the chart enters only through `j(0)` -/
theorem corner_form {Q : Set ℂ} {f : ℂ → ℂ} {w l : ℂ} {ρ : ℝ} (h : DiskBij Q f) (hD : SectorDomain Q) (hw : w ∈ frontier Q)
    (hsec : SectorAt Q w l (3 / 5) ρ) {x₀ : ℝ} (hw1 : bext Q f w = cay x₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ j : ℂ → ℂ, AxisCoord j → ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
      ∀ᶠ z in 𝓝[closure wedgeM] 0, binv Q f (cay (x₀ + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ))))
        = w + l * ((R * (j 0).re ^ (3 / 5 : ℝ) : ℝ) : ℂ) * z ^ (9 / 10 : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ))) := by
  obtain ⟨k, hk, hform⟩ := h.exists_coordinate hD hw hsec (c := 1) (x₀ := x₀) (by rw [one_mul, hw1])
  refine ⟨(k 0).re ^ (3 / 5 : ℝ), Real.rpow_pos_of_pos hk.pos _, fun j hj => ?_⟩
  obtain ⟨E, hE, hE0, hpow⟩ := axis_power (hk.comp hj) hsec.e_pos
  refine ⟨E, hE, hE0, ?_⟩
  have hr : ((j 0 * k (0 * j 0)).re : ℝ) ^ (3 / 5 : ℝ) = (k 0).re ^ (3 / 5 : ℝ) * (j 0).re ^ (3 / 5 : ℝ) := by
    rw [zero_mul, Complex.mul_re, hj.im_zero, zero_mul, sub_zero, Real.mul_rpow hj.pos.le hk.pos.le, mul_comm]
  have ht := tendsto_pow32
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually (half_eventually (hj.tendsto_mul_upper.eventually hform))),
    mem_nhdsWithin_of_mem_nhds (ht.eventually (half_eventually hpow)), self_mem_nhdsWithin] with z h1 h2 h3
  obtain ⟨h4, h5⟩ := pow32_upper h3
  have h6 := h1 h4
  have h7 := h2 h4
  rw [one_mul] at h6
  rw [h6]
  unfold sec
  set u := z ^ ((3 / 2 : ℝ) : ℂ) with hu
  rw [show u * j u * k (u * j u) = u * (j u * k (u * j u)) by ring, h7, hr, h5 _ (by norm_num),
    show ((3 / 2 * (3 / 5) : ℝ) : ℂ) = 9 / 10 by push_cast; norm_num]
  ring

/-! ### 6. all charts at a corner have the same `j(0)` -/

variable {K : ℕ}

/-- near the corner `x_i`, the differential `R` is `P(ζ)/ζ²` with `P` continuous at 0 -/
theorem sextic_corner {p : Par K} (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) : ∃ P : ℂ → ℂ, ContinuousAt P 0 ∧
    ∀ ζ : ℂ, sextic p (p.1 i + ζ) = P ζ * (ζ ^ 2)⁻¹ := by
  classical
  refine ⟨fun ζ => (p.2.2 : ℂ) ^ 6 * (∏ j ∈ Finset.univ.erase i, ((p.1 i + ζ - p.1 j) ^ 2)⁻¹) *
    ∏ l, (p.1 i + ζ - p.2.1 l) * (p.1 i + ζ - (starRingEnd ℂ) (p.2.1 l)), ?_, fun ζ => ?_⟩
  · refine (continuousAt_const.mul ?_).mul ?_
    · refine tendsto_finsetProd _ fun j hj => ?_
      have hne : (p.1 i : ℂ) + 0 - p.1 j ≠ 0 := by
        rw [add_zero, sub_ne_zero]
        exact_mod_cast hp.x.injective.ne (Finset.ne_of_mem_erase hj).symm
      exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero 2 hne)
    · refine tendsto_finsetProd _ fun l _ => ?_
      exact ContinuousAt.tendsto (f := fun ζ : ℂ => (p.1 i + ζ - p.2.1 l) * (p.1 i + ζ - (starRingEnd ℂ) (p.2.1 l))) (by fun_prop)
  · unfold sextic
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left]
    ring

theorem corner_solve {A q Z J : ℂ} (hZ : Z ≠ 0) (hJ : J ^ 2 ≠ 0) (h : A ^ 6 * ((3 / 2) ^ 6 * Z) * (q * (Z * J ^ 2)⁻¹) = 1) :
    A ^ 6 * ((3 / 2) ^ 6 * q) = J ^ 2 := by
  have e : A ^ 6 * ((3 / 2) ^ 6 * Z) * (q * (Z * J ^ 2)⁻¹) = A ^ 6 * ((3 / 2) ^ 6 * q) * (J ^ 2)⁻¹ * (Z * Z⁻¹) := by
    rw [mul_inv]; ring
  rw [e, mul_inv_cancel₀ hZ, mul_one] at h
  exact (mul_inv_eq_one₀ hJ).1 h

/-- `j(0)⁴` is determined by the surface -/
theorem corner_const {p : Par K} (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) : ∃ C : ℂ, ∀ (rad : ℝ) (χ j : ℂ → ℂ), 0 < rad →
    ModelChart (diskR (sextic p)) wedgeM (ball 0 rad) χ → AxisCoord j →
    (∀ᶠ z in 𝓝[closure wedgeM] 0, χ z = cay (p.1 i + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)))) → j 0 ^ 4 * C = 1 := by
  obtain ⟨P, hP, hsex⟩ := sextic_corner hp i
  refine ⟨(3 / 2) ^ 6 * P 0, fun rad χ j hrad hχ hj hform => ?_⟩
  have hj0 : j 0 ≠ 0 := fun h0 => by have := hj.pos; rw [h0] at this; simp at this
  set F : ℂ → ℂ := fun u => u * j u with hF
  have hFa := hj.analytic_mul
  have hflat := hχ.flatMap.cayley fun z hz => hχ.inner z hz
  -- the equation in the open wedge
  have ht := tendsto_pow32
  have hball : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) rad := ball_mem_nhds _ hrad
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 hform).and
    (hball.and ((ht.eventually hFa.eventually_analyticAt).and ((ht.eventually (hj.analytic.continuousAt.eventually_ne hj0)).and
      (ht.eventually hj.upper)))))
  have key : ∀ z ∈ wedgeM ∩ ball 0 r, deriv F (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 6 * ((3 / 2) ^ 6 * P (F (z ^ ((3 / 2 : ℝ) : ℂ))))
      = j (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 := by
    rintro z ⟨hz, hzr⟩
    obtain ⟨-, h2, h3, h4, -⟩ := hall z hzr
    have hz0 : z ≠ 0 := by rintro rfl; simpa using hz.1
    have hslit : z ∈ Complex.slitPlane := Or.inr hz.1.ne'
    have hev : (fun z => cayInv (χ z)) =ᶠ[𝓝 z] fun z => p.1 i + F (z ^ ((3 / 2 : ℝ) : ℂ)) := by
      filter_upwards [isOpen_wedgeM.mem_nhds hz, isOpen_ball.mem_nhds hzr] with y hy hyr
      obtain ⟨g1, -, -, -, g5⟩ := hall y hyr
      rw [g1 (subset_closure hy)]
      refine cayInv_cay' (add_I_ne ?_)
      rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact g5 (pow32_upper (subset_closure hy)).1
    have hd1 : HasDerivAt (fun z : ℂ => z ^ ((3 / 2 : ℝ) : ℂ)) (((3 / 2 : ℝ) : ℂ) * z ^ (((3 / 2 : ℝ) : ℂ) - 1)) z :=
      (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
    have hd2 := (h3.differentiableAt.hasDerivAt.comp z hd1).const_add (p.1 i : ℂ)
    have hd3 := (hd2.congr_of_eventuallyEq hev).deriv
    have h5 := hflat.flat z ⟨hz, h2⟩
    have h6 : cayInv (χ z) = p.1 i + F (z ^ ((3 / 2 : ℝ) : ℂ)) := hev.self_of_nhds
    rw [hd3, h6, hsex] at h5
    change (deriv F (z ^ ((3 / 2 : ℝ) : ℂ)) * _) ^ 6 * _ = 1 at h5
    have hu : (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 = z ^ 3 := by
      rw [← Complex.cpow_nat_mul]
      rw [show ((2:ℕ) : ℂ) * ((3 / 2 : ℝ) : ℂ) = ((3:ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    have hv : (z ^ (((3 / 2 : ℝ) : ℂ) - 1)) ^ 6 = z ^ 3 := by
      rw [← Complex.cpow_nat_mul]
      rw [show ((6:ℕ) : ℂ) * (((3 / 2 : ℝ) : ℂ) - 1) = ((3:ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    have hF2 : F (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 = z ^ 3 * j (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 := by rw [← hu]; simp only [hF]; ring
    rw [hF2, mul_pow, mul_pow, hv] at h5
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
    have hj2 : j (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 h4
    refine corner_solve hz3 hj2 ?_
    rw [← h5]; push_cast; ring
  -- the limit
  have hne : (𝓝[wedgeM] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_wedge
  have ht' : Tendsto (fun z : ℂ => z ^ ((3 / 2 : ℝ) : ℂ)) (𝓝[wedgeM] 0) (𝓝 0) := ht.mono_left nhdsWithin_le_nhds
  have hFt : Tendsto F (𝓝 0) (𝓝 0) := hj.tendsto_mul
  have t1 : Tendsto (fun z : ℂ => deriv F (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 6 * ((3 / 2) ^ 6 * P (F (z ^ ((3 / 2 : ℝ) : ℂ))))) (𝓝[wedgeM] 0)
      (𝓝 (j 0 ^ 6 * ((3 / 2) ^ 6 * P 0))) := by
    have h1 := hFa.deriv.continuousAt.tendsto
    rw [show deriv F 0 = j 0 from hj.hasDerivAt_mul.deriv] at h1
    exact ((h1.comp ht').pow 6).mul (tendsto_const_nhds.mul (hP.tendsto.comp (hFt.comp ht')))
  have t2 : Tendsto (fun z : ℂ => j (z ^ ((3 / 2 : ℝ) : ℂ)) ^ 2) (𝓝[wedgeM] 0) (𝓝 (j 0 ^ 2)) :=
    (hj.analytic.continuousAt.tendsto.comp ht').pow 2
  have h1 := tendsto_nhds_unique (t1.congr' (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr)] with z h1 h2
    exact key z ⟨h1, h2⟩)) t2
  have h2 : j 0 ^ 2 ≠ 0 := pow_ne_zero 2 hj0
  apply mul_left_cancel₀ h2
  linear_combination h1

/-- any two charts at the same corner have the same leading coefficient `j(0)` -/
theorem corner_unique {p : Par K} (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) {r₁ r₂ : ℝ} {χ₁ χ₂ j₁ j₂ : ℂ → ℂ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hχ₁ : ModelChart (diskR (sextic p)) wedgeM (ball 0 r₁) χ₁) (hχ₂ : ModelChart (diskR (sextic p)) wedgeM (ball 0 r₂) χ₂)
    (hj₁ : AxisCoord j₁) (hj₂ : AxisCoord j₂)
    (hf₁ : ∀ᶠ z in 𝓝[closure wedgeM] 0, χ₁ z = cay (p.1 i + z ^ ((3 / 2 : ℝ) : ℂ) * j₁ (z ^ ((3 / 2 : ℝ) : ℂ))))
    (hf₂ : ∀ᶠ z in 𝓝[closure wedgeM] 0, χ₂ z = cay (p.1 i + z ^ ((3 / 2 : ℝ) : ℂ) * j₂ (z ^ ((3 / 2 : ℝ) : ℂ)))) :
    (j₁ 0).re = (j₂ 0).re := by
  obtain ⟨C, hC⟩ := corner_const hp i
  have a1 := hC r₁ χ₁ j₁ h₁ hχ₁ hj₁ hf₁
  have a2 := hC r₂ χ₂ j₂ h₂ hχ₂ hj₂ hf₂
  have hC0 : C ≠ 0 := by rintro rfl; rw [mul_zero] at a1; exact zero_ne_one a1
  have a3 : j₁ 0 ^ 4 = j₂ 0 ^ 4 := mul_right_cancel₀ hC0 (a1.trans a2.symm)
  have e1 : j₁ 0 = ((j₁ 0).re : ℂ) := Complex.ext (by simp) (by simpa using hj₁.im_zero)
  have e2 : j₂ 0 = ((j₂ 0).re : ℂ) := Complex.ext (by simp) (by simpa using hj₂.im_zero)
  rw [e1, e2] at a3
  have a4 : (j₁ 0).re ^ 4 = (j₂ 0).re ^ 4 := by exact_mod_cast a3
  exact (pow_left_inj₀ hj₁.pos.le hj₂.pos.le (by norm_num)).1 a4

end RoundLean.Assembly.Images
