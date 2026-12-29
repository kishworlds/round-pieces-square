/-
Transitions between flat charts (they are `z ↦ ε z + b` with `ε^6 = 1`), and the lattice seen by a flat chart.
Main definitions: `FlatMap`, `ModelChart`, `latt`, `band`, `Devel`, `surfLatt`.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import RoundLean.Gadgets.Cone

open Metric Set Filter Topology

namespace RoundLean

/-! ### sixth roots of unity -/

theorem sixth_finite : {v : ℂ | v ^ 6 = 1}.Finite :=
  (Polynomial.nthRootsFinset 6 (1:ℂ)).finite_toSet.subset fun v hv => by
    simpa [Polynomial.mem_nthRootsFinset (show 0 < 6 by norm_num)] using hv

theorem sixth_const {s : Set ℂ} (hs : IsPreconnected s) {v : ℂ → ℂ} (hv : ContinuousOn v s) (h : ∀ z ∈ s, v z ^ 6 = 1)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : v x = v y :=
  hs.constant_of_mapsTo sixth_finite.isDiscrete hv h hx hy

theorem sixth_ne {v : ℂ} (h : v ^ 6 = 1) : v ≠ 0 := by rintro rfl; norm_num at h

theorem sixth_norm {v : ℂ} (h : v ^ 6 = 1) : ‖v‖ = 1 := by
  have : ‖v‖ ^ 6 = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by norm_num)).1 this

/-! ### a holomorphic map with non-zero derivative has a local inverse -/

theorem exists_local_inverse {χ : ℂ → ℂ} {U : Set ℂ} {t : ℂ} (hU : IsOpen U) (hχ : DifferentiableOn ℂ χ U) (ht : t ∈ U)
    (hd : deriv χ t ≠ 0) : ∃ W : ℂ → ℂ, W (χ t) = t ∧
      (∀ᶠ w in 𝓝 (χ t), χ (W w) = w ∧ W w ∈ U ∧ deriv χ (W w) ≠ 0 ∧ HasDerivAt W (deriv χ (W w))⁻¹ w) ∧
      ∀ᶠ z in 𝓝 t, W (χ z) = z := by
  have hs : HasStrictDerivAt χ (deriv χ t) t := (hχ.analyticAt (hU.mem_nhds ht)).hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv hd
  let e := hs'.toOpenPartialHomeomorph χ
  have he : ∀ z, e z = χ z := fun z => rfl
  have hsrc : t ∈ e.source := hs'.mem_toOpenPartialHomeomorph_source
  have htgt : χ t ∈ e.target := by rw [← he]; exact e.map_source hsrc
  have hW : e.symm (χ t) = t := by rw [← he]; exact e.left_inv hsrc
  have hcont : ContinuousAt e.symm (χ t) := e.symm.continuousAt htgt
  have hdc : ContinuousOn (deriv χ) U := (hχ.deriv hU).continuousOn
  refine ⟨e.symm, hW, ?_, ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 t, z ∈ U ∧ deriv χ z ≠ 0 :=
      (hU.eventually_mem ht).and ((hdc.continuousAt (hU.mem_nhds ht)).eventually_ne hd)
    have h2 : ∀ᶠ w in 𝓝 (χ t), e.symm w ∈ U ∧ deriv χ (e.symm w) ≠ 0 := by
      rw [← hW] at h1; exact hcont.eventually h1
    filter_upwards [h2, e.open_target.mem_nhds htgt] with w hw hwt
    exact ⟨e.right_inv hwt, hw.1, hw.2,
      e.hasDerivAt_symm hwt hw.2 ((hχ.differentiableAt (hU.mem_nhds hw.1)).hasDerivAt)⟩
  · filter_upwards [e.open_source.mem_nhds hsrc] with z hz
    exact e.left_inv hz

/-! ### transitions -/

/-- `χ` is a flat map for `R` on the open set `U`: holomorphic with `(χ')⁶ · R(χ) = 1` -/
structure FlatMap (R : ℂ → ℂ) (U : Set ℂ) (χ : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  diff : DifferentiableOn ℂ χ U
  flat : ∀ z ∈ U, deriv χ z ^ 6 * R (χ z) = 1

theorem FlatMap.deriv_ne {R : ℂ → ℂ} {U : Set ℂ} {χ : ℂ → ℂ} (h : FlatMap R U χ) {z : ℂ} (hz : z ∈ U) : deriv χ z ≠ 0 := by
  intro h0; have := h.flat z hz; rw [h0] at this; norm_num at this

theorem FlatMap.mono {R : ℂ → ℂ} {U V : Set ℂ} {χ : ℂ → ℂ} (h : FlatMap R U χ) (hV : IsOpen V) (hVU : V ⊆ U) :
    FlatMap R V χ := ⟨hV, h.diff.mono hVU, fun z hz => h.flat z (hVU hz)⟩

/-- **transition of flat maps**: two flat maps with a common value differ by a rotation by a sixth root of unity and a translation, wherever both
are defined.  Nothing is assumed about `R`. -/
theorem flat_transition {R : ℂ → ℂ} {U U' : Set ℂ} {χ χ' : ℂ → ℂ} (h : FlatMap R U χ) (h' : FlatMap R U' χ')
    (hc : Convex ℝ U) (hc' : Convex ℝ U') {t t' : ℂ} (ht : t ∈ U) (ht' : t' ∈ U') (e : χ t = χ' t') :
    ∃ ε : ℂ, ε ^ 6 = 1 ∧ ∀ z ∈ U, t' + ε * (z - t) ∈ U' → χ z = χ' (t' + ε * (z - t)) := by
  obtain ⟨W, hW0, hW, -⟩ := exists_local_inverse h'.isOpen h'.diff ht' (h'.deriv_ne ht')
  rw [← e] at hW0 hW
  have hχt : ContinuousAt χ t := (h.diff.differentiableAt (h.isOpen.mem_nhds ht)).continuousAt
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((h.isOpen.eventually_mem ht).and (hχt.eventually hW))
  set g : ℂ → ℂ := fun z => W (χ z) with hg
  have hgd : ∀ z ∈ ball t r, HasDerivAt g ((deriv χ' (g z))⁻¹ * deriv χ z) z := fun z hz =>
    (hB z hz).2.2.2.2.comp z ((h.diff.differentiableAt (h.isOpen.mem_nhds (hB z hz).1)).hasDerivAt)
  have hgD : DifferentiableOn ℂ g (ball t r) := fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
  have h6 : ∀ z ∈ ball t r, deriv g z ^ 6 = 1 := by
    intro z hz
    obtain ⟨hzU, h1, h2, h3, -⟩ := hB z hz
    have e1 := h.flat z hzU
    have e2 := h'.flat (W (χ z)) h2
    rw [h1] at e2
    rw [(hgd z hz).deriv, mul_pow, inv_pow]
    have hR : R (χ z) ≠ 0 := by intro h0; rw [h0] at e1; simp at e1
    have h4 : deriv χ' (W (χ z)) ^ 6 ≠ 0 := pow_ne_zero _ h3
    have : deriv χ z ^ 6 = deriv χ' (W (χ z)) ^ 6 := mul_right_cancel₀ hR (e1.trans e2.symm)
    simp only [hg]
    rw [this, inv_mul_cancel₀ h4]
  have hpc : IsPreconnected (ball t r) := (convex_ball t r).isPreconnected
  have ht0 : t ∈ ball t r := mem_ball_self hr
  set ε := deriv g t with hε
  have hconst : ∀ z ∈ ball t r, g z = t' + ε * (z - t) := by
    intro z hz
    have hd : ∀ z ∈ ball t r, HasDerivAt (fun z => g z - ε * z) 0 z := by
      intro z hz
      have h1 : HasDerivAt (fun z => g z - ε * z) (deriv g z - ε * 1) z :=
        ((hgD.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).sub ((hasDerivAt_id z).const_mul ε)
      have h2 : deriv g z = ε := sixth_const hpc (hgD.deriv isOpen_ball).continuousOn h6 hz ht0
      rwa [h2, mul_one, sub_self] at h1
    have := isOpen_ball.is_const_of_deriv_eq_zero hpc
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz ht0
    have h3 : g t = t' := hW0
    simp only [h3] at this
    linear_combination this
  refine ⟨ε, h6 t ht0, fun z hz hz' => ?_⟩
  have hτ : Continuous fun z : ℂ => t' + ε * (z - t) := by fun_prop
  have hVo : IsOpen (U ∩ (fun z : ℂ => t' + ε * (z - t)) ⁻¹' U') := h.isOpen.inter (h'.isOpen.preimage hτ)
  have hVc : Convex ℝ (U ∩ (fun z : ℂ => t' + ε * (z - t)) ⁻¹' U') := by
    apply hc.inter
    intro x hx y hy a b ha hb hab
    have := hc' hx hy ha hb hab
    simp only [mem_preimage, Complex.real_smul] at this ⊢
    have hab' : (a:ℂ) + b = 1 := by exact_mod_cast hab
    convert this using 1
    linear_combination (ε * t - t') * hab'
  have hA : AnalyticOnNhd ℂ χ (U ∩ (fun z : ℂ => t' + ε * (z - t)) ⁻¹' U') :=
    (h.diff.mono inter_subset_left).analyticOnNhd hVo
  have hA' : AnalyticOnNhd ℂ (fun z => χ' (t' + ε * (z - t))) (U ∩ (fun z : ℂ => t' + ε * (z - t)) ⁻¹' U') := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    exact h'.diff.comp (by fun_prop) fun z hz => hz.2
  refine hA.eqOn_of_preconnected_of_eventuallyEq hA' hVc.isPreconnected (z₀ := t) ⟨ht, by simpa using ht'⟩ ?_ ⟨hz, hz'⟩
  filter_upwards [ball_mem_nhds t hr] with z hz
  rw [← hconst z hz]
  exact (hB z hz).2.1.symm

/-! ### walls -/

/-- a flat chart on a model `M` (plane, half-plane, wedge: any convex open set), seen in the window `B`: continuous up to the
walls, flat inside, the inside goes into the open disk and the walls go to the circle -/
structure ModelChart (R : ℂ → ℂ) (M B : Set ℂ) (χ : ℂ → ℂ) : Prop where
  openM : IsOpen M
  convM : Convex ℝ M
  openB : IsOpen B
  convB : Convex ℝ B
  cont : ContinuousOn χ (closure M ∩ B)
  diff : DifferentiableOn ℂ χ (M ∩ B)
  flat : ∀ z ∈ M ∩ B, deriv χ z ^ 6 * R (χ z) = 1
  inner : ∀ z ∈ M ∩ B, ‖χ z‖ < 1
  wall : ∀ z ∈ frontier M ∩ B, ‖χ z‖ = 1

theorem ModelChart.flatMap {R : ℂ → ℂ} {M B : Set ℂ} {χ : ℂ → ℂ} (h : ModelChart R M B χ) : FlatMap R (M ∩ B) χ :=
  ⟨h.openM.inter h.openB, h.diff, h.flat⟩

theorem affine_segment {t t' ε z x : ℂ} (hx : x ∈ segment ℝ t z) :
    t' + ε * (x - t) ∈ segment ℝ t' (t' + ε * (z - t)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨a, b, ha, hb, hab, ?_⟩
  have hab' : (a:ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  linear_combination (t' - ε * t) * hab'

/-- inside points go to inside points, as long as both windows see them -/
theorem wall_match {R R' : ℂ → ℂ} {M B M' B' : Set ℂ} {χ χ' : ℂ → ℂ} (h : ModelChart R M B χ) (h' : ModelChart R' M' B' χ')
    {t t' ε : ℂ} (ht : t ∈ M ∩ B) (ht' : t' ∈ M' ∩ B')
    (he : ∀ z ∈ M ∩ B, t' + ε * (z - t) ∈ M' ∩ B' → χ z = χ' (t' + ε * (z - t)))
    {z : ℂ} (hz : z ∈ M ∩ B) (hz' : t' + ε * (z - t) ∈ B') : t' + ε * (z - t) ∈ M' := by
  set τ : ℂ → ℂ := fun z => t' + ε * (z - t) with hτ
  have hτc : Continuous τ := by fun_prop
  have hseg : segment ℝ t z ⊆ M ∩ B := (h.convM.inter h.convB).segment_subset ht hz
  have hseg' : ∀ x ∈ segment ℝ t z, τ x ∈ B' := fun x hx =>
    h'.convB.segment_subset ht'.2 hz' (affine_segment hx)
  have key : segment ℝ t z ⊆ τ ⁻¹' M' := by
    apply (convex_segment t z).isPreconnected.subset_of_closure_inter_subset (h'.openM.preimage hτc)
    · exact ⟨t, left_mem_segment ℝ t z, by simpa [hτ] using ht'.1⟩
    · rintro x ⟨hx, hxs⟩
      by_contra hxM
      have hcl : τ x ∈ closure M' :=
        closure_mono (image_preimage_subset τ M') (image_closure_subset_closure_image hτc ⟨x, hx, rfl⟩)
      have hfr : τ x ∈ frontier M' ∩ B' := ⟨⟨hcl, by rwa [h'.openM.interior_eq]⟩, hseg' x hxs⟩
      have hN : (M ∩ B) ∩ τ ⁻¹' B' ∈ 𝓝 x :=
        ((h.openM.inter h.openB).inter (h'.openB.preimage hτc)).mem_nhds ⟨hseg hxs, hseg' x hxs⟩
      have hne : (𝓝[τ ⁻¹' M'] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
      have hev : ∀ᶠ y in 𝓝[τ ⁻¹' M'] x, τ y ∈ M' ∧ y ∈ M ∩ B ∧ τ y ∈ B' := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with y h1 h2
        exact ⟨h1, h2.1, h2.2⟩
      have h1 : Tendsto χ (𝓝[τ ⁻¹' M'] x) (𝓝 (χ x)) :=
        ((h.diff.continuousOn.continuousAt ((h.openM.inter h.openB).mem_nhds (hseg hxs))).tendsto).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun y => χ' (τ y)) (𝓝[τ ⁻¹' M'] x) (𝓝 (χ' (τ x))) := by
        refine (h'.cont (τ x) ⟨hcl, hfr.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact hτc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [hev] with y hy
          exact ⟨subset_closure hy.1, hy.2.2⟩
      have h3 : χ x = χ' (τ x) := by
        refine tendsto_nhds_unique (h1.congr' ?_) h2
        filter_upwards [hev] with y hy
        exact he y hy.2.1 ⟨hy.1, hy.2.2⟩
      have h4 := h.inner x (hseg hxs)
      rw [h3, h'.wall _ hfr] at h4
      exact lt_irrefl _ h4
  exact key (right_mem_segment ℝ t z)

/-- the transition between two model charts, up to and including the walls -/
theorem chart_transition {R : ℂ → ℂ} {M B M' B' : Set ℂ} {χ χ' : ℂ → ℂ} (h : ModelChart R M B χ)
    (h' : ModelChart R M' B' χ') {t t' : ℂ} (ht : t ∈ M ∩ B) (ht' : t' ∈ M' ∩ B') (e : χ t = χ' t') :
    ∃ ε : ℂ, ε ^ 6 = 1 ∧ ∀ z ∈ closure M ∩ B, t' + ε * (z - t) ∈ B' →
      t' + ε * (z - t) ∈ closure M' ∧ χ z = χ' (t' + ε * (z - t)) ∧ (z ∈ M ↔ t' + ε * (z - t) ∈ M') := by
  obtain ⟨ε, h6, he⟩ := flat_transition h.flatMap h'.flatMap (h.convM.inter h.convB) (h'.convM.inter h'.convB) ht ht' e
  have hε := sixth_ne h6
  refine ⟨ε, h6, fun z hz hz' => ?_⟩
  set τ : ℂ → ℂ := fun z => t' + ε * (z - t) with hτ
  have hτc : Continuous τ := by fun_prop
  have hop : openSegment ℝ t z ⊆ M := by
    have := h.convM.openSegment_interior_closure_subset_interior (by rw [h.openM.interior_eq]; exact ht.1) hz.1
    rwa [h.openM.interior_eq] at this
  have hsB : segment ℝ t z ⊆ B := h.convB.segment_subset ht.2 hz.2
  have hsB' : ∀ x ∈ segment ℝ t z, τ x ∈ B' := fun x hx => h'.convB.segment_subset ht'.2 hz' (affine_segment hx)
  have hopτ : ∀ x ∈ openSegment ℝ t z, τ x ∈ M' := fun x hx =>
    wall_match h h' ht ht' he ⟨hop hx, hsB (openSegment_subset_segment ℝ t z hx)⟩
      (hsB' x (openSegment_subset_segment ℝ t z hx))
  have hclo : segment ℝ t z ⊆ closure (openSegment ℝ t z) := segment_subset_closure_openSegment
  have hsM : segment ℝ t z ⊆ closure M := hclo.trans (closure_mono hop)
  have hsM' : ∀ x ∈ segment ℝ t z, τ x ∈ closure M' := fun x hx =>
    closure_mono (image_subset_iff.2 hopτ) (image_closure_subset_closure_image hτc ⟨x, hclo hx, rfl⟩)
  have hzs := right_mem_segment ℝ t z
  refine ⟨hsM' z hzs, ?_, fun hzM => wall_match h h' ht ht' he ⟨hzM, hz.2⟩ hz', fun hzM' => ?_⟩
  · have hE : EqOn χ (fun x => χ' (τ x)) (openSegment ℝ t z) := fun x hx =>
      he x ⟨hop hx, hsB (openSegment_subset_segment ℝ t z hx)⟩ ⟨hopτ x hx, hsB' x (openSegment_subset_segment ℝ t z hx)⟩
    exact hE.of_subset_closure (h.cont.mono fun x hx => ⟨hsM hx, hsB hx⟩)
      (h'.cont.comp hτc.continuousOn fun x hx => ⟨hsM' x hx, hsB' x hx⟩) (openSegment_subset_segment ℝ t z) hclo hzs
  · -- the inverse transition
    have inv : ∀ w, t + ε⁻¹ * (t' + ε * (w - t) - t') = w := by intro w; field_simp; ring
    have inv' : ∀ w, t' + ε * (t + ε⁻¹ * (w - t') - t) = w := by intro w; field_simp; ring
    have := wall_match (ε := ε⁻¹) h' h ht' ht (fun w hw hw' => by
      have := he _ hw' (by rw [inv']; exact hw)
      rw [inv'] at this; exact this.symm) ⟨hzM', hz'⟩ (by simp only [hτ, inv]; exact hz.2)
    simpa only [inv] using this

/-! ### the lattice -/

theorem zeta_sq : zeta * zeta = zeta - 1 := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp [zeta]; linear_combination (-1 / 4 : ℝ) * h3
  · simp [zeta]; ring

theorem zeta_primitive : IsPrimitiveRoot zeta 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have e : zeta = Complex.exp (2 * Real.pi * Complex.I / (6:ℕ)) := by
    rw [zeta_exp]; congr 1; push_cast; ring
  rwa [e]

theorem sixth_eq_pow {v : ℂ} (h : v ^ 6 = 1) : ∃ i < 6, zeta ^ i = v := zeta_primitive.eq_pow_of_pow_eq_one h

/-- the lattice `δ ℤ[ζ]` -/
def latt (δ : ℝ) : AddSubgroup ℂ where
  carrier := {z | ∃ u v : ℤ, z = δ * (u + v * zeta)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by push_cast; ring⟩

theorem mem_latt {δ : ℝ} {z : ℂ} : z ∈ latt δ ↔ ∃ u v : ℤ, z = δ * (u + v * zeta) := Iff.rfl

theorem latt_zeta {δ : ℝ} {z : ℂ} (h : z ∈ latt δ) : zeta * z ∈ latt δ := by
  obtain ⟨u, v, rfl⟩ := h
  exact ⟨-v, u + v, by push_cast; linear_combination (δ * v : ℂ) * zeta_sq⟩

theorem latt_unit {δ : ℝ} {v z : ℂ} (hv : v ^ 6 = 1) (h : z ∈ latt δ) : v * z ∈ latt δ := by
  obtain ⟨i, -, rfl⟩ := sixth_eq_pow hv
  clear hv
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ', mul_assoc]; exact latt_zeta ih

theorem latt_unit_iff {δ : ℝ} {v z : ℂ} (hv : v ^ 6 = 1) : v * z ∈ latt δ ↔ z ∈ latt δ := by
  refine ⟨fun h => ?_, latt_unit hv⟩
  have := latt_unit (v := v⁻¹) (by rw [inv_pow, hv, inv_one]) h
  rwa [inv_mul_cancel_left₀ (sixth_ne hv)] at this

/-! ### the development -/

/-- the horizontal band number `k` between the heights of `a k` and `a (k+1)`; the last one, `k = M`, has no top -/
def band (a : ℕ → ℂ) (M k : ℕ) : Set ℂ := {z | (a k).im ≤ z.im ∧ (k < M → z.im ≤ (a (k + 1)).im)}

/-- a development of a flat surface: `a 0` is the last corner `x_m` on the real axis, `a 1, …, a M` are the cone points; on the
band `k`, `f k` is a branch of the sixth root of `R` and `G k` is its primitive that vanishes at `a k`; crossing the height of
`a (k+1)` from below, nothing changes on the right of `a (k+1)`, and on the left `f` is multiplied by `ζ` -/
structure Devel (M : ℕ) (a : ℕ → ℂ) (R : ℂ → ℂ) (f G : ℕ → ℂ → ℂ) : Prop where
  im0 : (a 0).im = 0
  mono : ∀ k < M, (a k).im < (a (k + 1)).im
  cont : ∀ k ≤ M, ContinuousOn (f k) (band a M k ∩ {z | 0 < z.im})
  six : ∀ k ≤ M, ∀ z ∈ band a M k, 0 < z.im → f k z ^ 6 = R z
  right : ∀ k < M, ∀ z : ℂ, z.im = (a (k + 1)).im → (a (k + 1)).re ≤ z.re → f (k + 1) z = f k z
  left : ∀ k < M, ∀ z : ℂ, z.im = (a (k + 1)).im → z.re ≤ (a (k + 1)).re → f (k + 1) z = zeta * f k z
  prim : ∀ k ≤ M, ∀ z ∈ band a M k, ∀ w ∈ band a M k, G k w - G k z = ∫ t in (0:ℝ)..1, f k (z + t * (w - z)) * (w - z)
  base : ∀ k ≤ M, G k (a k) = 0

namespace Devel
variable {M : ℕ} {a : ℕ → ℂ} {R : ℂ → ℂ} {f G : ℕ → ℂ → ℂ}

theorem im_lt (D : Devel M a R f G) {i j : ℕ} (hij : i < j) (hj : j ≤ M) : (a i).im < (a j).im := by
  induction j, hij using Nat.le_induction with
  | base => exact D.mono i hj
  | succ j hij ih => exact (ih (by omega)).trans (D.mono j hj)

/-- the bands cover the closed upper half plane -/
theorem exists_band (D : Devel M a R f G) {z : ℂ} (hz : 0 ≤ z.im) : ∃ k ≤ M, z ∈ band a M k := by
  classical
  let k := Nat.findGreatest (fun k => (a k).im ≤ z.im) M
  have hk : (a k).im ≤ z.im :=
    Nat.findGreatest_spec (P := fun k => (a k).im ≤ z.im) (Nat.zero_le M) (by show (a 0).im ≤ z.im; rw [D.im0]; exact hz)
  refine ⟨k, Nat.findGreatest_le M, hk, fun hkM => ?_⟩
  by_contra hcon
  exact Nat.findGreatest_is_greatest (P := fun k => (a k).im ≤ z.im) (Nat.lt_succ_self k) hkM (not_le.1 hcon).le

theorem convex_band (a : ℕ → ℂ) (M k : ℕ) : Convex ℝ (band a M k) := by
  intro x hx y hy s t hs ht hst
  have ht' : t = 1 - s := by linarith
  subst ht'
  constructor
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hs, mul_le_mul_of_nonneg_left hy.1 ht]
  · intro hk
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 hk) hs, mul_le_mul_of_nonneg_left (hy.2 hk) ht]

theorem isClosed_band (a : ℕ → ℂ) (M k : ℕ) : IsClosed (band a M k) := by
  by_cases h : k < M
  · have : band a M k = {z | (a k).im ≤ z.im} ∩ {z | z.im ≤ (a (k + 1)).im} := by ext z; simp [band, h]
    rw [this]
    exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)
  · have : band a M k = {z | (a k).im ≤ z.im} := by ext z; simp [band, h]
    rw [this]; exact isClosed_le continuous_const Complex.continuous_im

theorem line_mem (D : Devel M a R f G) {k : ℕ} (hk : k < M) {w : ℂ} (hw : w.im = (a (k + 1)).im) :
    w ∈ band a M k ∧ w ∈ band a M (k + 1) :=
  ⟨⟨by rw [hw]; exact (D.mono k hk).le, fun _ => hw.le⟩, ⟨hw.ge, fun h => by rw [hw]; exact (D.mono (k + 1) h).le⟩⟩

/-- crossing a horizontal line on the right: `G_k = J_k + G_{k+1}` -/
theorem cross_right (D : Devel M a R f G) {k : ℕ} (hk : k < M) {z : ℂ} (hz : z.im = (a (k + 1)).im)
    (hr : (a (k + 1)).re ≤ z.re) : G k z = G k (a (k + 1)) + G (k + 1) z := by
  have h1 := D.prim k hk.le _ (D.line_mem hk rfl).1 z (D.line_mem hk hz).1
  have h2 := D.prim (k + 1) hk _ (D.line_mem hk rfl).2 z (D.line_mem hk hz).2
  rw [D.base (k + 1) hk, sub_zero] at h2
  have h3 : (∫ t in (0:ℝ)..1, f (k + 1) (a (k + 1) + t * (z - a (k + 1))) * (z - a (k + 1)))
      = ∫ t in (0:ℝ)..1, f k (a (k + 1) + t * (z - a (k + 1))) * (z - a (k + 1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : 0 ≤ z.re - (a (k + 1)).re := by linarith
    simp only
    rw [D.right k hk _ (by simp [hz]) (by simp; exact mul_nonneg ht.1 hd)]
  rw [h2, h3, ← h1]; ring

/-- crossing a horizontal line on the left: `G_{k+1} = ζ (G_k - J_k)` -/
theorem cross_left (D : Devel M a R f G) {k : ℕ} (hk : k < M) {z : ℂ} (hz : z.im = (a (k + 1)).im)
    (hr : z.re ≤ (a (k + 1)).re) : G (k + 1) z = zeta * (G k z - G k (a (k + 1))) := by
  have h1 := D.prim k hk.le _ (D.line_mem hk rfl).1 z (D.line_mem hk hz).1
  have h2 := D.prim (k + 1) hk _ (D.line_mem hk rfl).2 z (D.line_mem hk hz).2
  rw [D.base (k + 1) hk, sub_zero] at h2
  rw [h2, h1, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hd : z.re - (a (k + 1)).re ≤ 0 := by linarith
  simp only
  rw [D.left k hk _ (by simp [hz]) (by simp; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hd)]
  ring

end Devel

/-- the position of `z`, corrected by the developed position of its image `ξ z`: `z - v⁻¹ G_k(ξ z)` with
`v = f_k(ξ z) ξ'(z)`, a sixth root of unity -/
noncomputable def offset (f G : ℕ → ℂ → ℂ) (ξ : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ := z - (f k (ξ z) * deriv ξ z)⁻¹ * G k (ξ z)

section offset
variable {M : ℕ} {a : ℕ → ℂ} {R : ℂ → ℂ} {f G : ℕ → ℂ → ℂ} {U : Set ℂ} {ξ : ℂ → ℂ} {δ : ℝ}

theorem unit_pow (D : Devel M a R f G) (h : FlatMap R U ξ) {z : ℂ} (hz : z ∈ U) (him : 0 < (ξ z).im) {k : ℕ} (hk : k ≤ M)
    (hb : ξ z ∈ band a M k) : (f k (ξ z) * deriv ξ z) ^ 6 = 1 := by
  rw [mul_pow, D.six k hk _ hb him, mul_comm]; exact h.flat z hz

/-- the offset does not depend on the band, modulo the lattice: neighbours -/
theorem offset_succ (D : Devel M a R f G) (hJ : ∀ k < M, G k (a (k + 1)) ∈ latt δ) (h : FlatMap R U ξ) {z : ℂ} (hz : z ∈ U)
    (him : 0 < (ξ z).im) {k : ℕ} (hk : k < M) (hb : ξ z ∈ band a M k) (hb' : ξ z ∈ band a M (k + 1)) :
    offset f G ξ (k + 1) z - offset f G ξ k z ∈ latt δ := by
  have hl : (ξ z).im = (a (k + 1)).im := le_antisymm (hb.2 hk) hb'.1
  have hv := unit_pow D h hz him hk.le hb
  have hv' : (f k (ξ z) * deriv ξ z)⁻¹ ^ 6 = 1 := by rw [inv_pow, hv, inv_one]
  have hmem := latt_unit hv' (hJ k hk)
  rcases le_total (a (k + 1)).re (ξ z).re with hr | hr
  · have : offset f G ξ (k + 1) z - offset f G ξ k z = (f k (ξ z) * deriv ξ z)⁻¹ * G k (a (k + 1)) := by
      unfold offset
      rw [D.right k hk _ hl hr, D.cross_right hk hl hr]; ring
    rwa [this]
  · have h0 : zeta ≠ 0 := sixth_ne zeta_primitive.pow_eq_one
    have : offset f G ξ (k + 1) z - offset f G ξ k z = (f k (ξ z) * deriv ξ z)⁻¹ * G k (a (k + 1)) := by
      unfold offset
      rw [D.left k hk _ hl hr, D.cross_left hk hl hr, mul_assoc zeta, mul_inv zeta]
      linear_combination (-(f k (ξ z) * deriv ξ z)⁻¹ * (G k (ξ z) - G k (a (k + 1)))) * inv_mul_cancel₀ h0
    rwa [this]

theorem offset_band (D : Devel M a R f G) (hJ : ∀ k < M, G k (a (k + 1)) ∈ latt δ) (h : FlatMap R U ξ) {z : ℂ} (hz : z ∈ U)
    (him : 0 < (ξ z).im) {k k' : ℕ} (hk : k ≤ M) (hk' : k' ≤ M) (hb : ξ z ∈ band a M k) (hb' : ξ z ∈ band a M k') :
    offset f G ξ k z - offset f G ξ k' z ∈ latt δ := by
  have adj : ∀ {i j : ℕ}, i < j → j ≤ M → ξ z ∈ band a M i → ξ z ∈ band a M j → j = i + 1 := by
    intro i j hij hj hi hj'
    by_contra hne
    have h1 := D.im_lt (show i + 1 < j by omega) hj
    have h2 := hi.2 (by omega)
    have h3 := hj'.1
    linarith
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · obtain rfl := adj hlt hk' hb hb'
    rw [← neg_sub]; exact neg_mem (offset_succ D hJ h hz him hk' hb hb')
  · rw [sub_self]; exact zero_mem _
  · obtain rfl := adj hlt hk hb' hb
    exact offset_succ D hJ h hz him hk hb' hb

/-- the offset is locally constant as long as the image stays in one band -/
theorem offset_local (D : Devel M a R f G) (h : FlatMap R U ξ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (him : 0 < (ξ z₀).im) {k : ℕ}
    (hk : k ≤ M) (hb : ξ z₀ ∈ band a M k) :
    ∀ᶠ z in 𝓝 z₀, ξ z ∈ band a M k → offset f G ξ k z = offset f G ξ k z₀ := by
  obtain ⟨W, hW0, hW, hWl⟩ := exists_local_inverse h.isOpen h.diff hz₀ (h.deriv_ne hz₀)
  have hpos : ∀ᶠ w in 𝓝 (ξ z₀), 0 < w.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hW.and hpos)
  set s := ball (ξ z₀) r ∩ band a M k with hs
  have hsc : Convex ℝ s := (convex_ball _ r).inter (Devel.convex_band a M k)
  have h0s : ξ z₀ ∈ s := ⟨mem_ball_self hr, hb⟩
  have hWd : DifferentiableOn ℂ W (ball (ξ z₀) r) := fun w hw => (hB w hw).1.2.2.2.differentiableAt.differentiableWithinAt
  have hdc : ContinuousOn (deriv ξ) U := (h.diff.deriv h.isOpen).continuousOn
  have hfc : ContinuousOn (f k) s := (D.cont k hk).mono fun w hw => ⟨hw.2, (hB w hw.1).2⟩
  set v : ℂ → ℂ := fun w => f k w * deriv ξ (W w) with hv
  have hvc : ContinuousOn v s :=
    hfc.mul (hdc.comp (hWd.continuousOn.mono inter_subset_left) fun w hw => (hB w hw.1).1.2.1)
  have hv6 : ∀ w ∈ s, v w ^ 6 = 1 := by
    intro w hw
    have h1 := unit_pow D h (hB w hw.1).1.2.1 (by rw [(hB w hw.1).1.1]; exact (hB w hw.1).2) hk
      (by rw [(hB w hw.1).1.1]; exact hw.2)
    rwa [(hB w hw.1).1.1] at h1
  have hvv : ∀ w ∈ s, v w = v (ξ z₀) := fun w hw => sixth_const hsc.isPreconnected hvc hv6 hw h0s
  have hv0 : v (ξ z₀) ≠ 0 := sixth_ne (hv6 _ h0s)
  have hG : ∀ w ∈ s, G k w - G k (ξ z₀) = v (ξ z₀) * (W w - z₀) := by
    intro w hw
    have hγ : ∀ t ∈ Icc (0:ℝ) 1, ξ z₀ + t * (w - ξ z₀) ∈ s := by
      intro t ht
      have := hsc.add_smul_sub_mem h0s hw ht
      simpa [Complex.real_smul] using this
    rw [D.prim k hk _ hb _ hw.2]
    have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => v (ξ z₀) * W (ξ z₀ + t * (w - ξ z₀)))
        (f k (ξ z₀ + t * (w - ξ z₀)) * (w - ξ z₀)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hm := hγ t ht
      have h1 : HasDerivAt (fun t : ℝ => ξ z₀ + (t:ℂ) * (w - ξ z₀)) (w - ξ z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - ξ z₀)).const_add (ξ z₀)
      have h2 := ((hB _ hm.1).1.2.2.2.scomp t h1).const_mul (v (ξ z₀))
      have h3 : f k (ξ z₀ + t * (w - ξ z₀)) = v (ξ z₀) * (deriv ξ (W (ξ z₀ + t * (w - ξ z₀))))⁻¹ := by
        rw [← hvv _ hm, hv]; simp only
        rw [mul_assoc, mul_inv_cancel₀ (hB _ hm.1).1.2.2.1, mul_one]
      rw [h3]
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]; ring
    have hint : IntervalIntegrable (fun t : ℝ => f k (ξ z₀ + t * (w - ξ z₀)) * (w - ξ z₀)) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (hfc.comp (by fun_prop) hγ).mul continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [hW0]; ring
  have hξc : ContinuousAt ξ z₀ := (h.diff.differentiableAt (h.isOpen.mem_nhds hz₀)).continuousAt
  filter_upwards [hWl, hξc.eventually (ball_mem_nhds _ hr)] with z hz1 hz2 hz3
  have hzs : ξ z ∈ s := ⟨hz2, hz3⟩
  have e1 := hvv _ hzs
  have e2 := hG _ hzs
  have e3 : f k (ξ z) * deriv ξ z = v (ξ z₀) := by rw [← e1, hv]; simp only [hz1]
  have e4 : f k (ξ z₀) * deriv ξ z₀ = v (ξ z₀) := by rw [hv]; simp only [hW0]
  unfold offset
  rw [e3, e4, eq_add_of_sub_eq e2, hz1]
  field_simp; ring

/-- **the lattice in a flat chart**: if the steps `J_k = G_k(a_{k+1})` of the development are in the lattice, then a flat map `ξ` of a connected open set
into the upper half plane sees the lattice at a constant offset `c` -/
theorem offset_const (D : Devel M a R f G) (hJ : ∀ k < M, G k (a (k + 1)) ∈ latt δ) (h : FlatMap R U ξ)
    (hU : IsPreconnected U) (him : ∀ z ∈ U, 0 < (ξ z).im) :
    ∃ c : ℂ, ∀ z ∈ U, ∀ k ≤ M, ξ z ∈ band a M k → offset f G ξ k z - c ∈ latt δ := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, by simp⟩
  let P : ℂ → ℂ → Prop := fun z z' => ∀ k ≤ M, ∀ k' ≤ M, ξ z ∈ band a M k → ξ z' ∈ band a M k' →
    offset f G ξ k z - offset f G ξ k' z' ∈ latt δ
  have key : ∀ z ∈ U, ∀ z' ∈ U, P z z' := by
    intro z hz z' hz'
    refine hU.induction₂ P ?_ ?_ ?_ hz hz'
    · intro x hx
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have hξc : ContinuousAt ξ x := (h.diff.differentiableAt (h.isOpen.mem_nhds hx)).continuousAt
      have h1 : ∀ᶠ y in 𝓝 x, ∀ k ∈ Iic M, ξ y ∈ band a M k →
          ξ x ∈ band a M k ∧ offset f G ξ k y = offset f G ξ k x := by
        rw [Filter.eventually_all_finite (finite_Iic M)]
        intro k hk
        by_cases hb : ξ x ∈ band a M k
        · filter_upwards [offset_local D h hx (him x hx) hk hb] with y hy hyb
          exact ⟨hb, hy hyb⟩
        · filter_upwards [hξc.eventually ((Devel.isClosed_band a M k).isOpen_compl.mem_nhds hb)] with y hy hyb
          exact absurd hyb hy
      filter_upwards [h1] with y hy k hk k' hk' hb hb'
      obtain ⟨h2, h3⟩ := hy k' hk' hb'
      rw [h3]
      exact offset_band D hJ h hx (him x hx) hk hk' hb h2
    · intro x y w hx hy hw hxy hyw k hk k' hk' hb hb'
      obtain ⟨i, hi, hib⟩ := D.exists_band (him y hy).le
      have := add_mem (hxy k hk i hi hb hib) (hyw i hi k' hk' hib hb')
      simpa using this
    · intro x y hx hy hxy k hk k' hk' hb hb'
      rw [← neg_sub]; exact neg_mem (hxy k' hk' k hk hb' hb)
  obtain ⟨k₀, hk₀, hb₀⟩ := D.exists_band (him z₀ hz₀).le
  exact ⟨offset f G ξ k₀ z₀, fun z hz k hk hb => key z hz z₀ hz₀ k hk k₀ hk₀ hb hb₀⟩

/-- the lattice points of the development are the points of a translate of the lattice -/
theorem lattice_seen (D : Devel M a R f G) (hJ : ∀ k < M, G k (a (k + 1)) ∈ latt δ) (h : FlatMap R U ξ)
    (hU : IsPreconnected U) (him : ∀ z ∈ U, 0 < (ξ z).im) :
    ∃ c : ℂ, ∀ z ∈ U, ∀ k ≤ M, ξ z ∈ band a M k → (G k (ξ z) ∈ latt δ ↔ z - c ∈ latt δ) := by
  obtain ⟨c, hc⟩ := offset_const D hJ h hU him
  refine ⟨c, fun z hz k hk hb => ?_⟩
  have h1 := hc z hz k hk hb
  have hv := unit_pow D h hz (him z hz) hk hb
  have hv' : (f k (ξ z) * deriv ξ z)⁻¹ ^ 6 = 1 := by rw [inv_pow, hv, inv_one]
  rw [← latt_unit_iff hv']
  have e : z - c = (offset f G ξ k z - c) + (f k (ξ z) * deriv ξ z)⁻¹ * G k (ξ z) := by unfold offset; ring
  rw [e, AddSubgroup.add_mem_cancel_left _ h1]

end offset

/-! ### the disk -/

/-- the inverse of the Cayley map `(ξ-i)/(ξ+i)` -/
noncomputable def cayInv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- the sextic differential `R dξ⁶` in the coordinate of the disk -/
noncomputable def diskR (R : ℂ → ℂ) (w : ℂ) : ℂ := R (cayInv w) * deriv cayInv w ^ 6

theorem one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw

theorem cayInv_differentiableAt {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ cayInv w := by
  unfold cayInv
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.I * (1 + w)) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w := by fun_prop
  exact h1.div h2 (one_sub_ne hw)

theorem cayInv_im {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayInv w).im := by
  have h0 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 (one_sub_ne hw)
  have h1 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have : (cayInv w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    unfold cayInv
    rw [Complex.div_im, ← sub_div]
    congr 1
    rw [Complex.normSq_apply]; simp; ring
  rw [this]; exact div_pos (by linarith) h0

/-- a flat map into the open disk is a flat map into the upper half plane -/
theorem FlatMap.cayley {R : ℂ → ℂ} {U : Set ℂ} {χ : ℂ → ℂ} (h : FlatMap (diskR R) U χ) (hd : ∀ z ∈ U, ‖χ z‖ < 1) :
    FlatMap R U fun z => cayInv (χ z) := by
  refine ⟨h.isOpen, fun z hz => ((cayInv_differentiableAt (hd z hz)).comp z
    (h.diff.differentiableAt (h.isOpen.mem_nhds hz))).differentiableWithinAt, fun z hz => ?_⟩
  have := (cayInv_differentiableAt (hd z hz)).hasDerivAt.comp z (h.diff.differentiableAt (h.isOpen.mem_nhds hz)).hasDerivAt
  have e : deriv (fun z => cayInv (χ z)) z = deriv cayInv (χ z) * deriv χ z := this.deriv
  rw [e, ← h.flat z hz, diskR]; ring

/-- the lattice points of the surface, as a set of points of the open disk -/
def surfLatt (M : ℕ) (a : ℕ → ℂ) (G : ℕ → ℂ → ℂ) (δ : ℝ) : Set ℂ :=
  {p | ‖p‖ < 1 ∧ ∃ k ≤ M, cayInv p ∈ band a M k ∧ G k (cayInv p) ∈ latt δ}

/-- every flat chart of the disk sees `surfLatt` as a translate of the lattice; after a translation of the chart, as the lattice -/
theorem surfLatt_seen {M : ℕ} {a : ℕ → ℂ} {R : ℂ → ℂ} {f G : ℕ → ℂ → ℂ} {δ : ℝ} (D : Devel M a R f G)
    (hJ : ∀ k < M, G k (a (k + 1)) ∈ latt δ) {U : Set ℂ} {χ : ℂ → ℂ} (h : FlatMap (diskR R) U χ) (hU : IsPreconnected U)
    (hd : ∀ z ∈ U, ‖χ z‖ < 1) : ∃ c : ℂ, ∀ z ∈ U, (χ z ∈ surfLatt M a G δ ↔ z - c ∈ latt δ) := by
  obtain ⟨c, hc⟩ := lattice_seen D hJ (h.cayley hd) hU fun z hz => cayInv_im (hd z hz)
  refine ⟨c, fun z hz => ⟨?_, fun hzc => ?_⟩⟩
  · rintro ⟨-, k, hk, hb, hG⟩; exact (hc z hz k hk hb).1 hG
  · obtain ⟨k, hk, hb⟩ := D.exists_band (cayInv_im (hd z hz)).le
    exact ⟨hd z hz, k, hk, hb, (hc z hz k hk hb).2 hzc⟩

end RoundLean
