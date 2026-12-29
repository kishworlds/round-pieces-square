/-
The cells of the mesh around one point of the surface, as seen by a half-plane chart, do not depend on
the chart (`HalfView.unique`).  All other kinds of charts are reduced to half-plane charts in small windows.
Main definitions: `HalfSeen`, `HalfView`.
-/
import RoundLean.Mesh.PlaneChart

open Metric Set Filter Topology

namespace RoundLean

/-- the open upper half plane -/
def upH : Set ℂ := {z | 0 < z.im}

theorem closure_upH : closure upH = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
theorem frontier_upH : frontier upH = {z : ℂ | z.im = 0} := Complex.frontier_setOfPred_lt_im 0

/-! ### the image of a chart is a neighbourhood, also at the wall -/

theorem FlatMap.isOpen_image {R : ℂ → ℂ} {U : Set ℂ} {χ : ℂ → ℂ} (h : FlatMap R U χ) : IsOpen (χ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨W, -, hW, -⟩ := exists_local_inverse h.isOpen h.diff hz (h.deriv_ne hz)
  filter_upwards [hW] with w hw
  exact ⟨W w, hw.2.1, hw.1⟩

/-- near a point of the wall, the points of the open disk are values at inside points -/
theorem ModelChart.near_wall {R : ℂ → ℂ} {y : ℂ} {ρ : ℝ} {χ : ℂ → ℂ} (h : ModelChart R upH (ball y ρ) χ)
    (hi : InjOn χ (closure upH ∩ ball y ρ)) {s : ℂ} (hs : s ∈ ball y ρ) (hs0 : s.im = 0) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ball (χ s) d ∩ ball 0 1 ⊆ χ '' (upH ∩ ball y ρ ∩ ball s r) := by
  rw [closure_upH] at hi
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 isOpen_ball s hs
  set r' := min r (r₁ / 2) with hr'
  have hr0 : 0 < r' := lt_min hr (by linarith)
  have hcb : closedBall s r' ⊆ ball y ρ := (closedBall_subset_ball (by have := min_le_right r (r₁ / 2); linarith)).trans hb₁
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hcont : ContinuousOn χ ({z : ℂ | 0 ≤ z.im} ∩ ball y ρ) := by rw [← closure_upH]; exact h.cont
  set A : Set ℂ := sphere s r' ∩ {z : ℂ | 0 ≤ z.im} with hA
  set Q : Set ℂ := closedBall s r' ∩ {z : ℂ | 0 ≤ z.im} with hQ
  have hAsub : A ⊆ {z : ℂ | 0 ≤ z.im} ∩ ball y ρ := fun z hz => ⟨hz.2, hcb (sphere_subset_closedBall hz.1)⟩
  have hQsub : Q ⊆ {z : ℂ | 0 ≤ z.im} ∩ ball y ρ := fun z hz => ⟨hz.2, hcb hz.1⟩
  have hAc : IsClosed (χ '' A) := (((isCompact_sphere s r').inter_right hcl).image_of_continuousOn (hcont.mono hAsub)).isClosed
  have hQc : IsClosed (χ '' Q) := (((isCompact_closedBall s r').inter_right hcl).image_of_continuousOn (hcont.mono hQsub)).isClosed
  have hsA : χ s ∉ χ '' A := by
    rintro ⟨z, hz, e⟩
    have := hi (hAsub hz) ⟨hs0.ge, hs⟩ e
    rw [this] at hz
    have h1 := mem_sphere.1 hz.1
    rw [dist_self] at h1; linarith
  obtain ⟨d, hd, hdA⟩ := Metric.isOpen_iff.1 hAc.isOpen_compl _ hsA
  refine ⟨d, hd, ?_⟩
  set V : Set ℂ := χ '' (upH ∩ ball s r') with hV
  have hVsub : upH ∩ ball s r' ⊆ upH ∩ ball y ρ := fun z hz => ⟨hz.1, hcb (ball_subset_closedBall hz.2)⟩
  have hVo : IsOpen V := (h.flatMap.mono (h.openM.inter isOpen_ball) hVsub).isOpen_image
  have hVQ : V ⊆ χ '' Q := image_mono fun z hz => ⟨ball_subset_closedBall hz.2, (show 0 < z.im from hz.1).le⟩
  suffices key : ball (χ s) d ∩ ball 0 1 ⊆ V by
    refine key.trans (image_mono fun z hz => ⟨hVsub hz, ball_subset_ball (min_le_left _ _) hz.2⟩)
  apply ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.subset_of_closure_inter_subset hVo
  · -- the points just above `s`
    have h1 : Tendsto (fun t : ℝ => s + t * Complex.I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im} ∩ ball y ρ] s) := by
      rw [tendsto_nhdsWithin_iff]
      have h2 : Tendsto (fun t : ℝ => s + t * Complex.I) (𝓝 0) (𝓝 s) := by
        have : Continuous fun t : ℝ => s + t * Complex.I := by fun_prop
        simpa using this.tendsto 0
      refine ⟨h2.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.eventually (isOpen_ball.mem_nhds hs))] with t ht ht'
      exact ⟨by simp [hs0]; exact le_of_lt ht, ht'⟩
    have h3 := (hcont s ⟨hs0.ge, hs⟩).tendsto.comp h1
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, s + t * Complex.I ∈ ball s r' :=
      (h1.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds s hr0)
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h3.eventually (ball_mem_nhds _ hd)).and h4 |>.and self_mem_nhdsWithin).exists
    have hup : s + t * Complex.I ∈ upH := by show 0 < (s + t * Complex.I).im; simp [hs0]; exact ht3
    exact ⟨χ (s + t * Complex.I), ⟨ht1, mem_ball_zero_iff.2 (h.inner _ (hVsub ⟨hup, ht2⟩))⟩, _, ⟨hup, ht2⟩, rfl⟩
  · rintro x ⟨hx, hx1, hx2⟩
    obtain ⟨k, hk, rfl⟩ := (hQc.closure_subset_iff.2 hVQ) hx
    have hk1 : k ∉ sphere s r' := fun hk1 => hdA hx1 ⟨k, ⟨hk1, hk.2⟩, rfl⟩
    have hk2 : k ∈ ball s r' := lt_of_le_of_ne hk.1 hk1
    rcases (show 0 ≤ k.im from hk.2).eq_or_lt with h0 | h0
    · have := h.wall k ⟨by rw [frontier_upH]; exact h0.symm, hcb hk.1⟩
      rw [mem_ball_zero_iff, this] at hx2; exact absurd hx2 (lt_irrefl _)
    · exact ⟨k, ⟨h0, hk2⟩, rfl⟩

/-- if two charts meet, also on the wall, then they meet at inside points nearby -/
theorem exists_common_inside {R R' : ℂ → ℂ} {y y' : ℂ} {ρ ρ' : ℝ} {χ χ' : ℂ → ℂ} (h : ModelChart R upH (ball y ρ) χ)
    (hi : InjOn χ (closure upH ∩ ball y ρ)) (h' : ModelChart R' upH (ball y' ρ') χ') (hi' : InjOn χ' (closure upH ∩ ball y' ρ'))
    {s s' : ℂ} (hs : s ∈ ball y ρ) (hs0 : 0 ≤ s.im) (hs' : s' ∈ ball y' ρ') (hs0' : 0 ≤ s'.im) (e : χ s = χ' s') {r : ℝ}
    (hr : 0 < r) : ∃ t t' : ℂ, 0 < t.im ∧ 0 < t'.im ∧ ‖t - s‖ < r ∧ ‖t' - s'‖ < r ∧ t ∈ ball y ρ ∧ t' ∈ ball y' ρ' ∧ χ t = χ' t' := by
  rcases hs0.eq_or_lt with h0 | h0
  · have hn := h.wall s ⟨by rw [frontier_upH]; exact h0.symm, hs⟩
    have h0' : s'.im = 0 := by
      rcases hs0'.eq_or_lt with h1 | h1
      · exact h1.symm
      · have := h'.inner s' ⟨h1, hs'⟩; rw [← e, hn] at this; exact absurd this (lt_irrefl _)
    obtain ⟨d, hd, hD⟩ := h.near_wall hi hs h0.symm hr
    obtain ⟨d', hd', hD'⟩ := h'.near_wall hi' hs' h0' hr
    have h1 : χ s ∈ closure (ball (0:ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hn]
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 h1 (ball (χ s) (min d d')) (ball_mem_nhds _ (lt_min hd hd'))
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, ht⟩ := hD ⟨ball_subset_ball (min_le_left _ _) hw1, hw2⟩
    obtain ⟨t', ⟨⟨ht1', ht2'⟩, ht3'⟩, ht'⟩ := hD' ⟨by rw [← e]; exact ball_subset_ball (min_le_right _ _) hw1, hw2⟩
    exact ⟨t, t', ht1, ht1', mem_ball_iff_norm.1 ht3, mem_ball_iff_norm.1 ht3', ht2, ht2', ht.trans ht'.symm⟩
  · have h0' : 0 < s'.im := by
      rcases hs0'.eq_or_lt with h1 | h1
      · have h2 := h'.wall s' ⟨by rw [frontier_upH]; exact h1.symm, hs'⟩
        have h3 := h.inner s ⟨h0, hs⟩
        rw [e, h2] at h3; exact absurd h3 (lt_irrefl _)
      · exact h1
    exact ⟨s, s', h0, h0', by simpa using hr, by simpa using hr, hs, hs', e⟩

/-! ### the pieces around a point -/

/-- every piece of the half-plane pattern has a vertex that is not on the wall -/
theorem halfPat_inside {L : List ℂ} (h : L ∈ halfPat) : ∃ u ∈ L, 0 < u.im := by
  obtain ⟨c, hc, rfl⟩ := h
  have key : ∀ v ∈ c.verts, 0 < v.pos.im → ∃ u ∈ c.poly.map (· + 3 / 2), 0 < u.im := fun v hv h =>
    ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hv), by simpa using h⟩
  rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · exact key (.ridge k) (by simp [SC.verts]) (by simp [SV.pos]; norm_num)
  · exact key (.ridge k) (by rw [SC.verts_odd]; simp) (by simp [SV.pos]; norm_num)
  · exact key (.eaveL k) (by rw [SC.verts_even]; simp) (by simp [SV.pos])
  · refine key (.up a (j + 1)) (by rw [SC.verts_high a hj]; simp) ?_
    simp only [SV.pos]
    split_ifs <;> first | positivity | norm_num

/-- `mesh_view` for a common vertex that may lie on the wall -/
theorem mesh_view_cl {R : ℂ → ℂ} {Λ Φ : Set ℂ} {δ : ℝ} {y y' : ℂ} {ρ ρ' : ℝ} {χ χ' : ℂ → ℂ} (hδ : 0 < δ)
    (A : HalfChart R Λ Φ δ y ρ χ) (A' : HalfChart R Λ Φ δ y' ρ' χ')
    (hi : InjOn χ (closure upH ∩ ball y ρ)) (hi' : InjOn χ' (closure upH ∩ ball y' ρ'))
    {L : List ℂ} (hL : L ∈ halfPat) {u : ℂ} (hu : u ∈ L) (hub : δ * u ∈ ball y (ρ - 20 * δ))
    {t' : ℂ} (ht0 : 0 ≤ t'.im) (htb : t' ∈ ball y' (ρ' - 20 * δ)) (e : χ (δ * u) = χ' t') :
    ∃ L' ∈ halfPat, (L.map fun p => χ (δ * p)) ~r (L'.map fun p => χ' (δ * p)) ∧ ∃ p ∈ L', δ * p = t' := by
  have him : ∀ p : ℂ, (δ * p).im = δ * p.im := fun p => Complex.im_ofReal_mul δ p
  have hnδ : ∀ p q : ℂ, ‖(δ:ℂ) * p - δ * q‖ = δ * ‖p - q‖ := fun p q => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have tri : ∀ {a b c : ℂ} {r s : ℝ}, ‖a - b‖ ≤ r → ‖b - c‖ < s → ‖a - c‖ < r + s := fun {a b c r s} h1 h2 => by
    have := norm_sub_le_norm_sub_add_norm_sub a b c; linarith
  have hub' := mem_ball_iff_norm.1 hub
  have htb' := mem_ball_iff_norm.1 htb
  have hu0 := halfPat_im hL hu
  obtain ⟨u₀, hu₀, hup⟩ := halfPat_inside hL
  obtain ⟨s, s', hs0, hs0', hs1, hs1', hsb, hsb', hse⟩ := exists_common_inside A.toModelChart hi A'.toModelChart hi'
    (s := δ * u) (s' := t') (mem_ball_iff_norm.2 (by linarith)) (by rw [him]; exact mul_nonneg hδ.le hu0)
    (mem_ball_iff_norm.2 (by linarith)) ht0 e hδ
  obtain ⟨ε, h6, he⟩ := chart_transition A.toModelChart A'.toModelChart ⟨hs0, hsb⟩ ⟨hs0', hsb'⟩ hse
  have hd := halfPat_diam hL hu₀ hu
  have h1 : ‖(δ:ℂ) * u₀ - δ * u‖ ≤ 3 * δ := by rw [hnδ, mul_comm]; exact mul_le_mul_of_nonneg_right hd hδ.le
  have h2 : ‖(δ:ℂ) * u₀ - s‖ < 3 * δ + δ := tri h1 (by rw [norm_sub_rev]; exact hs1)
  have h3 : ‖(s' + ε * (δ * u₀ - s)) - s'‖ < 4 * δ := by
    rw [add_sub_cancel_left, norm_mul, sixth_norm h6, one_mul]; linarith
  have h4 : s' + ε * (δ * u₀ - s) ∈ ball y' (ρ' - 15 * δ) := by
    have h5 := tri h3.le hs1'
    have h6 := tri h5.le htb'
    exact mem_ball_iff_norm.2 (by linarith)
  have h5 : (δ:ℂ) * u₀ ∈ ball y (ρ - 15 * δ) := by
    have := tri h1 hub'
    exact mem_ball_iff_norm.2 (by linarith)
  have hupδ : 0 < ((δ:ℂ) * u₀).im := by rw [him]; exact mul_pos hδ hup
  obtain ⟨-, h7, h8⟩ := he (δ * u₀) ⟨subset_closure hupδ, ball_subset_ball (by linarith) h5⟩ (ball_subset_ball (by linarith) h4)
  obtain ⟨L', hL', hr, hn⟩ := mesh_view hδ A A' hL hu₀ hup h5 (h8.1 hupδ) h4 h7
  refine ⟨L', hL', hr, ?_⟩
  have h9 : χ (δ * u) ∈ L'.map fun p => χ' (δ * p) := hr.mem_iff.1 (List.mem_map.2 ⟨u, hu, rfl⟩)
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 h9
  refine ⟨p, hp, hi' ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hpe.trans e)⟩
  · rw [closure_upH]; show 0 ≤ (δ * p).im; rw [him]; exact mul_nonneg hδ.le (halfPat_im hL' hp)
  · have := tri (hn p hp) (mem_ball_iff_norm.1 h4)
    exact mem_ball_iff_norm.2 (by linarith)
  · rw [closure_upH]; exact ht0
  · exact mem_ball_iff_norm.2 (by linarith)

/-- `ℓ` is a list of points of the surface that the chart `χ` sees as a piece of the half-plane pattern with a vertex at `t` -/
def HalfSeen (δ : ℝ) (χ : ℂ → ℂ) (t : ℂ) (ℓ : List ℂ) : Prop :=
  ∃ L ∈ halfPat, (∃ u ∈ L, δ * u = t) ∧ ℓ ~r L.map fun p => χ (δ * p)

/-- `S` is the set of the pieces at the point `o` of the surface, as seen by some half-plane chart around `o` -/
def HalfView (R : ℂ → ℂ) (Λ Φ : Set ℂ) (δ : ℝ) (o : ℂ) (S : Set (List ℂ)) : Prop :=
  ∃ (y : ℂ) (ρ : ℝ) (χ : ℂ → ℂ) (t : ℂ), HalfChart R Λ Φ δ y ρ χ ∧ InjOn χ (closure upH ∩ ball y ρ) ∧
    t ∈ ball y (ρ - 20 * δ) ∧ 0 ≤ t.im ∧ χ t = o ∧ S = {ℓ | HalfSeen δ χ t ℓ}

/-- **the pieces at a point do not depend on the chart** -/
theorem HalfView.unique {R : ℂ → ℂ} {Λ Φ : Set ℂ} {δ : ℝ} {o : ℂ} {S S' : Set (List ℂ)} (hδ : 0 < δ)
    (h : HalfView R Λ Φ δ o S) (h' : HalfView R Λ Φ δ o S') : S = S' := by
  have key : ∀ {S S' : Set (List ℂ)}, HalfView R Λ Φ δ o S → HalfView R Λ Φ δ o S' → S ⊆ S' := by
    rintro _ _ ⟨y, ρ, χ, t, A, hi, htb, ht0, hto, rfl⟩ ⟨y', ρ', χ', t', A', hi', htb', ht0', hto', rfl⟩ ℓ ⟨L, hL, ⟨u, hu, rfl⟩, hr⟩
    obtain ⟨L', hL', hr', hp⟩ := mesh_view_cl hδ A A' hi hi' hL hu htb ht0' htb' (hto.trans hto'.symm)
    exact ⟨L', hL', hp, hr.trans hr'⟩
  exact (key h h').antisymm (key h' h)

/-! ### windows -/

/-- a model chart, seen in a smaller window where the model looks like `M'` -/
theorem ModelChart.window {R : ℂ → ℂ} {M B M' B' : Set ℂ} {χ : ℂ → ℂ} (h : ModelChart R M B χ) (hM' : IsOpen M') (hcM' : Convex ℝ M')
    (hB' : IsOpen B') (hcB' : Convex ℝ B') (hBB : B' ⊆ B) (e : M ∩ B' = M' ∩ B') : ModelChart R M' B' χ := by
  have hcl : closure M' ∩ B' ⊆ closure M ∩ B' := fun z hz => by
    refine ⟨?_, hz.2⟩
    have h1 : z ∈ closure (M' ∩ B') := hB'.closure_inter hz
    rw [← e] at h1
    exact closure_mono inter_subset_left h1
  have hin : M' ∩ B' ⊆ M ∩ B := fun z hz => by
    rw [← e] at hz; exact ⟨hz.1, hBB hz.2⟩
  refine ⟨hM', hcM', hB', hcB', h.cont.mono fun z hz => ⟨(hcl hz).1, hBB hz.2⟩, h.diff.mono hin, fun z hz => h.flat z (hin hz),
    fun z hz => h.inner z (hin hz), fun z hz => h.wall z ⟨⟨(hcl ⟨hz.1.1, hz.2⟩).1, ?_⟩, hBB hz.2⟩⟩
  rw [h.openM.interior_eq]
  intro hzM
  have h1 : z ∈ M' ∩ B' := by rw [← e]; exact ⟨hzM, hz.2⟩
  have h2 := hz.1.2
  rw [hM'.interior_eq] at h2
  exact h2 h1.1

/-- a model chart in a rotated and translated coordinate -/
theorem ModelChart.move {R : ℂ → ℂ} {M B : Set ℂ} {χ : ℂ → ℂ} (h : ModelChart R M B χ) {ε : ℂ} (h6 : ε ^ 6 = 1) (b : ℂ) :
    ModelChart R ((fun z => ε * z + b) ⁻¹' M) ((fun z => ε * z + b) ⁻¹' B) fun z => χ (ε * z + b) := by
  have hε := sixth_ne h6
  have hc : Continuous fun z : ℂ => ε * z + b := by fun_prop
  let H : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ε hε).trans (Homeomorph.addRight b)
  have hH : ∀ z, H z = ε * z + b := fun z => rfl
  have hcv : ∀ S : Set ℂ, Convex ℝ S → Convex ℝ ((fun z => ε * z + b) ⁻¹' S) := by
    intro S hS x hx z hz s t hs ht hst
    have h1 := hS hx hz hs ht hst
    have hst' : (s:ℂ) + t = 1 := by exact_mod_cast hst
    simp only [mem_preimage, Complex.real_smul] at h1 ⊢
    convert h1 using 1
    linear_combination -b * hst'
  have hcl : closure ((fun z => ε * z + b) ⁻¹' M) = (fun z => ε * z + b) ⁻¹' closure M := (H.preimage_closure M).symm
  have hfr : frontier ((fun z => ε * z + b) ⁻¹' M) = (fun z => ε * z + b) ⁻¹' frontier M := (H.preimage_frontier M).symm
  have hd : ∀ z, ε * z + b ∈ M ∩ B → HasDerivAt (fun z => χ (ε * z + b)) (deriv χ (ε * z + b) * ε) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => ε * z + b) ε z := by simpa using ((hasDerivAt_id z).const_mul ε).add_const b
    exact (h.diff.differentiableAt ((h.openM.inter h.openB).mem_nhds hz)).hasDerivAt.comp z h1
  refine ⟨h.openM.preimage hc, hcv M h.convM, h.openB.preimage hc, hcv B h.convB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl]; exact h.cont.comp hc.continuousOn fun z hz => hz
  · exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  · intro z hz; rw [(hd z hz).deriv, mul_pow, h6, mul_one]; exact h.flat _ hz
  · exact fun z hz => h.inner _ hz
  · intro z hz; rw [hfr] at hz; exact h.wall _ hz

end RoundLean
