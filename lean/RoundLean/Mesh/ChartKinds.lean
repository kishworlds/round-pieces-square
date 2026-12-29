/-
The cells at a point, seen by a chart on the plane, by a chart at a corner (away from the corner) and by a chart at a cone
point (away from the cone point), are the cells seen by a half-plane chart.
-/
import RoundLean.Mesh.Windows
import RoundLean.Mesh.PatternMatching
import RoundLean.FlatSurface.ConeChart

open Metric Set Filter Topology

namespace RoundLean

theorem rot_of_eq {α : Type*} {l l' : List α} (h : l = l') : l ~r l' := h ▸ List.IsRotated.refl l

/-! ### the plane -/

/-- the pieces at `χ t`, seen by a chart on the plane -/
theorem plane_view {R : ℂ → ℂ} {Λ : Set ℂ} (Φ : Set ℂ) {δ : ℝ} {y : ℂ} {ρ : ℝ} {χ : ℂ → ℂ} (hδ : 0 < δ) (h : PlaneChart R Λ δ y ρ χ)
    (hi : InjOn χ (ball y ρ)) {t : ℂ} (ht : t ∈ ball y (ρ - 30 * δ)) :
    HalfView R Λ Φ δ (χ t) {ℓ | ∃ T ∈ hexPat, (∃ u ∈ T, δ * u = t) ∧ ℓ ~r T.map fun p => χ (δ * p)} := by
  have hδ0 : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have ht' := mem_ball_iff_norm.1 ht
  obtain ⟨c, ⟨c₁, c₂, hc⟩, hup, H⟩ := h.toHalf hδ Φ
  set b : ℂ := c₁ + c₂ * zeta with hb
  have hbl : b ∈ latt 1 := ⟨c₁, c₂, by simp [hb]⟩
  -- the point is high above the wall
  have him : 5 * δ < (t + c).im := by
    have h1 := hup (t + c - (25 * δ : ℝ) * Complex.I) (by
      rw [mem_ball_iff_norm]
      calc ‖t + c - (25 * δ : ℝ) * Complex.I - (y + c)‖ = ‖(t - y) - (25 * δ : ℝ) * Complex.I‖ := by congr 1; ring
        _ ≤ ‖t - y‖ + ‖((25 * δ : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = ‖t - y‖ + 25 * δ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ < ρ := by linarith)
    simp at h1; simp; linarith
  have him' : ∀ p : ℂ, δ * p = t + c → 5 < p.im := by
    intro p hp
    rw [← hp, Complex.im_ofReal_mul] at him; nlinarith
  refine ⟨y + c, ρ, fun z => χ (z - c), t + c, H, ?_, ?_, by linarith, by simp, ?_⟩
  · intro z hz w hw hzw
    have hsub : ∀ z ∈ ball (y + c) ρ, z - c ∈ ball y ρ := by
      intro z hz; rw [mem_ball_iff_norm] at hz ⊢; convert hz using 2; ring
    exact sub_left_injective (hi (hsub z hz.2) (hsub w hw.2) hzw)
  · rw [mem_ball_iff_norm]
    calc ‖t + c - (y + c)‖ = ‖t - y‖ := by congr 1; ring
      _ < ρ - 20 * δ := by linarith
  · ext ℓ
    constructor
    · rintro ⟨T, hT, ⟨u, hu, hut⟩, hr⟩
      -- move the hexagon up
      obtain ⟨T₁, hT₁, hr₁⟩ := hexPat_move hT (one_pow 6) hbl
      simp only [one_mul] at hr₁
      have hu₁ : u + b ∈ T.map (fun z => z + b) := List.mem_map_of_mem hu
      have hub : δ * (u + b) = t + c := by rw [mul_add, hut, hc]
      obtain ⟨L, hL, hr₂⟩ := (half_plane_iff ⟨u + b, hu₁, him' _ hub⟩).2 ⟨T₁, hT₁, hr₁⟩
      refine ⟨L, hL, ⟨u + b, hr₂.mem_iff.1 hu₁, hub⟩, hr.trans ?_⟩
      have h1 := hr₂.map fun p => χ (δ * p - c)
      rw [List.map_map] at h1
      convert h1 using 2
      ext p; simp only [Function.comp]; congr 1; rw [mul_add, hc]; ring
    · rintro ⟨L, hL, ⟨u, hu, hut⟩, hr⟩
      obtain ⟨T, hT, hr₁⟩ := (half_plane_iff ⟨u, hu, him' u hut⟩).1 ⟨L, hL, List.IsRotated.refl _⟩
      obtain ⟨T₁, hT₁, hr₂⟩ := hexPat_move hT (one_pow 6) (neg_mem hbl)
      simp only [one_mul] at hr₂
      have hr₃ := (hr₁.map (fun z => z + -b)).trans hr₂
      refine ⟨T₁, hT₁, ⟨u + -b, hr₃.mem_iff.1 (List.mem_map_of_mem hu), ?_⟩, hr.trans ?_⟩
      · rw [mul_add, hut, mul_neg, hb, ← hc]; ring
      · have h1 := hr₃.map fun p => χ (δ * p)
        rw [List.map_map] at h1
        convert h1 using 2
        ext p; simp only [Function.comp]; congr 1; rw [mul_add, mul_neg, hb, ← hc]; ring

/-! ### the wedge -/

/-- the open wedge `0 < arg z < 120°` -/
def wedge : Set ℂ := {z | 0 < z.im ∧ 0 < (mir120 z).im}

theorem mir120_sub (z w : ℂ) : (mir120 z).im - (mir120 w).im = (mir120 (z - w)).im := by simp only [mir120_im, Complex.sub_re, Complex.sub_im]; ring

theorem closure_wedge_sub : closure wedge ⊆ {z | 0 ≤ z.im ∧ 0 ≤ (mir120 z).im} := by
  refine closure_minimal (fun z (hz : z ∈ wedge) => (⟨hz.1.le, hz.2.le⟩ : 0 ≤ z.im ∧ 0 ≤ (mir120 z).im)) ?_
  have hc : Continuous fun z : ℂ => (mir120 z).im := by
    have : (fun z : ℂ => (mir120 z).im) = fun z => (√3 * z.re + z.im) / 2 := by ext z; exact mir120_im z
    rw [this]; fun_prop
  exact (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const hc)

theorem zeta_inv_eq : zeta⁻¹ = -omega := by
  apply inv_eq_of_mul_eq_one_right
  rw [omega_eq]; linear_combination -zeta_sq

/-- the pieces at `χ t`, seen by a chart at a corner, for `t` far from the corner -/
theorem wedge_view {R : ℂ → ℂ} {Λ Φ : Set ℂ} {δ : ℝ} {ρ : ℝ} {χ : ℂ → ℂ} (hδ : 0 < δ) (h : ModelChart R wedge (ball 0 ρ) χ)
    (hi : InjOn χ (closure wedge ∩ ball 0 ρ)) (hl : ∀ z ∈ wedge ∩ ball 0 ρ, (χ z ∈ Λ ↔ z ∈ latt δ))
    (hf : ∀ x : ℝ, 0 < x → x < ρ → (χ x ∈ Φ ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2)) ∧
      (χ (omega * x) ∈ Φ ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2)))
    {t : ℂ} (ht : t ∈ closure wedge) (htρ : ‖t‖ < ρ - 30 * δ) (ht0 : 100 * δ ≤ ‖t‖) :
    HalfView R Λ Φ δ (χ t) {ℓ | ∃ T, WCell T ∧ (∃ u ∈ T, δ * u = t) ∧ ℓ ~r T.map fun p => χ (δ * p)} := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  obtain ⟨t1, t2⟩ := closure_wedge_sub ht
  have hδ0 : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hnorm : ∀ p : ℂ, δ * p = t → 100 ≤ ‖p‖ := by
    intro p hp
    rw [← hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at ht0; nlinarith
  have himd : ∀ p : ℂ, (δ * p).im = δ * p.im := fun p => Complex.im_ofReal_mul δ p
  have hmird : ∀ p : ℂ, (mir120 (δ * p)).im = δ * (mir120 p).im := fun p => by
    rw [mir120_im, mir120_im, Complex.re_ofReal_mul, himd]; ring
  have hwin : ball t (25 * δ) ⊆ ball 0 ρ := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h1 := mem_ball_iff_norm.1 hz
    have h2 : ‖z‖ ≤ ‖t‖ + ‖z - t‖ := by simpa using norm_add_le t (z - t)
    linarith
  have htb : t ∈ ball 0 ρ := mem_ball_zero_iff.2 (by linarith)
  have hmirl : ∀ z ∈ ball t (25 * δ), (mir120 t).im - 25 * δ < (mir120 z).im ∧ t.im - 25 * δ < z.im := by
    intro z hz
    have h1 := mem_ball_iff_norm.1 hz
    have h2 := (abs_lt.1 ((Complex.abs_im_le_norm (mir120 (z - t))).trans_lt (by rw [norm_mir120]; exact h1))).1
    have h3 := (abs_lt.1 ((Complex.abs_im_le_norm (z - t)).trans_lt h1)).1
    rw [← mir120_sub] at h2; rw [Complex.sub_im] at h3
    constructor <;> linarith
  by_cases hcase : 30 * δ ≤ (mir120 t).im
  · -- wall 2 is far: the window is a window of the half-plane
    have hM : wedge ∩ ball t (25 * δ) = upH ∩ ball t (25 * δ) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith [(hmirl z h2).1]⟩, h2⟩
    have H := h.window (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0) isOpen_ball (convex_ball t (25 * δ)) hwin hM
    have hclo : closure upH ∩ ball t (25 * δ) ⊆ closure wedge ∩ ball 0 ρ := fun z hz => by
      refine ⟨?_, hwin hz.2⟩
      have h1 : z ∈ closure (upH ∩ ball t (25 * δ)) := isOpen_ball.closure_inter hz
      rw [← hM] at h1; exact closure_mono inter_subset_left h1
    refine ⟨t, 25 * δ, χ, t, ⟨H, ?_, ?_⟩, hi.mono hclo, mem_ball_self (by linarith), t1, rfl, ?_⟩
    · intro z hz hz0
      have h1 : z ∈ wedge ∩ ball t (25 * δ) := by rw [hM]; exact ⟨hz0, hz⟩
      exact hl z ⟨h1.1, hwin hz⟩
    · intro x hx
      have h1 := (hmirl x hx).1
      rw [mir120_im x] at h1; simp at h1
      have hx0 : 0 < x := by nlinarith
      have h2 := mem_ball_zero_iff.1 (hwin hx)
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le] at h2
      exact (hf x hx0 h2).1
    · ext ℓ
      constructor
      · rintro ⟨T, hT, ⟨u, hu, hut⟩, hr⟩
        have h5 : 5 ≤ (mir120 u).im := by
          have := hcase; rw [← hut, hmird] at this; nlinarith
        obtain ⟨L, hL, hr'⟩ := hT.one hu h5
        exact ⟨L, hL, ⟨u, hr'.mem_iff.1 hu, hut⟩, hr.trans (hr'.map _)⟩
      · rintro ⟨L, hL, ⟨u, hu, hut⟩, hr⟩
        have h5 : 5 ≤ (mir120 u).im := by
          have := hcase; rw [← hut, hmird] at this; nlinarith
        exact ⟨L, WCell.of_half hL (List.IsRotated.refl _) hu (by linarith [hnorm u hut]) h5, ⟨u, hu, hut⟩, hr⟩
  · -- wall 1 is far: turn wall 2 to the real axis
    push Not at hcase
    have hcase' : 30 * δ ≤ t.im := by
      by_contra hcon
      push Not at hcon
      rw [mir120_im] at hcase t2
      have h1 := Complex.norm_le_abs_re_add_abs_im t
      have h2 : |t.re| ≤ 40 * δ := by rw [abs_le]; constructor <;> nlinarith
      rw [abs_of_nonneg t1] at h1; linarith
    have hζ0 : zeta ≠ 0 := sixth_ne zeta_primitive.pow_eq_one
    have h6 : zeta⁻¹ ^ 6 = 1 := by rw [inv_pow, zeta_primitive.pow_eq_one, inv_one]
    set β : ℂ := -(zeta⁻¹ * δ) with hβ
    set g : ℂ → ℂ := fun z => zeta⁻¹ * z + β with hg
    set t₂ : ℂ := zeta * t + δ with ht₂
    have hgt : g t₂ = t := by simp only [hg, hβ, ht₂]; field_simp; ring
    have hgn : ∀ z w : ℂ, ‖g z - g w‖ = ‖z - w‖ := by
      intro z w
      have : g z - g w = zeta⁻¹ * (z - w) := by simp only [hg]; ring
      rw [this, norm_mul, sixth_norm h6, one_mul]
    have hgb : ∀ z ∈ ball t₂ (25 * δ), g z ∈ ball t (25 * δ) := by
      intro z hz; rw [mem_ball_iff_norm] at hz ⊢; rwa [← hgt, hgn]
    have hgi : ∀ z, (mir120 (g z)).im = z.im := by
      intro z
      have h1 := congrArg Complex.im (refl_mir (g z))
      have h2 : zeta * g z + 1 = z - δ + 1 := by simp only [hg, hβ]; field_simp; ring
      rw [h2] at h1
      simpa using h1
    have H₁ := h.move h6 β
    have hM : (g ⁻¹' wedge) ∩ ball t₂ (25 * δ) = upH ∩ ball t₂ (25 * δ) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨by have := h1.2; rwa [hgi] at this, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [(hmirl _ (hgb z h2)).2], by rw [hgi]; exact h1⟩, h2⟩
    have hwin₂ : ball t₂ (25 * δ) ⊆ g ⁻¹' ball 0 ρ := fun z hz => hwin (hgb z hz)
    have H := H₁.window (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt 0) isOpen_ball (convex_ball t₂ (25 * δ)) hwin₂ hM
    have hgc : Continuous g := by fun_prop
    have hclo : ∀ z ∈ closure upH ∩ ball t₂ (25 * δ), g z ∈ closure wedge ∩ ball 0 ρ := fun z hz => by
      refine ⟨?_, hwin₂ hz.2⟩
      have h1 : z ∈ closure (upH ∩ ball t₂ (25 * δ)) := isOpen_ball.closure_inter hz
      rw [← hM] at h1
      exact closure_mono (image_preimage_subset g wedge)
        (image_closure_subset_closure_image hgc ⟨z, closure_mono inter_subset_left h1, rfl⟩)
    have hδl : (δ:ℂ) ∈ latt δ := ⟨1, 0, by simp⟩
    refine ⟨t₂, 25 * δ, fun z => χ (g z), t₂, ⟨H, ?_, ?_⟩, ?_, mem_ball_self (by linarith), ?_, by show χ (g t₂) = χ t; rw [hgt], ?_⟩
    · intro z hz hz0
      have h1 : z ∈ (g ⁻¹' wedge) ∩ ball t₂ (25 * δ) := by rw [hM]; exact ⟨hz0, hz⟩
      rw [hl (g z) ⟨h1.1, hwin₂ hz⟩]
      have h2 : g z = zeta⁻¹ * (z - δ) := by simp only [hg, hβ]; ring
      rw [h2, latt_unit_iff h6]
      exact ⟨fun h => by simpa using add_mem h hδl, fun h => sub_mem h hδl⟩
    · intro x hx
      have h1 : g x = omega * ((δ - x : ℝ) : ℂ) := by
        simp only [hg, hβ]; rw [zeta_inv_eq]; push_cast; ring
      have h2 := (hmirl _ (hgb x hx)).2
      have hx0 : 0 < δ - x := by
        rw [h1, Complex.im_mul_ofReal] at h2
        have h3 : omega.im = √3 / 2 := rfl
        rw [h3] at h2; nlinarith
      have h3 := mem_ball_zero_iff.1 (show g x ∈ ball 0 ρ from hwin₂ hx)
      rw [h1, norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le] at h3
      show χ (g x) ∈ Φ ↔ _
      rw [h1, (hf _ hx0 h3).2]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨-k - 1, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨-k - 1, by push_cast; linarith⟩
    · intro z hz w hw hzw
      have h1 := hi (hclo z hz) (hclo w hw) hzw
      have h2 := hgn z w
      rw [h1, sub_self, norm_zero] at h2
      exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)
    · have h1 := hgi t₂; rw [hgt] at h1; rw [← h1]; exact t2
    · have hgδ : ∀ p : ℂ, g (δ * (zeta * p + 1)) = δ * p := by intro p; simp only [hg, hβ]; field_simp; ring
      ext ℓ
      constructor
      · rintro ⟨T, hT, ⟨u, hu, hut⟩, hr⟩
        have h5 : 5 ≤ u.im := by have := hcase'; rw [← hut, himd] at this; nlinarith
        obtain ⟨L, hL, hr'⟩ := (WCell.two_iff hu (by linarith [hnorm u hut]) h5).1 hT
        refine ⟨L, hL, ⟨zeta * u + 1, hr'.mem_iff.1 (List.mem_map_of_mem hu), by rw [ht₂, ← hut]; ring⟩, hr.trans ?_⟩
        have h1 := hr'.map fun p => χ (g (δ * p))
        rw [List.map_map] at h1
        convert h1 using 2
        ext p; simp only [Function.comp, hgδ]
      · rintro ⟨L, hL, ⟨u, hu, hut⟩, hr⟩
        set T : List ℂ := L.map fun p => zeta⁻¹ * (p - 1) with hT
        have hLT : T.map (fun z => zeta * z + 1) = L := by
          rw [hT, List.map_map]
          conv_rhs => rw [← List.map_id L]
          apply List.map_congr_left; intro p _; simp only [Function.comp, id]; field_simp; ring
        have hu' : zeta⁻¹ * (u - 1) ∈ T := List.mem_map_of_mem hu
        have hut' : δ * (zeta⁻¹ * (u - 1)) = t := by
          rw [← hgt, ← hut]; simp only [hg, hβ]; ring
        have h5 : 5 ≤ (zeta⁻¹ * (u - 1)).im := by have := hcase'; rw [← hut', himd] at this; nlinarith
        refine ⟨T, (WCell.two_iff hu' (by linarith [hnorm _ hut']) h5).2 ⟨L, hL, by rw [hLT]⟩, ⟨_, hu', hut'⟩, hr.trans ?_⟩
        rw [← hLT, List.map_map]
        apply rot_of_eq
        apply List.map_congr_left; intro p _; simp only [Function.comp, hgδ]

/-! ### the cone -/

theorem r67 : (6 / 7 : ℂ) = ((6 / 7 : ℝ) : ℂ) := by push_cast; ring

theorem real_mul_pow67 {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : (δ * z) ^ (6 / 7 : ℂ) = ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * z ^ (6 / 7 : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hδ.ne') hz), Complex.cpow_def_of_ne_zero hz,
      Complex.log_ofReal_mul hδ hz, Real.rpow_def_of_pos hδ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem pow67_inj {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (h : z ^ (6 / 7 : ℂ) = w ^ (6 / 7 : ℂ)) : z = w := by
  have hpi := Real.pi_pos
  have key : ∀ z : ℂ, 0 < z.re → z ≠ 0 ∧ Complex.log (z ^ (6 / 7 : ℂ)) = Complex.log z * (6 / 7) := by
    intro z hz
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    have a := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
    refine ⟨h0, ?_⟩
    have him : (Complex.log z * (6 / 7)).im = z.arg * (6 / 7) := by
      rw [r67, Complex.im_mul_ofReal, Complex.log_im]
    rw [Complex.cpow_def_of_ne_zero h0, Complex.log_exp] <;> rw [him] <;> linarith [a.1, a.2]
  obtain ⟨z0, hz1⟩ := key z hz
  obtain ⟨w0, hw1⟩ := key w hw
  rw [h, hw1] at hz1
  have h2 : Complex.log w = Complex.log z := mul_right_cancel₀ (by norm_num : (6 / 7 : ℂ) ≠ 0) hz1
  rw [← Complex.exp_log z0, ← Complex.exp_log w0, h2]

/-- what is used of a chart at a cone point, in the coordinate `w = z^{6/7}` -/
structure ConeChart (R : ℂ → ℂ) (Λ : Set ℂ) (δ ρ : ℝ) (χ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ χ (ball 0 ρ)
  inner : MapsTo χ (ball 0 ρ) (ball 0 1)
  flat : ∀ w ∈ ball (0:ℂ) ρ, deriv χ w ^ 6 * R (χ w) = (7 / 6) ^ 6 * w
  inj : InjOn χ (ball 0 ρ)
  latt : ∀ (s : ZMod 7) (z : ℂ), 0 < z.re → ‖z‖ ^ (6 / 7 : ℝ) < ρ → (χ (e7 s * z ^ (6 / 7 : ℂ)) ∈ Λ ↔ z ∈ latt δ)

/-- the flat chart in the sector around `e7 s` -/
theorem ConeChart.fan {R : ℂ → ℂ} {Λ : Set ℂ} {δ ρ : ℝ} {χ : ℂ → ℂ} (h : ConeChart R Λ δ ρ χ) (s : ZMod 7) {z₀ : ℂ} {r : ℝ}
    (hre : ∀ z ∈ ball z₀ r, 0 < z.re) (hr : ∀ z ∈ ball z₀ r, ‖z‖ ^ (6 / 7 : ℝ) < ρ) :
    PlaneChart R Λ δ z₀ r (fun z => χ (e7 s * z ^ (6 / 7 : ℂ))) ∧ InjOn (fun z => χ (e7 s * z ^ (6 / 7 : ℂ))) (ball z₀ r) := by
  have hin : ∀ z ∈ ball z₀ r, e7 s * z ^ (6 / 7 : ℂ) ∈ ball (0:ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_e7, one_mul, norm_pow67]; exact hr z hz
  have hd : ∀ z ∈ ball z₀ r, HasDerivAt (fun z => χ (e7 s * z ^ (6 / 7 : ℂ)))
      (deriv χ (e7 s * z ^ (6 / 7 : ℂ)) * (e7 s * ((6 / 7) * z ^ (6 / 7 - 1 : ℂ)))) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => e7 s * z ^ (6 / 7 : ℂ)) (e7 s * ((6 / 7) * z ^ (6 / 7 - 1 : ℂ))) z := by
      have := ((hasDerivAt_id z).cpow_const (c := (6 / 7 : ℂ)) (Or.inl (hre z hz))).const_mul (e7 s)
      simpa using this
    exact (h.diff.differentiableAt (isOpen_ball.mem_nhds (hin z hz))).hasDerivAt.comp z h1
  refine ⟨⟨⟨isOpen_ball, fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · have h0 : z ≠ 0 := by rintro rfl; have := hre 0 hz; simp at this
    have h1 := h.flat _ (hin z hz)
    have h2 : (z ^ (6 / 7 - 1 : ℂ)) ^ 6 * z ^ (6 / 7 : ℂ) = 1 := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ h0]
      rw [show ((6:ℕ):ℂ) * (6 / 7 - 1) + 6 / 7 = 0 by push_cast; ring, Complex.cpow_zero]
    rw [(hd z hz).deriv]
    calc (deriv χ (e7 s * z ^ (6 / 7 : ℂ)) * (e7 s * ((6 / 7) * z ^ (6 / 7 - 1 : ℂ)))) ^ 6 * R (χ (e7 s * z ^ (6 / 7 : ℂ)))
        = (deriv χ (e7 s * z ^ (6 / 7 : ℂ)) ^ 6 * R (χ (e7 s * z ^ (6 / 7 : ℂ)))) * (e7 s ^ 6 * ((6 / 7) ^ 6 * (z ^ (6 / 7 - 1 : ℂ)) ^ 6)) := by
          ring
      _ = e7 s ^ 7 * ((z ^ (6 / 7 - 1 : ℂ)) ^ 6 * z ^ (6 / 7 : ℂ)) := by rw [h1]; ring
      _ = 1 := by rw [e7_pow, h2, one_mul]
  · exact mem_ball_zero_iff.1 (h.inner (hin z hz))
  · exact h.latt s z (hre z hz) (hr z hz)
  · intro z hz w hw hzw
    exact pow67_inj (hre z hz) (hre w hw) (mul_left_cancel₀ (e7_ne s) (h.inj (hin z hz) (hin w hw) hzw))

/-- the pieces at a point in the sector around `e7 s` -/
theorem ConeChart.fan_view {R : ℂ → ℂ} {Λ : Set ℂ} (Φ : Set ℂ) {δ ρ : ℝ} {χ : ℂ → ℂ} (h : ConeChart R Λ δ ρ χ) (hδ : 0 < δ) (s : ZMod 7)
    {z : ℂ} (hz : 40 * δ ≤ z.re) (hzρ : (‖z‖ + 40 * δ) ^ (6 / 7 : ℝ) < ρ) :
    HalfView R Λ Φ δ (χ (e7 s * z ^ (6 / 7 : ℂ)))
      {ℓ | ∃ T ∈ hexPat, (∃ u ∈ T, δ * u = z) ∧ ℓ ~r T.map fun p => χ (e7 s * (δ * p) ^ (6 / 7 : ℂ))} := by
  obtain ⟨h1, h2⟩ := h.fan s (z₀ := z) (r := 40 * δ) (fun w hw => by
      have := (abs_lt.1 ((Complex.abs_re_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw))).1
      rw [Complex.sub_re] at this; linarith) (fun w hw => by
      refine lt_of_le_of_lt (Real.rpow_le_rpow (norm_nonneg w) ?_ (by norm_num)) hzρ
      have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
      linarith [mem_ball_iff_norm.1 hw])
  exact plane_view Φ hδ h1 h2 (mem_ball_self (by linarith))

/-- every point is in the middle part of a sector -/
theorem exists_fan (w : ℂ) : ∃ (s : ZMod 7) (z : ℂ), w = e7 s * z ^ (6 / 7 : ℂ) ∧ ‖z‖ = ‖w‖ ^ (7 / 6 : ℝ) ∧ ‖z‖ / 2 ≤ z.re := by
  by_cases hw : w = 0
  · subst hw; exact ⟨0, 0, by simp, by simp, by simp⟩
  have hpi := Real.pi_pos
  set m : ℤ := round (w.arg * 7 / (2 * Real.pi)) with hm
  set φ : ℝ := 7 / 6 * (w.arg - 2 * Real.pi * m / 7) with hφ
  have hφ1 : |φ| ≤ Real.pi / 6 := by
    have h1 := abs_sub_round (w.arg * 7 / (2 * Real.pi))
    rw [← hm] at h1
    have h2 : φ = (w.arg * 7 / (2 * Real.pi) - m) * (Real.pi / 3) := by rw [hφ]; field_simp; ring
    rw [h2, abs_mul, abs_of_pos (show 0 < Real.pi / 3 by positivity)]
    nlinarith
  obtain ⟨hφ2, hφ3⟩ := abs_le.1 hφ1
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set L : ℂ := ((7 / 6 * Real.log ‖w‖ : ℝ) : ℂ) + (φ : ℝ) * Complex.I with hL
  have hLim : L.im = φ := by simp [hL]
  have hLre : L.re = 7 / 6 * Real.log ‖w‖ := by simp [hL]
  have hlog : Complex.log (Complex.exp L) = L := Complex.log_exp (by rw [hLim]; linarith) (by rw [hLim]; linarith)
  have hnz : ‖Complex.exp L‖ = ‖w‖ ^ (7 / 6 : ℝ) := by
    rw [Complex.norm_exp, hLre, Real.rpow_def_of_pos hn]; congr 1; ring
  refine ⟨(m : ZMod 7), Complex.exp L, ?_, hnz, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog]
    unfold e7
    rw [← Complex.exp_add]
    conv_lhs => rw [← Complex.exp_log hw]
    rw [Complex.exp_eq_exp_iff_exists_int]
    -- `m` and the value of its class differ by a multiple of 7
    obtain ⟨q, hq⟩ : ∃ q : ℤ, m = ((m : ZMod 7).val : ℤ) + 7 * q := by
      refine ⟨m / 7, ?_⟩
      have := ZMod.val_intCast (n := 7) m
      have h1 := Int.emod_add_mul_ediv m 7
      push_cast at this; omega
    refine ⟨q, ?_⟩
    have hq' : (m : ℝ) = ((m : ZMod 7).val : ℝ) + 7 * q := by exact_mod_cast hq
    apply Complex.ext
    · have h1 : (L * (6 / 7)).re = L.re * (6 / 7) := by rw [r67, Complex.re_mul_ofReal]
      have h2 : ((q:ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
      have h3 : (((2 * Real.pi * ((m : ZMod 7).val : ℝ) / 7 : ℝ) : ℂ) * Complex.I).re = 0 := by
        rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      rw [Complex.add_re, Complex.add_re, h1, h2, h3, Complex.log_re, hLre]; ring
    · have h1 : (L * (6 / 7)).im = φ * (6 / 7) := by rw [r67, Complex.im_mul_ofReal, hLim]
      have h2 : ((q:ℂ) * (2 * Real.pi * Complex.I)).im = q * (2 * Real.pi) := by simp
      have h3 : (((2 * Real.pi * ((m : ZMod 7).val : ℝ) / 7 : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * ((m : ZMod 7).val : ℝ) / 7 := by
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [Complex.add_im, Complex.add_im, h1, h2, h3, Complex.log_im, hφ, hq']; ring
  · rw [Complex.norm_exp, Complex.exp_re, hLim]
    have h1 : 1 / 2 ≤ Real.cos φ := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
    have := Real.exp_pos L.re
    nlinarith

theorem apex_norm {p : ℂ} (hp : p ∈ NC.apex.poly) : ‖p‖ ≤ 1 := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
  have h1 : ∃ s : ZMod 7, v = .up s 0 0 := by
    simp only [NC.verts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨s, rfl⟩ := h1
  rw [NV.pos, norm_mul, norm_e7, one_mul, norm_pow67]
  apply Real.rpow_le_one (norm_nonneg _) _ (by norm_num)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1
  rw [Complex.sq_norm, Complex.normSq_apply, NV.flat, inv_two_sqrt3]
  simp; nlinarith

/-- the pieces at `χ w`, seen by a chart at a cone point, for `w` far from the cone point -/
theorem ConeChart.view {R : ℂ → ℂ} {Λ : Set ℂ} (Φ : Set ℂ) {δ ρ : ℝ} {χ : ℂ → ℂ} (h : ConeChart R Λ δ ρ χ) (hδ : 0 < δ)
    {w : ℂ} (hw : 200 * δ ≤ ‖w‖ ^ (7 / 6 : ℝ)) (hwρ : (‖w‖ ^ (7 / 6 : ℝ) + 40 * δ) ^ (6 / 7 : ℝ) < ρ) :
    HalfView R Λ Φ δ (χ w) {ℓ | ∃ c : NC, c.Valid ∧ (∃ p ∈ c.poly, ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * p = w) ∧
      ℓ ~r c.poly.map fun p => χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * p)} := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hδ0 : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  obtain ⟨s, z, hz, hzn, hzr⟩ := exists_fan w
  have hsc : ∀ (s : ZMod 7) (p : ℂ), e7 s * (δ * p) ^ (6 / 7 : ℂ) = ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * (e7 s * p ^ (6 / 7 : ℂ)) := by
    intro s p; rw [real_mul_pow67 hδ]; ring
  have V := h.fan_view Φ hδ s (z := z) (by linarith) (by rw [hzn]; exact hwρ)
  rw [← hz] at V
  convert V using 1
  ext ℓ
  constructor
  · rintro ⟨c, hc, ⟨p, hp, hpw⟩, hr⟩
    -- the cell is not the heptagon; look at it in its own sector
    have hd1 : 0 < δ ^ (6 / 7 : ℝ) := Real.rpow_pos_of_pos hδ _
    have hback : ∀ x : ℝ, 0 ≤ x → (x ^ (6 / 7 : ℝ)) ^ (7 / 6 : ℝ) = x := fun x hx => by
      rw [← Real.rpow_mul hx]; norm_num
    have hwn : ‖w‖ ^ (7 / 6 : ℝ) = δ * ‖p‖ ^ (7 / 6 : ℝ) := by
      rw [← hpw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd1.le, Real.mul_rpow hd1.le (norm_nonneg p), hback δ hδ.le]
    have hap : c ≠ .apex := by
      rintro rfl
      have h1 := Real.rpow_le_one (norm_nonneg p) (apex_norm hp) (by norm_num : (0:ℝ) ≤ 7 / 6)
      rw [hwn] at hw; nlinarith
    obtain ⟨s', a, b, ha, hb, hpos, hpoly⟩ := cone_all hc hap
    rw [hpoly] at hp
    obtain ⟨z', hz', hzp⟩ := List.mem_map.1 hp
    have hz'n : ‖w‖ ^ (7 / 6 : ℝ) = δ * ‖z'‖ := by
      rw [hwn, ← hzp, norm_mul, norm_e7, one_mul, norm_pow67, hback _ (norm_nonneg _)]
    have hz'200 : 200 ≤ ‖z'‖ := by rw [hz'n] at hw; nlinarith
    have hz're : 40 ≤ z'.re := by
      have h1 := hexAt_near hz'
      have h2 : (a + b * zeta : ℂ).im ≤ √3 * (a + b * zeta : ℂ).re := by
        rw [lattice_re]
        have h3 : (a + b * zeta : ℂ).im = b * (√3 / 2) := by simp [zeta]
        have h4 : (1:ℝ) ≤ a := by exact_mod_cast ha
        rw [h3]; nlinarith
      have h2' : 0 ≤ (a + b * zeta : ℂ).im := by
        have h3 : (a + b * zeta : ℂ).im = b * (√3 / 2) := by simp [zeta]
        have h4 : (0:ℝ) ≤ b := by exact_mod_cast hb
        rw [h3]; positivity
      set q : ℂ := a + b * zeta with hq
      have h5 : ‖z'‖ ≤ ‖q‖ + 1 := by
        have : ‖z'‖ ≤ ‖q‖ + ‖z' - q‖ := by simpa using norm_add_le q (z' - q)
        linarith
      have h6 := Complex.norm_le_abs_re_add_abs_im q
      have h7 : 0 ≤ q.re := by rw [hq, lattice_re]; have : (1:ℝ) ≤ a := by exact_mod_cast ha
                               have : (0:ℝ) ≤ b := by exact_mod_cast hb
                               linarith
      rw [abs_of_nonneg h7, abs_of_nonneg h2'] at h6
      have h8 := (hexAt_re hz').1
      nlinarith
    have hzw : e7 s' * (δ * z') ^ (6 / 7 : ℂ) = w := by rw [hsc, hzp, hpw]
    have V' := h.fan_view Φ hδ s' (z := δ * z') (by rw [Complex.re_ofReal_mul]; nlinarith) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← hz'n]; exact hwρ)
    rw [hzw] at V'
    rw [V.unique hδ V']
    refine ⟨_, ⟨a, b, rfl⟩, ⟨z', hz', rfl⟩, hr.trans ?_⟩
    rw [hpoly, List.map_map]
    apply rot_of_eq
    apply List.map_congr_left; intro p _; simp only [Function.comp, hsc]
  · rintro ⟨T, ⟨a, b, rfl⟩, ⟨u, hu, hut⟩, hr⟩
    have hure : 100 ≤ u.re := by
      have h1 : 100 * δ ≤ z.re := by linarith
      rw [← hut, Complex.re_ofReal_mul] at h1; nlinarith
    obtain ⟨c, hc, -, hr'⟩ := cone_hex s (u := a) (v := b) (fun p hp => by
      have h1 := hexAt_re hp
      have h2 := hexAt_re hu
      linarith [h1.1, h2.2])
    refine ⟨c, hc, ⟨_, hr'.mem_iff.1 (List.mem_map_of_mem hu), by rw [← hsc, hut, hz]⟩, hr.trans ?_⟩
    have h1 := hr'.map fun p => χ (((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * p)
    rw [List.map_map] at h1
    convert h1 using 2
    ext p; simp only [Function.comp, hsc]

end RoundLean
