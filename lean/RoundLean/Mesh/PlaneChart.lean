/-
A chart on the plane becomes a half-plane chart after a translation (`PlaneChart.toHalf`).  And examples that satisfy the hypotheses of
`mesh_view` and `HalfAtlas.matched`.
-/
import RoundLean.Mesh.HalfPlaneMesh

open Metric Set Filter Topology

namespace RoundLean

/-! ### charts on the plane -/

/-- a flat chart on a disk without walls, aligned with the lattice of the surface -/
structure PlaneChart (R : ℂ → ℂ) (Λ : Set ℂ) (δ : ℝ) (y : ℂ) (ρ : ℝ) (χ : ℂ → ℂ) : Prop where
  flat : FlatMap R (ball y ρ) χ
  inner : ∀ z ∈ ball y ρ, ‖χ z‖ < 1
  latt : ∀ z ∈ ball y ρ, (χ z ∈ Λ ↔ z ∈ latt δ)

/-- **the plane is a half-plane far from its wall**: moved up by a lattice vector, a chart on the plane is a half-plane chart whose
window does not reach the wall.  So `mesh_view` covers the pairs plane/plane and plane/half-plane too. -/
theorem PlaneChart.toHalf {R : ℂ → ℂ} {Λ : Set ℂ} {δ : ℝ} {y : ℂ} {ρ : ℝ} {χ : ℂ → ℂ} (h : PlaneChart R Λ δ y ρ χ) (hδ : 0 < δ)
    (Φ : Set ℂ) : ∃ c ∈ RoundLean.latt δ, (∀ z ∈ ball (y + c) ρ, 0 < z.im) ∧ HalfChart R Λ Φ δ (y + c) ρ fun z => χ (z - c) := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  obtain ⟨n, hn⟩ := exists_nat_gt ((ρ - y.im) / (δ * (√3 / 2)))
  have hpos : 0 < δ * (√3 / 2) := by positivity
  rw [div_lt_iff₀ hpos] at hn
  set c : ℂ := δ * ((0:ℤ) + (n:ℤ) * zeta) with hc
  have hci : c.im = n * (δ * (√3 / 2)) := by rw [hc]; simp [zeta]; ring
  have hcl : c ∈ RoundLean.latt δ := ⟨0, n, rfl⟩
  have hup : ∀ z ∈ ball (y + c) ρ, 0 < z.im := by
    intro z hz
    have h1 := (Complex.abs_im_le_norm (z - (y + c))).trans_lt (mem_ball_iff_norm.1 hz)
    have h2 := (abs_lt.1 h1).1
    rw [Complex.sub_im, Complex.add_im, hci] at h2; linarith
  have hsub : ∀ z ∈ ball (y + c) ρ, z - c ∈ ball y ρ := by
    intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    convert hz using 2; ring
  have hda : ∀ z ∈ ball (y + c) ρ, HasDerivAt (fun z => χ (z - c)) (deriv χ (z - c)) z := by
    intro z hz
    have h1 := (h.flat.diff.differentiableAt (isOpen_ball.mem_nhds (hsub z hz))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => z - c) 1 z := (hasDerivAt_id z).sub_const c
    have h2 := HasDerivAt.comp (h₂ := χ) (h := fun z : ℂ => z - c) z h1 h3
    rw [mul_one] at h2; exact h2
  have H : ModelChart R {z | 0 < z.im} (ball (y + c) ρ) fun z => χ (z - c) := by
    refine ⟨isOpen_lt continuous_const Complex.continuous_im, convex_halfSpace_im_gt 0, isOpen_ball, convex_ball _ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact fun z hz => (hda z hz.2).continuousAt.continuousWithinAt
    · exact fun z hz => (hda z hz.2).differentiableAt.differentiableWithinAt
    · intro z hz; rw [(hda z hz.2).deriv]; exact h.flat.flat _ (hsub z hz.2)
    · exact fun z hz => h.inner _ (hsub z hz.2)
    · intro z hz
      have h1 : z.im = 0 := by
        have := hz.1; rw [Complex.frontier_setOfPred_lt_im] at this; exact this
      have := hup z hz.2; linarith
  refine ⟨c, hcl, hup, H, ?_, ?_⟩
  · intro z hz _
    rw [h.latt _ (hsub z hz)]
    exact ⟨fun h1 => by simpa using add_mem h1 hcl, fun h1 => sub_mem h1 hcl⟩
  · intro x hx; have := hup _ hx; simp at this

/-- a regular hexagon around a lattice point, moved up far enough, is a piece of the half-plane pattern -/
theorem hexAt_mem_halfPat {m n : ℤ} (hn : 6 ≤ n) : hexAt (m + n * zeta) ∈ halfPat := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = ((i + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
  refine ⟨.hex (m + ((i + 1 : ℕ) : ℤ)) (i + 1), show 3 ≤ i + 1 by omega, ?_⟩
  rw [hex_regular _ (by omega)]
  congr 1; rw [omega_eq]; push_cast; ring

/-! ### examples -/

namespace PlaneExample

/-- the Cayley map -/
noncomputable def cay (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

theorem add_I_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem cayInv_cay {z : ℂ} (hz : z + Complex.I ≠ 0) : cayInv (cay z) = z := by
  unfold cayInv cay
  have h2 : (2:ℂ) * Complex.I ≠ 0 := by simp
  have e : 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by field_simp; ring
  rw [e]; field_simp; ring

theorem norm_cay {z : ℂ} (hz : z + Complex.I ≠ 0) :
    Complex.normSq (cay z) = 1 - 4 * z.im / Complex.normSq (z + Complex.I) := by
  have h0 := Complex.normSq_pos.2 hz
  unfold cay
  rw [Complex.normSq_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0.ne', Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

theorem cay_lt {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  have h := add_I_ne hz.le
  have h0 := Complex.normSq_pos.2 h
  have h1 : 0 < 4 * z.im / Complex.normSq (z + Complex.I) := by positivity
  have h2 := norm_cay h
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (cay z)]

theorem cay_eq {z : ℂ} (hz : z.im = 0) : ‖cay z‖ = 1 := by
  have h2 := norm_cay (add_I_ne hz.ge)
  rw [hz, Complex.normSq_eq_norm_sq] at h2
  have : ‖cay z‖ ^ 2 = 1 := by rw [h2]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem cay_diff {z : ℂ} (hz : z + Complex.I ≠ 0) : DifferentiableAt ℂ cay z := by
  unfold cay
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - Complex.I) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I) z := by fun_prop
  exact h1.div h2 hz

theorem cay_flat {z : ℂ} (hz : 0 < z.im) : deriv cay z ^ 6 * diskR (fun _ => 1) (cay z) = 1 := by
  have h := add_I_ne hz.le
  have h1 := (cayInv_differentiableAt (cay_lt hz)).hasDerivAt.comp z (cay_diff h).hasDerivAt
  have h2 : HasDerivAt (cayInv ∘ cay) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [hev] with w hw
    exact cayInv_cay (add_I_ne (le_of_lt hw))
  have h3 := h1.unique h2
  rw [diskR, one_mul, ← mul_pow, mul_comm, h3, one_pow]

/-- the lattice points and the feet of the half-plane, seen in the disk -/
noncomputable def L0 (δ : ℝ) : Set ℂ := cay '' {z | 0 < z.im ∧ z ∈ latt δ}
noncomputable def F0 (δ : ℝ) : Set ℂ := cay '' {z | ∃ k : ℤ, z = ((δ * (2 * k + 3 / 2) : ℝ) : ℂ)}

theorem mem_L0 {δ : ℝ} {z : ℂ} (hz : 0 < z.im) : cay z ∈ L0 δ ↔ z ∈ latt δ := by
  refine ⟨?_, fun h => ⟨z, ⟨hz, h⟩, rfl⟩⟩
  rintro ⟨w, ⟨hw, hw'⟩, e⟩
  rwa [← cayInv_cay (add_I_ne hz.le), ← e, cayInv_cay (add_I_ne hw.le)]

theorem mem_F0 {δ : ℝ} (x : ℝ) : cay x ∈ F0 δ ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2) := by
  constructor
  · rintro ⟨w, ⟨k, rfl⟩, e⟩
    refine ⟨k, ?_⟩
    have h1 := cayInv_cay (add_I_ne (z := (x:ℂ)) (by simp))
    rw [← e, cayInv_cay (add_I_ne (by simp))] at h1
    exact_mod_cast h1.symm
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, rfl⟩

/-- the Cayley map after a motion that keeps the lattice, the feet and, inside the window, the wall -/
theorem chart {δ : ℝ} {ε β y : ℂ} {ρ : ℝ} (h6 : ε ^ 6 = 1) (hβ : β ∈ latt δ)
    (hM : ∀ z ∈ ball y ρ, 0 < z.im → 0 < (ε * z + β).im) (hW : ∀ z ∈ ball y ρ, z.im = 0 → (ε * z + β).im = 0)
    (hF : ∀ x : ℝ, (x:ℂ) ∈ ball y ρ → (cay (ε * x + β) ∈ F0 δ ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2))) :
    HalfChart (diskR fun _ => 1) (L0 δ) (F0 δ) δ y ρ fun z => cay (ε * z + β) := by
  have hd : ∀ z ∈ ball y ρ, 0 ≤ (ε * z + β).im → HasDerivAt (fun z => cay (ε * z + β)) (deriv cay (ε * z + β) * ε) z := by
    intro z _ hz
    have h1 : HasDerivAt (fun z : ℂ => ε * z + β) ε z := by simpa using ((hasDerivAt_id z).const_mul ε).add_const β
    exact (cay_diff (add_I_ne hz)).hasDerivAt.comp z h1
  refine ⟨⟨isOpen_lt continuous_const Complex.continuous_im, convex_halfSpace_im_gt 0, isOpen_ball, convex_ball _ _,
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    have h1 : 0 ≤ z.im := by have := hz.1; rw [Complex.closure_setOfPred_lt_im] at this; exact this
    refine (hd z hz.2 ?_).continuousAt.continuousWithinAt
    rcases h1.eq_or_lt with h2 | h2
    · exact (hW z hz.2 h2.symm).ge
    · exact (hM z hz.2 h2).le
  · exact fun z hz => (hd z hz.2 (hM z hz.2 hz.1).le).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hd z hz.2 (hM z hz.2 hz.1).le).deriv, mul_pow, h6, mul_one]; exact cay_flat (hM z hz.2 hz.1)
  · exact fun z hz => cay_lt (hM z hz.2 hz.1)
  · intro z hz
    refine cay_eq (hW z hz.2 ?_)
    have := hz.1; rw [Complex.frontier_setOfPred_lt_im] at this; exact this
  · intro z hz hz0
    rw [mem_L0 (hM z hz hz0)]
    constructor
    · intro h; have h1 := sub_mem h hβ; rw [add_sub_cancel_right] at h1; exact (latt_unit_iff h6).1 h1
    · intro h; exact add_mem (latt_unit h6 h) hβ
  · exact hF

/-- near the wall: the hypotheses of `mesh_view` hold for the house on `[3/2, 7/2]` (`δ = 1`) and two charts that differ by `2` -/
theorem wall_example : ∃ L ∈ halfPat, ∃ u ∈ L, 0 < u.im ∧ ∃ (y' : ℂ) (χ χ' : ℂ → ℂ),
    HalfChart (diskR fun _ => 1) (L0 1) (F0 1) 1 u 40 χ ∧ HalfChart (diskR fun _ => 1) (L0 1) (F0 1) 1 y' 40 χ' ∧
    0 < y'.im ∧ y' ≠ u ∧ χ u = χ' y' := by
  refine ⟨_, ⟨.house 0, trivial, rfl⟩, (SV.ridge 0).pos + 3 / 2, ?_, ?_, (SV.ridge 0).pos + 3 / 2 - 2, fun z => cay (1 * z + 0),
    fun z => cay (1 * z + 2), chart (by norm_num) (zero_mem _) ?_ ?_ ?_, chart (by norm_num) ⟨2, 0, by simp⟩ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · simp [SC.poly, SC.verts]
  · simp [SV.pos]; norm_num
  · intro z _ h; simpa using h
  · intro z _ h; simpa using h
  · intro x _; rw [one_mul, add_zero]; exact mem_F0 x
  · intro z _ h; simpa using h
  · intro z _ h; simpa using h
  · intro x _
    rw [one_mul, show (x:ℂ) + 2 = ((x + 2 : ℝ) : ℂ) by push_cast; ring, mem_F0]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; linarith⟩
  · simp [SV.pos]; norm_num
  · intro h; have := congrArg Complex.re h; simp at this
  · simp only [one_mul]; congr 1; ring

/-- away from the wall: two charts that differ by a rotation of 60° -/
theorem rot_example : ∃ L ∈ halfPat, ∃ u ∈ L, 0 < u.im ∧ ∃ (y' : ℂ) (χ χ' : ℂ → ℂ),
    HalfChart (diskR fun _ => 1) (L0 1) (F0 1) 1 u 40 χ ∧ HalfChart (diskR fun _ => 1) (L0 1) (F0 1) 1 y' 40 χ' ∧
    0 < y'.im ∧ u = zeta * y' ∧ χ u = χ' y' := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  set u : ℂ := (0 : ℤ) + ((299 + 1 : ℕ) : ℂ) * omega + ⟨1 / 2, √3 / 6⟩ with hu
  set y' : ℂ := (1 - zeta) * u with hy
  have hz1 : zeta * (1 - zeta) = 1 := by linear_combination -zeta_sq
  have hure : u.re = -149.5 := by rw [hu]; simp [omega]; norm_num
  have huim : u.im = 300 * (√3 / 2) + √3 / 6 := by rw [hu]; simp [omega]
  have huy : u = zeta * y' := by rw [hy, ← mul_assoc, hz1, one_mul]
  have hyre : y'.re = 1 / 2 * u.re + √3 / 2 * u.im := by
    rw [hy, Complex.mul_re, Complex.sub_re, Complex.sub_im]; simp only [zeta, Complex.one_re, Complex.one_im]; ring
  have hyim : y'.im = 1 / 2 * u.im - √3 / 2 * u.re := by
    rw [hy, Complex.mul_im, Complex.sub_re, Complex.sub_im]; simp only [zeta, Complex.one_re, Complex.one_im]; ring
  have b : ∀ {c z : ℂ}, z ∈ ball c 40 → |z.re - c.re| < 40 ∧ |z.im - c.im| < 40 := by
    intro c z hz
    have h1 := mem_ball_iff_norm.1 hz
    exact ⟨by simpa using (Complex.abs_re_le_norm (z - c)).trans_lt h1, by simpa using (Complex.abs_im_le_norm (z - c)).trans_lt h1⟩
  have hu0 : 250 < u.im := by rw [huim]; linarith
  have hy0 : 250 < y'.im := by rw [hyim, hure]; linarith
  have hζ : ∀ z ∈ ball y' 40, 0 < (zeta * z + 0).im := by
    intro z hz
    have h1 : zeta * z + 0 = u + zeta * (z - y') := by rw [mul_sub, ← huy]; ring
    have h2 : ‖zeta * (z - y')‖ < 40 := by
      rw [norm_mul, sixth_norm zeta_primitive.pow_eq_one, one_mul]; exact mem_ball_iff_norm.1 hz
    have h4 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h2)).1
    rw [h1, Complex.add_im]; linarith
  have hwin : ∀ z ∈ ball y' 40, z.im ≠ 0 := by
    intro z hz h0; have := (abs_lt.1 (b hz).2).1; rw [h0] at this; linarith
  have hwin' : ∀ z ∈ ball u 40, z.im ≠ 0 := by
    intro z hz h0; have := (abs_lt.1 (b hz).2).1; rw [h0] at this; linarith
  refine ⟨_, ⟨.hex 0 (299 + 1), show 3 ≤ 299 + 1 by norm_num, rfl⟩, u, ?_, by linarith, y', fun z => cay (1 * z + 0),
    fun z => cay (zeta * z + 0), chart (by norm_num) (zero_mem _) ?_ ?_ ?_,
    chart zeta_primitive.pow_eq_one (zero_mem _) (fun z hz _ => hζ z hz) (fun z hz h => absurd h (hwin z hz)) ?_, by linarith, huy, ?_⟩
  · rw [hex_regular 0 (by norm_num)]; simp [hexAt, hu]
  · intro z _ h; simpa using h
  · intro z hz h; exact absurd h (hwin' z hz)
  · intro x hx; exact absurd (by simp) (hwin' x hx)
  · intro x hx; exact absurd (by simp) (hwin x hx)
  · simp only [one_mul, add_zero, ← huy]

/-- the hypotheses of `HalfAtlas.matched` are not empty: the half-plane itself, one window of radius `40` around each point -/
theorem atlas_example : HalfAtlas (diskR fun _ => 1) (L0 1) (F0 1) 1 (fun i : {z : ℂ // 0 < z.im} => i.1) (fun _ => 40)
    fun _ z => cay (1 * z + 0) := by
  refine ⟨fun i => chart (by norm_num) (zero_mem _) ?_ ?_ ?_, ?_, fun i => by norm_num, ?_⟩
  · intro z _ h; simpa using h
  · intro z _ h; simpa using h
  · intro x _; rw [one_mul, add_zero]; exact mem_F0 x
  · intro i z hz w hw h
    simp only [one_mul, add_zero] at h
    rw [← cayInv_cay (add_I_ne hz.1), h, cayInv_cay (add_I_ne hw.1)]
  · intro p hp
    have h0 := one_sub_ne hp
    refine ⟨⟨cayInv p, cayInv_im hp⟩, cayInv p, mem_ball_self (by norm_num), cayInv_im hp, ?_⟩
    have e : cayInv p + Complex.I = 2 * Complex.I / (1 - p) := by unfold cayInv; field_simp; ring
    have e' : cayInv p - Complex.I = 2 * Complex.I * p / (1 - p) := by unfold cayInv; field_simp; ring
    have h2 : (2:ℂ) * Complex.I ≠ 0 := by simp
    rw [one_mul, add_zero, cay, e, e']; field_simp

end PlaneExample

end RoundLean
