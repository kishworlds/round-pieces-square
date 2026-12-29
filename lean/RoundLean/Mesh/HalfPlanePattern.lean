/-
The pattern of cells in the half plane, and: two half-plane charts see the same cells of it.
Main definitions: `halfPat`, `HalfChart`.
-/
import RoundLean.FlatSurface.FlatCharts

open Metric Set Filter Topology

namespace RoundLean

/-! ### the strip pattern in lattice position -/

/-- the pattern of the half-plane: the cells of the strip gadget moved by `3/2`, so that the centres of the hexagons are points of
`ℤ[ζ]` and the feet are the points `3/2 + 2k` -/
def halfPat : Set (List ℂ) := {L | ∃ c : SC, c.Valid ∧ L = c.poly.map (· + 3 / 2)}

/-- translation of the names by `2n` -/
def SV.shift (n : ℤ) : SV → SV
  | foot k => foot (k + n)
  | ridge k => ridge (k + n)
  | eaveL k => eaveL (k + n)
  | eaveR k => eaveR (k + n)
  | up a j => up (a + 2 * n) j
  | dn a j => dn (a + 2 * n) j

def SC.shift (n : ℤ) : SC → SC
  | house k => house (k + n)
  | hex a j => hex (a + 2 * n) j

theorem SV.pos_shift (n : ℤ) (v : SV) : (v.shift n).pos = v.pos + 2 * n := by
  have key : ∀ x y : ℝ, ((⟨x, y⟩ : ℂ) + 2 * (n : ℂ)) = ⟨x + 2 * n, y⟩ := by
    intro x y; apply Complex.ext <;> simp
  have hp : ∀ a : ℤ, (a + 2 * n) % 2 = a % 2 := by intro a; omega
  rcases v with k | k | k | k | ⟨a, j⟩ | ⟨a, j⟩ <;> simp only [shift, pos, hp]
  · rw [key]; congr 1; push_cast; ring
  · rw [key]; congr 1; push_cast; ring
  · rw [key]; congr 1; push_cast; ring
  · rw [key]; congr 1; push_cast; ring
  · split_ifs <;> rw [key] <;> congr 1 <;> push_cast <;> ring
  · split_ifs <;> rw [key] <;> congr 1 <;> push_cast <;> ring

theorem SC.verts_shift (n : ℤ) {c : SC} (hc : c.Valid) : (c.shift n).verts = c.verts.map (SV.shift n) := by
  rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · simp [SC.shift, SC.verts, SV.shift]; ring
  · have : SC.shift n (.hex (2 * k + 3) 3) = .hex (2 * (k + n) + 3) 3 := by simp [SC.shift]; ring
    rw [this, SC.verts_odd, SC.verts_odd]; simp [SV.shift]; omega
  · have : SC.shift n (.hex (2 * k + 4) 3) = .hex (2 * (k + n) + 4) 3 := by simp [SC.shift]; ring
    rw [this, SC.verts_even, SC.verts_even]; simp [SV.shift]; omega
  · simp only [SC.shift]
    rw [SC.verts_high _ hj, SC.verts_high _ hj]; simp [SV.shift]; ring

theorem SC.valid_shift (n : ℤ) {c : SC} (hc : c.Valid) : (c.shift n).Valid := by cases c <;> exact hc

/-- the pattern is invariant under translation by even numbers -/
theorem halfPat_shift (n : ℤ) {L : List ℂ} (h : L ∈ halfPat) : L.map (· + 2 * (n:ℂ)) ∈ halfPat := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c.shift n, SC.valid_shift n hc, ?_⟩
  unfold SC.poly
  rw [SC.verts_shift n hc]
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, SV.pos_shift]; ring

/-! ### regular hexagons -/

theorem omega_eq : omega = zeta - 1 := by apply Complex.ext <;> simp [omega, zeta]; norm_num

/-- from row 6 on the cells are the regular hexagons around the lattice points -/
theorem hex_regular (a : ℤ) {j : ℕ} (hj : 5 ≤ j) :
    (SC.hex a (j + 1)).poly.map (· + 3 / 2) = hexAt (a + ((j + 1 : ℕ) : ℂ) * omega) := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold SC.poly
  rw [SC.verts_high a (show 3 ≤ j by omega)]
  have e1 : j ≠ 3 := by omega
  have e2 : j ≠ 4 := by omega
  have e3 : j + 1 ≠ 3 := by omega
  have e4 : j + 1 ≠ 4 := by omega
  simp only [List.map, hexAt, SV.pos, e1, e2, e3, e4, ite_false, List.cons.injEq, and_true, inv_sqrt3, inv_two_sqrt3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [omega] <;> ring

/-- the rotation by 60° about the centre moves the list of vertices by one place -/
theorem hexAt_zeta (p β : ℂ) : (hexAt p).map (fun z => zeta * z + β) ~r hexAt (zeta * p + β) := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨5, ?_⟩
  simp only [hexAt, List.map, List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [zeta] <;> ring_nf <;> nlinarith [h3]

theorem hexAt_rot {ε : ℂ} (hε : ε ^ 6 = 1) (p β : ℂ) : (hexAt p).map (fun z => ε * z + β) ~r hexAt (ε * p + β) := by
  obtain ⟨i, -, rfl⟩ := sixth_eq_pow hε
  clear hε
  induction i generalizing β with
  | zero =>
    have : (hexAt p).map (fun z => zeta ^ 0 * z + β) = hexAt (zeta ^ 0 * p + β) := by
      simp only [hexAt, List.map, pow_zero, one_mul, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [this]
  | succ i ih =>
    have h1 := (ih 0).map (fun z => zeta * z + β)
    rw [List.map_map] at h1
    have e1 : (fun z => zeta * z + β) ∘ (fun z => zeta ^ i * z + 0) = fun z => zeta ^ (i + 1) * z + β := by
      ext z; simp only [Function.comp]; ring
    rw [e1] at h1
    have h2 := hexAt_zeta (zeta ^ i * p + 0) β
    have e2 : zeta * (zeta ^ i * p + 0) + β = zeta ^ (i + 1) * p + β := by ring
    rw [e2] at h2
    exact h1.trans h2

theorem hexAt_near {p q : ℂ} (h : q ∈ hexAt p) : ‖q - p‖ ≤ 1 := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1
  simp only [hexAt, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [add_sub_cancel_left, Complex.sq_norm, Complex.normSq_apply] <;>
    simp only <;> nlinarith [h3]

/-! ### the size of the cells -/

/-- every cell lies in a square of side 2, and above the wall -/
theorem cell_box {c : SC} (hc : c.Valid) :
    ∃ x y : ℝ, ∀ p ∈ c.poly, |p.re - x| ≤ 1 ∧ |p.im - y| ≤ 1 ∧ 0 ≤ p.im := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · refine ⟨2 * k + 1, 1, ?_⟩
    simp only [SC.poly, SC.verts, List.map, List.mem_cons, List.not_mem_nil, or_false, SV.pos]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [abs_le] <;> push_cast <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · refine ⟨2 * k, 2.25, ?_⟩
    have h1 : (2 * k + 3) % 2 = 1 := by omega
    have h2 : ¬ (2 * k + 2) % 2 = 1 := by omega
    simp only [SC.poly, SC.verts_odd, List.map, List.mem_cons, List.not_mem_nil, or_false, SV.pos, h1, h2, ite_true, ite_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [abs_le] <;> push_cast <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · refine ⟨2 * k + 1, 2.25, ?_⟩
    have h1 : (2 * k + 3) % 2 = 1 := by omega
    have h2 : ¬ (2 * k + 4) % 2 = 1 := by omega
    simp only [SC.poly, SC.verts_even, List.map, List.mem_cons, List.not_mem_nil, or_false, SV.pos, h1, h2, ite_true, ite_false]
    rintro p (rfl | rfl | rfl | rfl | rfl) <;> simp only [abs_le] <;> push_cast <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rcases (show j = 3 ∨ j = 4 ∨ 5 ≤ j by omega) with rfl | rfl | h5
    · refine ⟨a - 7 / 2, 3.3, ?_⟩
      simp only [SC.poly, SC.verts_high a le_rfl, List.map, List.mem_cons, List.not_mem_nil, or_false, SV.pos]
      norm_num
      rcases Int.emod_two_eq_zero_or_one a with h | h
      · have h' : (a - 1) % 2 = 1 := by omega
        simp only [h, h', ite_true, ite_false, zero_ne_one, abs_le]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith
      · have h' : (a - 1) % 2 = 0 := by omega
        simp only [h, h', ite_true, ite_false, zero_ne_one, abs_le]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨a - 4, 4.3, ?_⟩
      simp only [SC.poly, SC.verts_high a (show 3 ≤ 4 by norm_num), List.map, List.mem_cons, List.not_mem_nil, or_false, SV.pos,
        inv_sqrt3, inv_two_sqrt3]
      norm_num
      rcases Int.emod_two_eq_zero_or_one a with h | h
      · have h' : (a - 1) % 2 = 1 := by omega
        simp only [h, h', ite_true, ite_false, zero_ne_one, abs_le]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith
      · have h' : (a - 1) % 2 = 0 := by omega
        simp only [h, h', ite_true, ite_false, zero_ne_one, abs_le]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith
    · have hr := hex_regular a h5
      set P : ℂ := a + ((j + 1 : ℕ) : ℂ) * omega with hP
      refine ⟨P.re - 3 / 2, P.im, fun p hp => ?_⟩
      have h1 : p + 3 / 2 ∈ hexAt P := by rw [← hr]; exact List.mem_map_of_mem hp
      have h2 := hexAt_near h1
      have h4 := (Complex.abs_re_le_norm _).trans h2
      have h5' := (Complex.abs_im_le_norm _).trans h2
      have him : P.im = (j + 1) * (√3 / 2) := by rw [hP]; simp [omega]
      have hj5 : (5:ℝ) ≤ j := by exact_mod_cast h5
      have e1 : (p + 3 / 2 - P).re = p.re - (P.re - 3 / 2) := by simp; ring
      have e2 : (p + 3 / 2 - P).im = p.im - P.im := by simp
      rw [e1] at h4; rw [e2] at h5'
      refine ⟨h4, h5', ?_⟩
      have := (abs_le.1 h5').1
      rw [him] at this
      nlinarith

theorem halfPat_diam {L : List ℂ} (h : L ∈ halfPat) {p q : ℂ} (hp : p ∈ L) (hq : q ∈ L) : ‖p - q‖ ≤ 3 := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨x, y, hb⟩ := cell_box hc
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨h1, h2, -⟩ := hb p' hp'
  obtain ⟨h3, h4, -⟩ := hb q' hq'
  rw [abs_le] at h1 h2 h3 h4
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3) two_ne_zero).1
  rw [add_sub_add_right_eq_sub, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have h5 : |p'.re - q'.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h6 : |p'.im - q'.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h7 := sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2
  have h8 := sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
  nlinarith

theorem halfPat_im {L : List ℂ} (h : L ∈ halfPat) {p : ℂ} (hp : p ∈ L) : 0 ≤ p.im := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨x, y, hb⟩ := cell_box hc
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  simpa using (hb p' hp').2.2

/-- either the piece is near the wall, or it is a regular hexagon of row `≥ 6` -/
theorem halfPat_cases {L : List ℂ} (h : L ∈ halfPat) :
    (∀ p ∈ L, p.im ≤ 6) ∨ ∃ (a : ℤ) (j : ℕ), 5 ≤ j ∧ L = hexAt (a + ((j + 1 : ℕ) : ℂ) * omega) := by
  have hL := h
  obtain ⟨c, hc, rfl⟩ := h
  by_cases h5 : ∃ (a : ℤ) (j : ℕ), 5 ≤ j ∧ c = .hex a (j + 1)
  · obtain ⟨a, j, hj, rfl⟩ := h5
    exact Or.inr ⟨a, j, hj, hex_regular a hj⟩
  · left
    -- some vertex is at height at most 3.7, and the diameter does the rest except for row 5
    obtain ⟨hs1, hs2⟩ := sqrt3_bounds
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    simp only [SC.poly, List.mem_map] at hp'
    obtain ⟨v, hv, rfl⟩ := hp'
    have key : ∀ v : SV, (match v with | .up _ j => j ≤ 5 | .dn _ j => j ≤ 5 | _ => True) → (v.pos + 3 / 2).im ≤ 6 := by
      intro v hv
      rcases v with k | k | k | k | ⟨b, i⟩ | ⟨b, i⟩
      · simp [SV.pos]
      · simp [SV.pos]; norm_num
      · simp [SV.pos]; norm_num
      · simp [SV.pos]; norm_num
      · simp only at hv
        have : (i:ℝ) ≤ 5 := by exact_mod_cast hv
        simp only [SV.pos, inv_two_sqrt3]
        split_ifs <;> simp <;> norm_num <;> nlinarith
      · simp only at hv
        have : (i:ℝ) ≤ 5 := by exact_mod_cast hv
        simp only [SV.pos, inv_sqrt3]
        split_ifs <;> simp <;> norm_num <;> nlinarith
    apply key
    rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
    · simp only [SC.verts, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp only [SC.verts_odd, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [SC.verts_even, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
    · have : j < 5 := by by_contra hcon; exact h5 ⟨a, j, by omega, rfl⟩
      simp only [SC.verts_high a hj, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-! ### two charts -/

/-- a half-plane chart with centre `y` and radius `ρ`, aligned with the lattice `Λ` and the feet `Φ` of the surface -/
structure HalfChart (R : ℂ → ℂ) (Λ Φ : Set ℂ) (δ : ℝ) (y : ℂ) (ρ : ℝ) (χ : ℂ → ℂ) : Prop
    extends ModelChart R {z | 0 < z.im} (ball y ρ) χ where
  latt : ∀ z ∈ ball y ρ, 0 < z.im → (χ z ∈ Λ ↔ z ∈ latt δ)
  feet : ∀ x : ℝ, (x:ℂ) ∈ ball y ρ → (χ x ∈ Φ ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2))

/-- **two half-plane charts see the same cells**: let `L` be a piece of the pattern in the chart `χ`, and let one of its vertices `δu`, not on
the wall, be the same point of the surface as the point `t'` of the chart `χ'`, both at distance `15δ` from the rims of the windows.  Then in the chart `χ'` the piece is again a piece of
the pattern (up to the place where the list of vertices begins), near `t'`. -/
theorem mesh_view {R : ℂ → ℂ} {Λ Φ : Set ℂ} {δ : ℝ} {y y' : ℂ} {ρ ρ' : ℝ} {χ χ' : ℂ → ℂ} (hδ : 0 < δ)
    (A : HalfChart R Λ Φ δ y ρ χ) (A' : HalfChart R Λ Φ δ y' ρ' χ')
    {L : List ℂ} (hL : L ∈ halfPat) {u : ℂ} (hu : u ∈ L) (hu0 : 0 < u.im) (hub : δ * u ∈ ball y (ρ - 15 * δ))
    {t' : ℂ} (ht0 : 0 < t'.im) (htb : t' ∈ ball y' (ρ' - 15 * δ)) (e : χ (δ * u) = χ' t') :
    ∃ L' ∈ halfPat, (L.map fun p => χ (δ * p)) ~r (L'.map fun p => χ' (δ * p)) ∧ ∀ p ∈ L', ‖δ * p - t'‖ ≤ 3 * δ := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hδ0 : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hin : ∀ p : ℂ, 0 < (δ * p).im ↔ 0 < p.im := fun p => by rw [Complex.im_ofReal_mul]; exact mul_pos_iff_of_pos_left hδ
  have hin' : ∀ p : ℂ, 0 ≤ (δ * p).im ↔ 0 ≤ p.im := fun p => by rw [Complex.im_ofReal_mul]; exact mul_nonneg_iff_of_pos_left hδ
  have hcl : closure {z : ℂ | 0 < z.im} = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hub' := mem_ball_iff_norm.1 hub
  have htb' := mem_ball_iff_norm.1 htb
  obtain ⟨ε, h6, he⟩ := chart_transition A.toModelChart A'.toModelChart (t := δ * u) (t' := t')
    ⟨(hin u).2 hu0, ball_subset_ball (by linarith) hub⟩ ⟨ht0, ball_subset_ball (by linarith) htb⟩ e
  have hεn := sixth_norm h6
  -- the transition in units of `δ`
  set β : ℂ := t' / δ - ε * u with hβ
  have hσ : ∀ p : ℂ, t' + ε * (δ * p - δ * u) = δ * (ε * p + β) := by intro p; rw [hβ]; field_simp; ring
  have hσn : ∀ p : ℂ, ‖(δ:ℂ) * (ε * p + β) - t'‖ = δ * ‖p - u‖ := by
    intro p
    rw [← hσ p, add_sub_cancel_left, norm_mul, hεn, one_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hb : ∀ p : ℂ, ‖p - u‖ ≤ 15 → (δ:ℂ) * p ∈ ball y ρ ∧ (δ:ℂ) * (ε * p + β) ∈ ball y' ρ' := by
    intro p hp
    have h15 : δ * ‖p - u‖ ≤ δ * 15 := mul_le_mul_of_nonneg_left hp hδ.le
    constructor
    · rw [mem_ball_iff_norm]
      calc ‖(δ:ℂ) * p - y‖ = ‖((δ:ℂ) * p - δ * u) + (δ * u - y)‖ := by congr 1; ring
        _ ≤ ‖(δ:ℂ) * p - δ * u‖ + ‖δ * u - y‖ := norm_add_le _ _
        _ = δ * ‖p - u‖ + ‖δ * u - y‖ := by
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        _ < ρ := by linarith
    · rw [mem_ball_iff_norm]
      calc ‖(δ:ℂ) * (ε * p + β) - y'‖ = ‖((δ:ℂ) * (ε * p + β) - t') + (t' - y')‖ := by congr 1; ring
        _ ≤ ‖(δ:ℂ) * (ε * p + β) - t'‖ + ‖t' - y'‖ := norm_add_le _ _
        _ < ρ' := by rw [hσn]; linarith
  have key : ∀ p : ℂ, 0 ≤ p.im → ‖p - u‖ ≤ 15 → 0 ≤ (ε * p + β).im ∧ χ (δ * p) = χ' (δ * (ε * p + β)) ∧
      (0 < p.im ↔ 0 < (ε * p + β).im) := by
    intro p hp0 hp
    obtain ⟨h1, h2⟩ := hb p hp
    have := he (δ * p) ⟨by rw [hcl]; exact (hin' p).2 hp0, h1⟩ (by rw [hσ]; exact h2)
    rw [hσ, hcl] at this
    obtain ⟨h3, h4, h5⟩ := this
    exact ⟨(hin' _).1 h3, h4, by rw [← hin p, ← hin (ε * p + β)]; exact h5⟩
  -- it is enough to recognize the image of the list
  suffices h : ∃ L' ∈ halfPat, L.map (fun p => ε * p + β) ~r L' by
    obtain ⟨L', hL', hr⟩ := h
    refine ⟨L', hL', ?_, ?_⟩
    · have h1 := hr.map fun p => χ' (δ * p)
      rw [List.map_map] at h1
      have h2 : L.map (fun p => χ (δ * p)) = L.map ((fun p => χ' (δ * p)) ∘ fun p => ε * p + β) :=
        List.map_congr_left fun p hp => (key p (halfPat_im hL hp) ((halfPat_diam hL hp hu).trans (by norm_num))).2.1
      rw [h2]; exact h1
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hr.mem_iff.2 hp)
      rw [hσn, mul_comm]
      exact mul_le_mul_of_nonneg_right (halfPat_diam hL hq hu) hδ.le
  rcases halfPat_cases hL with hlow | ⟨a, j, hj, rfl⟩
  · -- near the wall: the transition is a translation along the wall by an even number
    have hu6 := hlow u hu
    have hreal : ∀ r : ℝ, |r - u.re| ≤ 3 → ‖(r:ℂ) - u‖ ≤ 15 := by
      intro r hr
      have := Complex.norm_le_abs_re_add_abs_im ((r:ℂ) - u)
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hu0] at this
      linarith
    have hw : ∀ r : ℝ, |r - u.re| ≤ 3 → ε.im * r + β.im = 0 := by
      intro r hr
      obtain ⟨h1, -, h3⟩ := key r (by simp) (hreal r hr)
      have h4 : ¬ 0 < (ε * r + β).im := fun h => by have := h3.2 h; simp at this
      have h5 : (ε * r + β).im = ε.im * r + β.im := by simp
      rw [h5] at h1 h4; linarith
    have h1 := hw u.re (by simp)
    have h2 := hw (u.re + 1) (by simp)
    have hεi : ε.im = 0 := by linarith
    have hβi : β.im = 0 := by rw [hεi] at h1; linarith
    have hεr : 0 < ε.re := by
      have h3 := (key u hu0.le (by simp)).2.2.1 hu0
      have h4 : (ε * u + β).im = ε.re * u.im := by simp [hεi, hβi]
      rw [h4] at h3; exact (mul_pos_iff_of_pos_right hu0).1 h3
    have hε1 : ε = 1 := by
      have h3 : ε = (ε.re : ℂ) := by apply Complex.ext <;> simp [hεi]
      have h4 : |ε.re| = 1 := by rw [← hεn, h3]; simp
      rw [h3, show ε.re = 1 by rwa [abs_of_pos hεr] at h4]; simp
    -- a foot near `u`
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |((2 * k + 3 / 2 : ℝ)) - u.re| ≤ 3 := by
      refine ⟨round ((u.re - 3 / 2) / 2), ?_⟩
      have := abs_sub_round ((u.re - 3 / 2) / 2)
      rw [abs_le] at this ⊢
      constructor <;> linarith
    set r : ℝ := 2 * k + 3 / 2 with hr
    obtain ⟨hr1, hr2⟩ := hb r (hreal r hk)
    obtain ⟨-, hr3, -⟩ := key r (by simp) (hreal r hk)
    have hβr : β = (β.re : ℂ) := by apply Complex.ext <;> simp [hβi]
    have hφ : χ ((δ * r : ℝ):ℂ) ∈ Φ := (A.feet (δ * r) (by push_cast; exact hr1)).2 ⟨k, by rw [hr]⟩
    have e1 : (δ:ℂ) * (ε * r + β) = ((δ * (r + β.re) : ℝ) : ℂ) := by rw [hε1, hβr]; push_cast; simp
    rw [show ((δ * r : ℝ):ℂ) = δ * r by push_cast; ring, hr3, e1] at hφ
    rw [e1] at hr2
    obtain ⟨k', hk'⟩ := (A'.feet _ hr2).1 hφ
    have h7 : r + β.re = 2 * k' + 3 / 2 := mul_left_cancel₀ hδ.ne' hk'
    have hβ2 : β = 2 * ((k' - k : ℤ) : ℂ) := by
      rw [hβr, show β.re = 2 * ((k' - k : ℤ) : ℝ) by rw [hr] at h7; push_cast; linarith]; push_cast; ring
    refine ⟨_, halfPat_shift (k' - k) hL, ?_⟩
    rw [hε1, hβ2]; simp only [one_mul]
    exact List.IsRotated.refl _
  · -- a regular hexagon: its centre is a lattice point, and so is the image of the centre
    set P : ℂ := a + ((j + 1 : ℕ) : ℂ) * omega with hP
    have hj5 : (5:ℝ) ≤ j := by exact_mod_cast hj
    have hPim : P.im = (j + 1) * (√3 / 2) := by rw [hP]; simp [omega]
    have hP5 : 5.19 ≤ P.im := by rw [hPim]; nlinarith
    have hPu : ‖P - u‖ ≤ 1 := by rw [norm_sub_rev]; exact hexAt_near hu
    obtain ⟨-, h1, h2⟩ := key P (by linarith) (by linarith)
    have hσP := h2.1 (by linarith)
    have hmem : (δ:ℂ) * (ε * P + β) ∈ RoundLean.latt δ := by
      rw [← A'.latt _ (hb P (by linarith)).2 ((hin _).2 hσP), ← h1, A.latt _ (hb P (by linarith)).1 ((hin _).2 (by linarith))]
      refine ⟨a - (j + 1), j + 1, ?_⟩
      rw [hP, omega_eq]; push_cast; ring
    obtain ⟨m, n, hmn⟩ := hmem
    have hQ : ε * P + β = m + n * zeta := mul_left_cancel₀ hδ0 hmn
    have hQim : (ε * P + β).im = n * (√3 / 2) := by rw [hQ]; simp [zeta]
    have hn : 6 ≤ n := by
      by_contra hcon
      have hn5 : (n:ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
      have hQ5 : (ε * P + β).im ≤ 4.4 := by rw [hQim]; nlinarith
      -- the point of the wall below the image of the centre, pulled back
      set r' : ℝ := (ε * P + β).re with hr'
      set q : ℂ := ε⁻¹ * (r' - β) with hq
      have hε0 := sixth_ne h6
      have hσq : ε * q + β = r' := by rw [hq, mul_inv_cancel_left₀ hε0]; ring
      have hqP : ‖q - P‖ ≤ 4.4 := by
        have h3 : ε * (q - P) = (r' : ℂ) - (ε * P + β) := by rw [← hσq]; ring
        have h4 : ‖q - P‖ = ‖(r' : ℂ) - (ε * P + β)‖ := by rw [← h3, norm_mul, hεn, one_mul]
        have h5 : (r' : ℂ) - (ε * P + β) = ((-(ε * P + β).im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hr']
        rw [h4, h5, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg hσP.le]
        exact hQ5
      have hqim : 0 < q.im := by
        have := (abs_le.1 ((Complex.abs_im_le_norm (q - P)).trans hqP)).1
        rw [Complex.sub_im] at this; linarith
      have hqu : ‖q - u‖ ≤ 15 := by
        calc ‖q - u‖ = ‖(q - P) + (P - u)‖ := by congr 1; ring
          _ ≤ ‖q - P‖ + ‖P - u‖ := norm_add_le _ _
          _ ≤ 15 := by linarith
      have := (key q hqim.le hqu).2.2.1 hqim
      rw [hσq] at this; simp at this
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = ((i + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
    have hi : 5 ≤ i := by omega
    refine ⟨_, ⟨.hex (m + ((i + 1 : ℕ) : ℤ)) (i + 1), show 3 ≤ i + 1 by omega, rfl⟩, ?_⟩
    rw [hex_regular _ hi]
    have h8 := hexAt_rot h6 P β
    have e8 : ε * P + β = ((m + ((i + 1 : ℕ) : ℤ) : ℤ) : ℂ) + ((i + 1 : ℕ) : ℂ) * omega := by
      rw [hQ, omega_eq]; push_cast; ring
    rwa [e8] at h8

end RoundLean
