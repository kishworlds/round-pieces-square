/-
The pattern of cells in the wedge of angle 120°.  Far from the corner it is the pattern of the half plane along wall 1 or along wall 2.
Main definitions: `hexPat`, `WCell`.
-/
import RoundLean.Mesh.PlaneChart
import RoundLean.Gadgets.CornerFar

open Metric Set

namespace RoundLean

/-! ### the plane and the half-plane -/

/-- the pattern of the plane: the regular hexagons around the points of `ℤ[ζ]` -/
def hexPat : Set (List ℂ) := {T | ∃ u v : ℤ, T = hexAt (u + v * zeta)}

theorem hexAt_im {p q : ℂ} (h : q ∈ hexAt p) : |q.im - p.im| ≤ √3 / 3 ∧ |(mir120 q).im - (mir120 p).im| ≤ √3 / 3 ∧
    |q.re - p.re| ≤ 1 / 2 := by
  have h0 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  simp only [hexAt, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    simp [mir120, omega] <;> linarith

theorem halfPat_low {L : List ℂ} (h : L ∈ halfPat) :
    (∀ p ∈ L, p.im < 5) ∨ ∃ (a : ℤ) (j : ℕ), 5 ≤ j ∧ L = hexAt (a + ((j + 1 : ℕ) : ℂ) * omega) := by
  obtain ⟨c, hc, rfl⟩ := h
  by_cases h5 : ∃ (a : ℤ) (j : ℕ), 5 ≤ j ∧ c = .hex a (j + 1)
  · obtain ⟨a, j, hj, rfl⟩ := h5
    exact Or.inr ⟨a, j, hj, hex_regular a hj⟩
  · left
    obtain ⟨hs1, hs2⟩ := sqrt3_bounds
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    simp only [SC.poly, List.mem_map] at hp'
    obtain ⟨v, hv, rfl⟩ := hp'
    have key : ∀ v : SV, (match v with | .up _ j => j ≤ 5 | .dn _ j => j ≤ 5 | _ => True) → (v.pos + 3 / 2).im < 5 := by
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

/-- **half plane and plane**: higher than 5 the patterns of the half-plane and of the plane are the same -/
theorem half_plane_iff {T : List ℂ} (hT : ∃ z ∈ T, 5 < z.im) : (∃ T' ∈ halfPat, T ~r T') ↔ ∃ T' ∈ hexPat, T ~r T' := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  obtain ⟨z, hz, hz5⟩ := hT
  constructor
  · rintro ⟨T', hT', hr⟩
    rcases halfPat_low hT' with h | ⟨a, j, -, rfl⟩
    · exact absurd (h z (hr.mem_iff.1 hz)) (not_lt.2 hz5.le)
    · refine ⟨_, ⟨a - (j + 1), j + 1, ?_⟩, hr⟩
      congr 1; rw [omega_eq]; push_cast; ring
  · rintro ⟨_, ⟨u, v, rfl⟩, hr⟩
    refine ⟨_, hexAt_mem_halfPat (m := u) (n := v) ?_, hr⟩
    have h1 := (abs_le.1 (hexAt_im (hr.mem_iff.1 hz)).1).2
    have h2 : (u + v * zeta : ℂ).im = v * (√3 / 2) := by simp [zeta]
    rw [h2] at h1
    by_contra hcon
    have : (v:ℝ) ≤ 5 := by exact_mod_cast (show v ≤ 5 by omega)
    nlinarith

theorem hexPat_move {T : List ℂ} (hT : T ∈ hexPat) {ε b : ℂ} (h6 : ε ^ 6 = 1) (hb : b ∈ latt 1) :
    ∃ T' ∈ hexPat, (T.map fun z => ε * z + b) ~r T' := by
  obtain ⟨u, v, rfl⟩ := hT
  have h1 : (u + v * zeta : ℂ) ∈ latt 1 := ⟨u, v, by simp⟩
  obtain ⟨u', v', h2⟩ := add_mem (latt_unit h6 h1) hb
  refine ⟨_, ⟨u', v', rfl⟩, ?_⟩
  have := hexAt_rot h6 (u + v * zeta) b
  rwa [h2, Complex.ofReal_one, one_mul] at this

/-- the half-plane pattern is symmetric with respect to the line `x = 1/2` -/
theorem halfPat_refl {L : List ℂ} (h : L ∈ halfPat) : ∃ L' ∈ halfPat, (L.map fun z => 1 - (starRingEnd ℂ) z).reverse ~r L' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨h1, h2⟩ := strip_symmetric (-1) hc
  refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
  have h3 := (h2.map SV.pos).map (· + 3 / 2)
  unfold SC.poly
  refine List.IsRotated.symm ?_
  convert h3 using 1
  rw [List.map_reverse, List.map_reverse]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, SV.pos_refl, map_add, map_div₀, map_ofNat]
  push_cast; ring

/-! ### reflection of the wedge -/

theorem mir120_im (z : ℂ) : (mir120 z).im = (√3 * z.re + z.im) / 2 := by simp [mir120, omega]; ring

theorem norm_mir120 (z : ℂ) : ‖mir120 z‖ = ‖z‖ := by rw [mir120, norm_mul, norm_omega, one_mul, Complex.norm_conj]

/-- the reflection of the wedge, followed by that of the half-plane, is a rotation -/
theorem refl_mir (z : ℂ) : 1 - (starRingEnd ℂ) (mir120 z) = zeta * z + 1 := by
  apply Complex.ext <;> simp [mir120, omega, zeta] <;> ring

theorem CV.tabulated_mirror (v : CV) : v.mirror.Tabulated ↔ v.Tabulated := by
  unfold CV.Tabulated
  rw [CV.mirror_mirror]
  have : v.mirror = .tip ↔ v = .tip := ⟨fun h => by rw [← v.mirror_mirror, h]; rfl, fun h => by rw [h]; rfl⟩
  rw [this]; tauto

theorem CV.tab_small {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (ha' : a ≤ 4) (hb' : b ≤ 4) : (CV.up a b).Tabulated ∧ (CV.dn a b).Tabulated := by
  have h3 : a = 3 ∨ a = 4 := by omega
  have h4 : b = 3 ∨ b = 4 := by omega
  rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> exact ⟨Or.inr (by decide +kernel), Or.inr (by decide +kernel)⟩

/-- the flat position of the mirror image -/
theorem CV.flat_mirror {v : CV} (hv : v.Ok) (ht : ¬ v.Tabulated) : v.mirror.flat = mir120 v.flat := by
  have hup : ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → ¬ (CV.up a b).Tabulated → (CV.dn b a).flat = mir120 (CV.up a b).flat := by
    intro a b ha hb ht
    by_cases h1 : 5 ≤ a
    · by_cases h2 : 5 ≤ b
      · rw [flat_dn h2, strip_regular_dn b a h1, flat_up h1, strip_regular_up a b h2, regular_mirror]
      · rw [flat_up h1]; simp only [CV.flat, h2, false_and, ite_false]
    · by_cases h2 : 5 ≤ b
      · rw [flat_dn h2]; simp only [CV.flat, h1, false_and, ite_false]; rw [mir120_mir120]
      · exact absurd (tab_small ha hb (by omega) (by omega)).1 ht
  rcases v with _ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact absurd (Or.inl rfl) ht
  · rfl
  · simp only [mirror, Wall.other, flat, mir120_mir120]
  · rfl
  · simp only [mirror, Wall.other, flat, mir120_mir120]
  · rfl
  · simp only [mirror, Wall.other, flat, mir120_mir120]
  · rfl
  · simp only [mirror, Wall.other, flat, mir120_mir120]
  · exact hup a b hv.1 hv.2 ht
  · have h1 := hup b a hv.2 hv.1 (by rw [← tabulated_mirror] at ht; exact ht)
    simp only [mirror]; rw [h1, mir120_mir120]

/-! ### cells without tabulated vertices -/

/-- `T` is a cell of the wedge pattern without tabulated vertices, given by the flat positions, up to the beginning of the list -/
def WCell (T : List ℂ) : Prop := ∃ c : CC, c.Valid ∧ (∀ v ∈ c.verts, ¬ v.Tabulated) ∧ T ~r c.verts.map CV.flat

theorem WCell.mirror {T : List ℂ} (h : WCell T) : WCell (T.map mir120).reverse := by
  obtain ⟨c, hc, ht, hr⟩ := h
  obtain ⟨h1, h2⟩ := CC.verts_mirror hc
  refine ⟨c.mirror, h1, ?_, ?_⟩
  · intro v hv
    have h3 := h2.mem_iff.1 hv
    rw [List.mem_reverse, List.mem_map] at h3
    obtain ⟨w, hw, rfl⟩ := h3
    rw [CV.tabulated_mirror]; exact ht w hw
  · have h3 := (hr.map mir120).reverse
    refine h3.trans ?_
    have h4 := (h2.map CV.flat).symm
    convert h4 using 1
    rw [List.map_reverse, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact (CV.flat_mirror (verts_ok hc v hv) (ht v hv)).symm

theorem CV.IsFar.not_tab {v : CV} (h : v.IsFar) : ¬ v.Tabulated := by
  obtain ⟨h0, h1, h2, -⟩ := h
  rintro (h | h | h)
  · exact h0 h
  · rw [small_of_tab h] at h1; exact absurd h1 (by simp)
  · rw [small_of_tab h] at h2; exact absurd h2 (by simp)

/-- cells whose vertices have their flat positions in the strip along wall 1 -/
theorem flat_strip {c : CC} {c' : SC} (h1 : ∀ v ∈ c.verts, v ≠ .tip ∧ v.flat = v.strip) (h2 : c.verts.map CV.toSV = c'.verts) :
    c.verts.map CV.flat = c'.poly.map (· + 3 / 2) := by
  unfold SC.poly
  rw [← h2, List.map_map, List.map_map]
  apply List.map_congr_left
  intro v hv
  obtain ⟨h3, h4⟩ := h1 v hv
  simp only [Function.comp]
  rw [h4, CV.strip_eq h3, add_comm]

theorem hex_strip {a b : ℕ} (ha : 6 ≤ a) (hb : 3 ≤ b) :
    (∀ v ∈ (CC.C a b).verts, v ≠ .tip ∧ v.flat = v.strip) ∧ (CC.C a b).verts.map CV.toSV = (SC.hex a b).verts := by
  by_cases h3 : b = 3
  · subst h3
    by_cases h2 : a % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 5 := ⟨(a - 5) / 2, by omega⟩
      constructor
      · intro v hv
        rw [CC.verts_odd1] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp, flat_up (by omega)⟩
        · exact ⟨by simp, flat_dn (by omega)⟩
        · exact ⟨by simp, flat_up (by omega)⟩
        all_goals exact ⟨by simp, rfl⟩
      · rw [CC.verts_odd1, show (((2 * k + 5 : ℕ)) : ℤ) = 2 * ((k : ℤ) + 1) + 3 by push_cast; ring, SC.verts_odd]
        simp [CV.toSV]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 4 := ⟨(a - 4) / 2, by omega⟩
      constructor
      · intro v hv
        rw [CC.verts_even1] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp, flat_up (by omega)⟩
        · exact ⟨by simp, flat_dn (by omega)⟩
        · exact ⟨by simp, flat_up (by omega)⟩
        all_goals exact ⟨by simp, rfl⟩
      · rw [CC.verts_even1, show (((2 * k + 4 : ℕ)) : ℤ) = 2 * (k : ℤ) + 4 by push_cast; ring, SC.verts_even]
        simp [CV.toSV]
  · obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ i, b = i + 1 := ⟨b - 1, by omega⟩
    constructor
    · intro v hv
      rw [CC.verts_six (by omega) (by omega)] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨by simp, flat_up (by omega)⟩ | exact ⟨by simp, flat_dn (by omega)⟩
    · rw [CC.verts_six (by omega) (by omega), SC.verts_high _ (by omega)]
      simp [CV.toSV]

/-- the low cells of the strip are not far to the right of their number -/
theorem hex_low {a : ℤ} {j : ℕ} (h3 : 3 ≤ j) (h5 : j ≤ 5) {p : ℂ} (hp : p ∈ (SC.hex a j).poly.map (· + 3 / 2)) :
    p.re ≤ a - 1 / 2 ∧ 0 ≤ p.im ∧ p.im < 5 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have him := halfPat_im ⟨.hex a j, h3, rfl⟩ hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp'
  suffices h : (v.pos + 3 / 2).re ≤ a - 1 / 2 ∧ (v.pos + 3 / 2).im < 5 from ⟨h.1, him, h.2⟩
  have hm : a % 2 = 0 ∧ (a - 1) % 2 = 1 ∨ a % 2 = 1 ∧ (a - 1) % 2 = 0 := by omega
  interval_cases j
  · rcases SC.hex3 a with ⟨-, k, rfl⟩ | ⟨-, k, rfl⟩
    · have e1 : (2 * k + 3) % 2 = 1 := by omega
      have e2 : ¬ (2 * k + 2) % 2 = 1 := by omega
      rw [SC.verts_odd] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SV.pos, e1, e2] <;> constructor <;> norm_num <;> linarith
    · have e1 : (2 * k + 3) % 2 = 1 := by omega
      have e2 : ¬ (2 * k + 4) % 2 = 1 := by omega
      rw [SC.verts_even] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [SV.pos, e1, e2] <;> constructor <;> norm_num <;> linarith
  · rw [show (4:ℕ) = 3 + 1 from rfl, SC.verts_high a le_rfl] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SV.pos, e1, e2] <;> constructor <;> norm_num <;> linarith
  · rw [show (5:ℕ) = 4 + 1 from rfl, SC.verts_high a (by norm_num)] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [SV.pos, inv_sqrt3, inv_two_sqrt3, e1, e2] <;> simp <;>
        constructor <;> norm_num <;> linarith

theorem norm_gt_ten {z : ℂ} (h : 10 < ‖z‖) : 100 < z.re ^ 2 + z.im ^ 2 := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith

/-- vertices of cells of the first rows along wall 2 -/
theorem near_two {a b : ℕ} (hb : 3 ≤ b) (ha : 3 ≤ a) (ha5 : a ≤ 5) (ht : ∀ v ∈ (CC.C a b).verts, ¬ v.Tabulated) :
    ∀ v ∈ (CC.C a b).verts, (mir120 v.flat).im < 5 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have two : ∀ v : CV, (∃ k, v = .foot .two k ∨ v = .ridge .two k ∨ v = .eaveL .two k ∨ v = .eaveR .two k) → (mir120 v.flat).im < 5 := by
    rintro v ⟨k, rfl | rfl | rfl | rfl⟩ <;> simp only [CV.flat, mir120_mir120, CV.strip, SV.pos] <;> simp <;> norm_num
  have one : ∀ v : CV, (∃ k ≤ 1, v = .ridge .one k ∨ v = .eaveL .one k ∨ v = .eaveR .one k) → v.Tabulated := by
    rintro v ⟨k, hk, h⟩
    interval_cases k <;> rcases h with rfl | rfl | rfl <;> exact Or.inr (by decide +kernel)
  have hrow : ∀ (z : ℤ) (x : ℕ), 3 ≤ x → x ≤ 5 → (3 / 2 + (SV.up z x).pos).im < 5 ∧ (3 / 2 + (SV.dn z x).pos).im < 5 := by
    intro z x h3 h5
    interval_cases x <;> constructor <;> simp only [SV.pos, inv_sqrt3, inv_two_sqrt3] <;> split_ifs <;> simp <;> norm_num <;> linarith
  have hx : ∀ x y : ℕ, 3 ≤ x → x ≤ 5 → 3 ≤ y → (¬ (CV.up x y).Tabulated → (mir120 (CV.up x y).flat).im < 5) ∧
      (¬ (CV.dn x y).Tabulated → (mir120 (CV.dn x y).flat).im < 5) := by
    intro x y h3 h5 hy
    constructor
    · intro ht
      rw [← CV.flat_mirror (v := .up x y) ⟨h3, hy⟩ ht]
      simp only [CV.mirror]
      by_cases h : 5 ≤ y
      · rw [flat_dn h]; exact (hrow y x h3 h5).2
      · by_cases h' : 5 ≤ x
        · obtain rfl : x = 5 := by omega
          exfalso; apply ht; interval_cases y <;> exact Or.inr (by decide +kernel)
        · exact absurd (CV.tab_small h3 hy (by omega) (by omega)).1 ht
    · intro ht
      rw [← CV.flat_mirror (v := .dn x y) ⟨h3, hy⟩ ht]
      simp only [CV.mirror]
      by_cases h : 5 ≤ y
      · rw [flat_up h]; exact (hrow y x h3 h5).1
      · by_cases h' : 5 ≤ x
        · obtain rfl : x = 5 := by omega
          exfalso; apply ht; interval_cases y <;> exact Or.inr (by decide +kernel)
        · exact absurd (CV.tab_small h3 hy (by omega) (by omega)).2 ht
  intro v hv
  have htv := ht v hv
  have hok := verts_ok (show (CC.C a b).Valid from ⟨ha, hb⟩) v hv
  rcases CC.kinds (show (CC.C a b).Valid from ⟨ha, hb⟩) with h | ⟨k, h⟩ | ⟨k, h⟩ | h | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨a', b', ha', hb', h⟩
  · simp at h
  · simp at h
  · simp at h
  · exact absurd (one (.ridge .one 0) ⟨0, by norm_num, Or.inl rfl⟩) (ht _ (by rw [h, CC.verts_33]; simp))
  · simp only [CC.C.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (one (.eaveR .one k) ⟨k, by omega, Or.inr (Or.inr rfl)⟩) (ht _ (by rw [CC.verts_odd1]; simp))
  · simp only [CC.C.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (one (.eaveR .one k) ⟨k, by omega, Or.inr (Or.inr rfl)⟩) (ht _ (by rw [CC.verts_even1]; simp))
  · simp only [CC.C.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [CC.verts_odd2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact two _ ⟨_, Or.inr (Or.inl rfl)⟩
    · exact two _ ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact (hx _ _ le_rfl (by norm_num) hok.2).2 htv
    · exact (hx _ _ le_rfl (by norm_num) hok.2).1 htv
    · exact (hx _ _ le_rfl (by norm_num) hok.2).2 htv
    · exact two _ ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩
  · simp only [CC.C.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [CC.verts_even2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact two _ ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact (hx _ _ le_rfl (by norm_num) hok.2).2 htv
    · exact (hx _ _ le_rfl (by norm_num) hok.2).1 htv
    · exact (hx _ _ le_rfl (by norm_num) hok.2).2 htv
    · exact two _ ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩
  · simp only [CC.C.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [CC.verts_six ha' hb'] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (hx _ _ hok.1 (by omega) hok.2).1 htv
      | exact (hx _ _ hok.1 (by omega) hok.2).2 htv

/-- **wedge and half plane, forward**: a cell with a vertex farther than 10 from the corner and at least 5 from wall 2 is a cell of the
half-plane pattern along wall 1 (the distance from the corner is not used here) -/
theorem WCell.one {T : List ℂ} (h : WCell T) {z : ℂ} (hz : z ∈ T) (h5 : 5 ≤ (mir120 z).im) : ∃ T' ∈ halfPat, T ~r T' := by
  obtain ⟨c, hc, ht, hr⟩ := h
  obtain ⟨v, hv, hvz⟩ := List.mem_map.1 (hr.mem_iff.1 hz)
  rcases c with s | _ | ⟨_ | _, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact absurd (Or.inl rfl) (ht .tip (by simp [CC.verts]))
  · have hk : 3 ≤ k := by
      by_contra hcon
      apply ht (.foot .one k) (by simp [CC.verts])
      have : k < 3 := by omega
      interval_cases k <;> exact Or.inr (by decide +kernel)
    obtain ⟨h1, h2⟩ := house_far hk
    exact ⟨_, ⟨.house k, trivial, rfl⟩, by rw [← flat_strip (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.2.2⟩) h2]; exact hr⟩
  · exfalso
    rw [← hvz] at h5
    rw [CC.verts_H2] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [CV.flat, mir120_mir120, CV.strip, SV.pos] at h5 <;>
      norm_num at h5
  · obtain ⟨ha, hb⟩ := hc
    by_cases ha6 : 6 ≤ a
    · obtain ⟨h1, h2⟩ := hex_strip ha6 hb
      exact ⟨_, ⟨.hex a b, hb, rfl⟩, by rw [← flat_strip h1 h2]; exact hr⟩
    · have := near_two hb ha (by omega) ht v hv
      rw [hvz] at this; linarith

/-- **wedge and half plane, backward** -/
theorem WCell.of_half {T T' : List ℂ} (hT' : T' ∈ halfPat) (hr : T ~r T') {z : ℂ} (hz : z ∈ T) (h10 : 10 < ‖z‖)
    (h5 : 5 ≤ (mir120 z).im) : WCell T := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hz' := hr.mem_iff.1 hz
  have hn := norm_gt_ten h10
  have him := halfPat_im hT' hz'
  rw [mir120_im] at h5
  obtain ⟨c', hc', rfl⟩ := hT'
  rcases c' with k | ⟨a, j⟩
  · -- a house
    obtain ⟨p', hp', hpz⟩ := List.mem_map.1 hz'
    have h2 : z.re ≤ 2 * k + 7 / 2 ∧ z.im ≤ 2 := by
      rw [← hpz]
      simp only [SC.poly, SC.verts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp'
      have e1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      have e2 : (3 / 2 : ℂ).im = 0 := by norm_num
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [SV.pos, Complex.add_re, Complex.add_im, e1, e2] <;>
        push_cast <;> constructor <;> linarith
    have hk : 3 ≤ k := by
      by_contra hcon
      have hk2 : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      have h3 : 0 < z.re := by nlinarith
      nlinarith
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    obtain ⟨h3, h4⟩ := house_far (show 3 ≤ n by omega)
    refine ⟨.H .one n, trivial, fun v hv => (h3 v hv).not_tab, ?_⟩
    rw [flat_strip (fun v hv => ⟨(h3 v hv).1, (h3 v hv).2.2.2⟩) h4]; exact hr
  · have hj : 3 ≤ j := hc'
    have fin : ∀ n : ℕ, a = n → 6 ≤ n → (9 ≤ n ∨ 9 ≤ j) → WCell T := by
      rintro n rfl hn6 h9
      obtain ⟨h3, h4⟩ := hex_strip hn6 hj
      refine ⟨.C n j, ⟨by omega, hj⟩, ?_, by rw [flat_strip h3 h4]; exact hr⟩
      by_cases hn9 : 9 ≤ n
      · exact fun v hv => ((hex_far hn9 hj).1 v hv).not_tab
      · have hj9 : 9 ≤ j := by omega
        intro v hv
        obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [CC.verts_six (by omega) (by omega)] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rintro (h | h | h)
           · simp at h
           · have := CV.small_of_tab h; simp [CV.small] at this; omega
           · have := CV.small_of_tab h; simp [CV.small, CV.mirror] at this; omega)
    by_cases hj5 : j ≤ 5
    · obtain ⟨h2, -, h4⟩ := hex_low hj hj5 hz'
      have h3 : 0 < z.re := by nlinarith
      have h6 : (9:ℝ) < a := by nlinarith
      have h7 : 9 < a := by exact_mod_cast h6
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      exact fin n rfl (by omega) (Or.inl (by omega))
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hz2 := hz'
      rw [hex_regular a (by omega)] at hz2
      obtain ⟨-, h2, -⟩ := hexAt_im hz2
      have h2' := (abs_le.1 h2).2
      have e : (mir120 (a + ((j + 1 : ℕ) : ℂ) * omega)).im = a * (√3 / 2) := by
        rw [mir120_im]; simp [omega]; ring
      rw [e, mir120_im] at h2'
      have ha6 : 6 ≤ a := by
        by_contra hcon
        have : (a:ℝ) ≤ 5 := by exact_mod_cast (show a ≤ 5 by omega)
        nlinarith
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
      refine fin n rfl (by omega) ?_
      by_contra hcon
      push Not at hcon
      have h9 := hexAt_near hz2
      set P : ℂ := ((n:ℤ):ℂ) + ((j + 1 : ℕ) : ℂ) * omega with hP
      have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
      have hPn : ‖P‖ ^ 2 = n ^ 2 - n * (j + 1) + (j + 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hP]; simp [omega]; linear_combination ((j + 1 : ℝ) ^ 2 / 4) * h3
      have hPn' : ‖P‖ ^ 2 ≤ 64 := by
        rw [hPn]
        have hn8 : (n:ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
        have hj8 : (j:ℝ) + 1 ≤ 8 := by exact_mod_cast (show j + 1 ≤ 8 by omega)
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        rcases le_total (n:ℝ) (j + 1) with h | h <;> nlinarith
      have hP8 : ‖P‖ ≤ 8 := by nlinarith [norm_nonneg P]
      have : ‖z‖ ≤ ‖P‖ + ‖z - P‖ := by simpa using norm_add_le P (z - P)
      linarith

/-- the same along wall 2: there the coordinate is `ζ z + 1` -/
theorem WCell.two_iff {T : List ℂ} {z : ℂ} (hz : z ∈ T) (h10 : 10 < ‖z‖) (h5 : 5 ≤ z.im) :
    WCell T ↔ ∃ T' ∈ halfPat, (T.map fun z => zeta * z + 1) ~r T' := by
  have h10' : 10 < ‖mir120 z‖ := by rwa [norm_mir120]
  have h5' : 5 ≤ (mir120 (mir120 z)).im := by rwa [mir120_mir120]
  have hz' : mir120 z ∈ (T.map mir120).reverse := List.mem_reverse.2 (List.mem_map_of_mem hz)
  have rev : ∀ L : List ℂ, ((L.map mir120).reverse.map fun z => 1 - (starRingEnd ℂ) z).reverse = L.map fun z => zeta * z + 1 := by
    intro L
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact List.map_congr_left fun z _ => refl_mir z
  constructor
  · intro h
    obtain ⟨T₂, hT₂, hr⟩ := h.mirror.one hz' h5'
    obtain ⟨T₃, hT₃, hr'⟩ := halfPat_refl hT₂
    refine ⟨T₃, hT₃, ?_⟩
    rw [← rev T]
    exact ((hr.map _).reverse).trans hr'
  · rintro ⟨T₂, hT₂, hr⟩
    obtain ⟨T₃, hT₃, hr'⟩ := halfPat_refl hT₂
    have h1 : (T.map mir120).reverse ~r T₃ := by
      refine List.IsRotated.trans ?_ hr'
      have h2 := (hr.map fun z => 1 - (starRingEnd ℂ) z).reverse
      rw [List.map_map] at h2
      convert h2 using 2
      apply List.map_congr_left
      intro z _
      simp only [Function.comp]
      rw [← refl_mir]; simp
    have h2 := (WCell.of_half hT₃ h1 hz' h10' h5').mirror
    rwa [List.map_reverse, List.reverse_reverse, List.map_map, show mir120 ∘ mir120 = id from funext mir120_mir120, List.map_id] at h2

end RoundLean
