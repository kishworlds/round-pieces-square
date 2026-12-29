/-
The mesh of a family of half-plane charts: the other side of an edge that is not on the wall belongs to exactly one
cell (up to the place where its list of vertices begins).
Main definitions: `HalfAtlas`, `meshOf`.
-/
import RoundLean.Mesh.HalfPlanePattern

open Metric Set Filter Topology

namespace RoundLean

/-! ### the cyclic list of edges -/

theorem cyc_map {α β : Type} (g : α → β) (l : List α) : cyc (l.map g) = (cyc l).map fun e => (g e.1, g e.2) := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [cyc, List.map_cons]
    rw [show l.map g ++ [g a] = (l ++ [a]).map g by simp, ← List.map_cons, List.zip_map]
    rfl

theorem cyc_rotate_one {α : Type} (l : List α) : cyc (l.rotate 1) = (cyc l).rotate 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · simp [cyc]
  · have h1 : (a :: b :: l).rotate 1 = b :: l ++ [a] := by simp
    have h2 : cyc (b :: l ++ [a]) = (b :: l ++ [a]).zip ((l ++ [a]) ++ [b]) := rfl
    have h3 : cyc (a :: b :: l) = (a, b) :: (b :: l).zip (l ++ [a]) := rfl
    rw [h1, h2, h3, List.zip_append (by simp)]
    simp

theorem cyc_isRotated {α : Type} {l l' : List α} (h : l ~r l') : cyc l ~r cyc l' := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih => rw [← List.rotate_rotate, cyc_rotate_one]; exact ih.trans ⟨1, rfl⟩

theorem mem_of_cyc {α : Type} {l : List α} {p q : α} (h : (p, q) ∈ cyc l) : p ∈ l ∧ q ∈ l := by
  cases l with
  | nil => simp [cyc] at h
  | cons a l =>
    have := List.of_mem_zip h
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only [List.mem_append, List.mem_singleton, List.mem_cons] at h2 ⊢
    tauto

/-! ### the half plane: different names are different points -/

/-- the names that occur in the cells -/
def SV.Ok : SV → Prop
  | up _ j => 3 ≤ j
  | dn _ j => 3 ≤ j
  | _ => True

theorem SC.verts_ok {c : SC} (hc : c.Valid) {v : SV} (hv : v ∈ c.verts) : v.Ok := by
  rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · simp only [SC.verts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [SC.verts_odd, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SV.Ok]
  · simp only [SC.verts_even, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [SV.Ok]
  · simp only [SC.verts_high a hj, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [SV.Ok] <;> omega

/-- the twelve kinds of low vertices, up to translation by `2b` -/
def lowName (b : ℤ) : ℕ → SV
  | 0 => .foot b | 1 => .ridge b | 2 => .eaveL b | 3 => .eaveR b | 4 => .up (2 * b + 1) 3 | 5 => .up (2 * b) 3
  | 6 => .dn (2 * b + 1) 3 | 7 => .dn (2 * b) 3 | 8 => .up (2 * b + 1) 4 | 9 => .up (2 * b) 4 | 10 => .dn (2 * b + 1) 4
  | _ => .dn (2 * b) 4
def lowX : ℕ → ℤ
  | 0 => 0 | 1 => 0 | 2 => 704402257 | 3 => 1295597743 | 4 => -1485740576 | 5 => -2514259424 | 6 => -2000000000
  | 7 => -3000000000 | 8 => -2000000000 | 9 => -3000000000 | 10 => -2488114709 | _ => -3511885291
def lowY : ℕ → ℤ
  | 0 => 0 | 1 => 1543689013 | 2 => 2000000000 | 3 => 2000000000 | 4 => 2627599354 | 5 => 2627599354 | 6 => 2863098566
  | 7 => 2955671401 | 8 => 3656120816 | 9 => 3628763578 | 10 => 3890369255 | _ => 3890369255

theorem lowPos (b : ℤ) {i : ℕ} (hi : i < 12) :
    (lowName b i).pos = ⟨((2000000000 * b + lowX i : ℤ) : ℝ) / 1000000000, (lowY i : ℝ) / 1000000000⟩ := by
  have h1 : (2 * b + 1) % 2 = 1 := by omega
  have h2 : ¬ (2 * b) % 2 = 1 := by omega
  interval_cases i <;> simp only [lowName, lowX, lowY, SV.pos, h1, h2, ite_true, ite_false] <;>
    (apply Complex.ext <;> push_cast <;> norm_num <;> ring)

theorem low_or_high {v : SV} (hv : v.Ok) : (∃ b, ∃ i < 12, v = lowName b i) ∨ ∃ (a : ℤ) (j : ℕ), 5 ≤ j ∧ (v = .up a j ∨ v = .dn a j) := by
  have hp : ∀ a : ℤ, (∃ b, a = 2 * b + 1) ∨ ∃ b, a = 2 * b := fun a => by
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · exact Or.inr ⟨a / 2, by omega⟩
    · exact Or.inl ⟨a / 2, by omega⟩
  rcases v with k | k | k | k | ⟨a, j⟩ | ⟨a, j⟩
  · exact Or.inl ⟨k, 0, by norm_num, rfl⟩
  · exact Or.inl ⟨k, 1, by norm_num, rfl⟩
  · exact Or.inl ⟨k, 2, by norm_num, rfl⟩
  · exact Or.inl ⟨k, 3, by norm_num, rfl⟩
  · rcases (show j = 3 ∨ j = 4 ∨ 5 ≤ j by simp only [SV.Ok] at hv; omega) with rfl | rfl | h
    · rcases hp a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨b, 4, by norm_num, rfl⟩
      · exact Or.inl ⟨b, 5, by norm_num, rfl⟩
    · rcases hp a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨b, 8, by norm_num, rfl⟩
      · exact Or.inl ⟨b, 9, by norm_num, rfl⟩
    · exact Or.inr ⟨a, j, h, Or.inl rfl⟩
  · rcases (show j = 3 ∨ j = 4 ∨ 5 ≤ j by simp only [SV.Ok] at hv; omega) with rfl | rfl | h
    · rcases hp a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨b, 6, by norm_num, rfl⟩
      · exact Or.inl ⟨b, 7, by norm_num, rfl⟩
    · rcases hp a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨b, 10, by norm_num, rfl⟩
      · exact Or.inl ⟨b, 11, by norm_num, rfl⟩
    · exact Or.inr ⟨a, j, h, Or.inr rfl⟩

theorem highPos (a : ℤ) {j : ℕ} (hj : 5 ≤ j) : (SV.up a j).pos = ⟨a - j / 2 - 1, (6 * j + 2 : ℕ) * (√3 / 12)⟩ ∧
    (SV.dn a j).pos = ⟨a - j / 2 - 3 / 2, (6 * j + 4 : ℕ) * (√3 / 12)⟩ := by
  have e1 : j ≠ 3 := by omega
  have e2 : j ≠ 4 := by omega
  simp only [SV.pos, e1, e2, ite_false, inv_sqrt3, inv_two_sqrt3]
  constructor <;> congr 1 <;> push_cast <;> ring

theorem SV.pos_inj {v w : SV} (hv : v.Ok) (hw : w.Ok) (h : v.pos = w.pos) : v = w := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hlow : ∀ (b : ℤ) (i : ℕ), i < 12 → (lowName b i).pos.im < 4 := by
    intro b i hi
    rw [lowPos b hi]
    have : lowY i ≤ 3890369255 := by interval_cases i <;> decide
    have h2 : (lowY i : ℝ) ≤ 3890369255 := by exact_mod_cast this
    show (lowY i : ℝ) / 1000000000 < 4
    linarith
  have hhigh : ∀ (a : ℤ) (j : ℕ), 5 ≤ j → 4 < (SV.up a j).pos.im ∧ 4 < (SV.dn a j).pos.im := by
    intro a j hj
    rw [(highPos a hj).1, (highPos a hj).2]
    have : (5:ℝ) ≤ j := by exact_mod_cast hj
    constructor <;> simp only <;> push_cast <;> nlinarith
  rcases low_or_high hv with ⟨b, i, hi, rfl⟩ | ⟨a, j, hj, hv'⟩ <;> rcases low_or_high hw with ⟨b', i', hi', rfl⟩ | ⟨a', j', hj', hw'⟩
  · rw [lowPos b hi, lowPos b' hi'] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only at h1 h2
    have h1' : 2000000000 * b + lowX i = 2000000000 * b' + lowX i' := by
      have := (div_left_inj₀ (show (1000000000:ℝ) ≠ 0 by norm_num)).1 h1; exact_mod_cast this
    have h2' : lowY i = lowY i' := by
      have := (div_left_inj₀ (show (1000000000:ℝ) ≠ 0 by norm_num)).1 h2; exact_mod_cast this
    have h3 : lowX i % 2000000000 = lowX i' % 2000000000 := by omega
    have key : ∀ i < 12, ∀ i' < 12, lowY i = lowY i' → lowX i % 2000000000 = lowX i' % 2000000000 → i = i' := by decide
    obtain rfl := key i hi i' hi' h2' h3
    obtain rfl : b = b' := by omega
    rfl
  · exfalso
    have h1 := hlow b i hi
    rw [h] at h1
    rcases hw' with rfl | rfl
    · linarith [(hhigh a' j' hj').1]
    · linarith [(hhigh a' j' hj').2]
  · exfalso
    have h1 := hlow b' i' hi'
    rw [← h] at h1
    rcases hv' with rfl | rfl
    · linarith [(hhigh a j hj).1]
    · linarith [(hhigh a j hj).2]
  · have hs0 : √3 / 12 ≠ 0 := by linarith
    have him : ∀ m n : ℕ, (m:ℝ) * (√3 / 12) = n * (√3 / 12) → m = n := fun m n e => by exact_mod_cast mul_right_cancel₀ hs0 e
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · rw [(highPos a hj).1, (highPos a' hj').1] at h
      have h1 := him _ _ (congrArg Complex.im h)
      obtain rfl : j = j' := by omega
      have h2 := congrArg Complex.re h
      simp only at h2
      have : (a:ℝ) = a' := by linarith
      rw [show a = a' by exact_mod_cast this]
    · rw [(highPos a hj).1, (highPos a' hj').2] at h
      have h1 := him _ _ (congrArg Complex.im h); omega
    · rw [(highPos a hj).2, (highPos a' hj').1] at h
      have h1 := him _ _ (congrArg Complex.im h); omega
    · rw [(highPos a hj).2, (highPos a' hj').2] at h
      have h1 := him _ _ (congrArg Complex.im h)
      obtain rfl : j = j' := by omega
      have h2 := congrArg Complex.re h
      simp only at h2
      have : (a:ℝ) = a' := by linarith
      rw [show a = a' by exact_mod_cast this]

/-! ### the mesh of a family of half-plane charts -/

/-- a family of aligned half-plane charts, injective on their windows, whose half windows cover the open disk -/
structure HalfAtlas (R : ℂ → ℂ) (Λ Φ : Set ℂ) (δ : ℝ) {ι : Type*} (y : ι → ℂ) (ρ : ι → ℝ) (χ : ι → ℂ → ℂ) : Prop where
  chart : ∀ i, HalfChart R Λ Φ δ (y i) (ρ i) (χ i)
  inj : ∀ i, InjOn (χ i) ({z | 0 ≤ z.im} ∩ ball (y i) (ρ i))
  size : ∀ i, 40 * δ ≤ ρ i
  cover : ∀ p : ℂ, ‖p‖ < 1 → ∃ i, ∃ z ∈ ball (y i) (ρ i / 2), 0 < z.im ∧ χ i z = p

/-- the pieces of the mesh, as lists of points of the disk: the images of the pieces of the pattern that have at least one vertex,
not on the wall, in the half window of a chart -/
def meshOf (δ : ℝ) {ι : Type*} (y : ι → ℂ) (ρ : ι → ℝ) (χ : ι → ℂ → ℂ) : Set (List ℂ) :=
  {ℓ | ∃ i, ∃ L ∈ halfPat, (∃ u ∈ L, 0 < u.im ∧ δ * u ∈ ball (y i) (ρ i / 2)) ∧ ℓ = L.map fun p => χ i (δ * p)}

section mesh
variable {R : ℂ → ℂ} {Λ Φ : Set ℂ} {δ : ℝ} {ι : Type*} {y : ι → ℂ} {ρ : ι → ℝ} {χ : ι → ℂ → ℂ}

/-- all pieces with the vertex `x` are pieces of the pattern in one and the same chart -/
theorem HalfAtlas.view (hδ : 0 < δ) (A : HalfAtlas R Λ Φ δ y ρ χ) {i : ι} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (y i) (ρ i / 2))
    (hz0 : 0 < z₀.im) {ℓ : List ℂ} (hℓ : ℓ ∈ meshOf δ y ρ χ) (hx : χ i z₀ ∈ ℓ) :
    ∃ c : SC, c.Valid ∧ ℓ ~r (c.verts.map fun v => χ i (δ * (v.pos + 3 / 2))) ∧
      ∀ v ∈ c.verts, ‖δ * (v.pos + 3 / 2) - z₀‖ ≤ 3 * δ := by
  obtain ⟨i₁, L₁, hL₁, ⟨u, hu, hu0, hub⟩, rfl⟩ := hℓ
  obtain ⟨v, hv, hve⟩ := List.mem_map.1 hx
  have hin : ∀ p : ℂ, (δ * p).im = δ * p.im := fun p => Complex.im_ofReal_mul δ p
  have hd := halfPat_diam hL₁ hv hu
  have hvb : ‖(δ:ℂ) * v - y i₁‖ < ρ i₁ - 15 * δ := by
    calc ‖(δ:ℂ) * v - y i₁‖ = ‖(δ:ℂ) * (v - u) + (δ * u - y i₁)‖ := by congr 1; ring
      _ ≤ ‖(δ:ℂ) * (v - u)‖ + ‖δ * u - y i₁‖ := norm_add_le _ _
      _ = δ * ‖v - u‖ + ‖δ * u - y i₁‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      _ < ρ i₁ - 15 * δ := by
        have := mem_ball_iff_norm.1 hub
        have := A.size i₁
        have := mul_le_mul_of_nonneg_left hd hδ.le
        linarith
  have hvb' : (δ:ℂ) * v ∈ ball (y i₁) (ρ i₁) := mem_ball_iff_norm.2 (by linarith)
  have hz₀' : z₀ ∈ ball (y i) (ρ i) := ball_subset_ball (by have := A.size i; linarith) hz₀
  have hv0 : 0 < v.im := by
    rcases (halfPat_im hL₁ hv).eq_or_lt with h | h
    · exfalso
      have h1 := (A.chart i₁).wall (δ * v) ⟨by
        rw [Complex.frontier_setOfPred_lt_im]; show (δ * v).im = 0; rw [hin, ← h, mul_zero], hvb'⟩
      have h2 := (A.chart i).inner z₀ ⟨hz0, hz₀'⟩
      rw [← hve, h1] at h2; exact lt_irrefl _ h2
    · exact h
  obtain ⟨L', hL', hr, hn⟩ := mesh_view hδ (A.chart i₁) (A.chart i) hL₁ hv hv0 (mem_ball_iff_norm.2 hvb) hz0
    (ball_subset_ball (by have := A.size i; linarith) hz₀) hve
  obtain ⟨c, hc, rfl⟩ := hL'
  refine ⟨c, hc, ?_, fun v hv => hn _ (List.mem_map_of_mem (List.mem_map_of_mem hv))⟩
  simpa [SC.poly, List.map_map, Function.comp_def] using hr

/-- **the edges are matched**: an edge of the mesh with an end point off the wall belongs to one piece only, and its reverse belongs
to exactly one piece, which is another one -/
theorem HalfAtlas.matched (hδ : 0 < δ) (A : HalfAtlas R Λ Φ δ y ρ χ) {ℓ : List ℂ} (hℓ : ℓ ∈ meshOf δ y ρ χ) {p q : ℂ}
    (he : (p, q) ∈ cyc ℓ) (hpq : ‖p‖ < 1 ∨ ‖q‖ < 1) :
    (∀ ℓ' ∈ meshOf δ y ρ χ, (p, q) ∈ cyc ℓ' → ℓ' ~r ℓ) ∧
    ∃ ℓ' ∈ meshOf δ y ρ χ, (q, p) ∈ cyc ℓ' ∧ ¬ ℓ' ~r ℓ ∧ ∀ ℓ'' ∈ meshOf δ y ρ χ, (q, p) ∈ cyc ℓ'' → ℓ'' ~r ℓ' := by
  obtain ⟨x, hx1, hxpq⟩ : ∃ x : ℂ, ‖x‖ < 1 ∧ (x = p ∨ x = q) := by
    rcases hpq with h | h
    · exact ⟨p, h, Or.inl rfl⟩
    · exact ⟨q, h, Or.inr rfl⟩
  obtain ⟨i, z₀, hz₀, hz0, hzx⟩ := A.cover x hx1
  have hz₀' := mem_ball_iff_norm.1 hz₀
  have hsz := A.size i
  set N : SV → ℂ := fun v => χ i (δ * (v.pos + 3 / 2)) with hN
  -- every piece with the vertex `x`, seen in the chart `i`
  have view : ∀ ℓ ∈ meshOf δ y ρ χ, x ∈ ℓ → ∃ c : SC, c.Valid ∧ ℓ ~r c.verts.map N ∧
      ∀ v ∈ c.verts, ‖δ * (v.pos + 3 / 2) - z₀‖ ≤ 3 * δ := fun ℓ hℓ hx => A.view hδ hz₀ hz0 hℓ (by rw [hzx]; exact hx)
  have him : ∀ {c : SC}, c.Valid → ∀ v ∈ c.verts, 0 ≤ ((δ:ℂ) * (v.pos + 3 / 2)).im := by
    intro c hc v hv
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hδ.le (halfPat_im ⟨c, hc, rfl⟩ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have hball : ∀ v : SV, ‖(δ:ℂ) * (v.pos + 3 / 2) - z₀‖ ≤ 6 * δ → (δ:ℂ) * (v.pos + 3 / 2) ∈ ball (y i) (ρ i) := by
    intro v hv
    rw [mem_ball_iff_norm]
    calc ‖(δ:ℂ) * (v.pos + 3 / 2) - y i‖ = ‖((δ:ℂ) * (v.pos + 3 / 2) - z₀) + (z₀ - y i)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ρ i := by linarith
  have hNinj : ∀ {c c' : SC}, c.Valid → c'.Valid → ∀ v ∈ c.verts, ∀ w ∈ c'.verts, ‖(δ:ℂ) * (v.pos + 3 / 2) - z₀‖ ≤ 6 * δ →
      ‖(δ:ℂ) * (w.pos + 3 / 2) - z₀‖ ≤ 6 * δ → N v = N w → v = w := by
    intro c c' hc hc' v hv w hw h1 h2 h3
    have h4 := A.inj i ⟨him hc v hv, hball v h1⟩ ⟨him hc' w hw, hball w h2⟩ h3
    have h5 := add_right_cancel (mul_left_cancel₀ (show (δ:ℂ) ≠ 0 by exact_mod_cast hδ.ne') h4)
    exact SV.pos_inj (SC.verts_ok hc hv) (SC.verts_ok hc' hw) h5
  have edge_mem : ∀ {c : SC} {ℓ : List ℂ} {p q : ℂ}, ℓ ~r c.verts.map N → (p, q) ∈ cyc ℓ →
      ∃ a b, (a, b) ∈ cyc c.verts ∧ N a = p ∧ N b = q := by
    intro c ℓ p q hr h
    have h1 := (cyc_isRotated hr).mem_iff.1 h
    rw [cyc_map] at h1
    obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.1 h1
    exact ⟨a, b, hab, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hxℓ : ∀ {ℓ : List ℂ}, (p, q) ∈ cyc ℓ → x ∈ ℓ := by
    intro ℓ h; rcases hxpq with rfl | rfl
    · exact (mem_of_cyc h).1
    · exact (mem_of_cyc h).2
  have hxℓ' : ∀ {ℓ : List ℂ}, (q, p) ∈ cyc ℓ → x ∈ ℓ := by
    intro ℓ h; rcases hxpq with rfl | rfl
    · exact (mem_of_cyc h).2
    · exact (mem_of_cyc h).1
  obtain ⟨c, hc, hr, hn⟩ := view ℓ hℓ (hxℓ he)
  obtain ⟨a, b, hab, ha, hb⟩ := edge_mem hr he
  obtain ⟨hav, hbv⟩ := mem_of_cyc hab
  obtain ⟨huniq, hrev⟩ := strip_matched hc hab
  have n6 : ∀ {t : ℝ}, t ≤ 3 * δ → t ≤ 6 * δ := fun h => by linarith
  constructor
  · intro ℓ' hℓ' he'
    obtain ⟨c', hc', hr', hn'⟩ := view ℓ' hℓ' (hxℓ he')
    obtain ⟨a', b', hab', ha', hb'⟩ := edge_mem hr' he'
    obtain ⟨hav', hbv'⟩ := mem_of_cyc hab'
    obtain rfl := hNinj hc' hc a' hav' a hav (n6 (hn' a' hav')) (n6 (hn a hav)) (ha'.trans ha.symm)
    obtain rfl := hNinj hc' hc b' hbv' b hbv (n6 (hn' b' hbv')) (n6 (hn b hbv)) (hb'.trans hb.symm)
    obtain rfl := huniq c' hc' hab'
    exact hr'.trans hr.symm
  · rcases hrev with ⟨⟨k, rfl, rfl⟩, -⟩ | ⟨-, c', hne, hc', hba, huniq'⟩
    · -- an edge on the wall has both ends on the circle
      exfalso
      have hw : ∀ k : ℤ, .foot k ∈ c.verts → ‖N (.foot k)‖ = 1 := by
        intro k hk
        refine (A.chart i).wall _ ⟨?_, hball _ (n6 (hn _ hk))⟩
        rw [Complex.frontier_setOfPred_lt_im]
        show ((δ:ℂ) * ((SV.foot k).pos + 3 / 2)).im = 0
        rw [Complex.im_ofReal_mul]; simp [SV.pos]
      rcases hxpq with rfl | rfl
      · rw [← ha, hw _ hav] at hx1; exact lt_irrefl _ hx1
      · rw [← hb, hw _ hbv] at hx1; exact lt_irrefl _ hx1
    · obtain ⟨hbv', hav'⟩ := mem_of_cyc hba
      -- the common vertex is the point `z₀` of the chart
      obtain ⟨w, hwc, hwc', hwx⟩ : ∃ w ∈ c.verts, w ∈ c'.verts ∧ N w = x := by
        rcases hxpq with rfl | rfl
        · exact ⟨a, hav, hav', ha⟩
        · exact ⟨b, hbv, hbv', hb⟩
      have hwz : (δ:ℂ) * (w.pos + 3 / 2) = z₀ :=
        A.inj i ⟨him hc w hwc, hball w (n6 (hn w hwc))⟩ ⟨hz0.le, ball_subset_ball (by linarith) hz₀⟩ (hwx.trans hzx.symm)
      have hn' : ∀ v ∈ c'.verts, ‖(δ:ℂ) * (v.pos + 3 / 2) - z₀‖ ≤ 3 * δ := by
        intro v hv
        have h1 := halfPat_diam (L := c'.poly.map (· + 3 / 2)) ⟨c', hc', rfl⟩ (List.mem_map_of_mem (List.mem_map_of_mem hv))
          (List.mem_map_of_mem (List.mem_map_of_mem hwc'))
        rw [← hwz, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 hδ.le
      have hcyc' : (q, p) ∈ cyc (c'.verts.map N) := by
        rw [cyc_map]; exact List.mem_map.2 ⟨(b, a), hba, by rw [ha, hb]⟩
      refine ⟨c'.verts.map N, ⟨i, _, ⟨c', hc', rfl⟩, ⟨w.pos + 3 / 2, List.mem_map_of_mem (List.mem_map_of_mem hwc'), ?_, ?_⟩, ?_⟩,
        hcyc', ?_, ?_⟩
      · have h1 : 0 < ((δ:ℂ) * (w.pos + 3 / 2)).im := by rw [hwz]; exact hz0
        rw [Complex.im_ofReal_mul] at h1; exact (mul_pos_iff_of_pos_left hδ).1 h1
      · rw [hwz]; exact hz₀
      · simp [SC.poly, List.map_map, Function.comp_def, hN]
      · -- if the two pieces were the same, `c'` would contain the edge `(a, b)`
        intro hsame
        obtain ⟨a', b', hab', ha', hb'⟩ := edge_mem (List.IsRotated.refl _) ((cyc_isRotated hsame).mem_iff.2 he)
        obtain ⟨hav'', hbv''⟩ := mem_of_cyc hab'
        obtain rfl := hNinj hc' hc a' hav'' a hav (n6 (hn' a' hav'')) (n6 (hn a hav)) (ha'.trans ha.symm)
        obtain rfl := hNinj hc' hc b' hbv'' b hbv (n6 (hn' b' hbv'')) (n6 (hn b hbv)) (hb'.trans hb.symm)
        exact hne (huniq c' hc' hab')
      · intro ℓ'' hℓ'' he''
        obtain ⟨c'', hc'', hr'', hn''⟩ := view ℓ'' hℓ'' (hxℓ' he'')
        obtain ⟨b', a', hba', hb', ha'⟩ := edge_mem hr'' he''
        obtain ⟨hbv'', hav''⟩ := mem_of_cyc hba'
        obtain rfl := hNinj hc'' hc a' hav'' a hav (n6 (hn'' a' hav'')) (n6 (hn a hav)) (ha'.trans ha.symm)
        obtain rfl := hNinj hc'' hc b' hbv'' b hbv (n6 (hn'' b' hbv'')) (n6 (hn b hbv)) (hb'.trans hb.symm)
        obtain rfl := huniq' c'' hc'' hba'
        exact hr''

end mesh

end RoundLean
