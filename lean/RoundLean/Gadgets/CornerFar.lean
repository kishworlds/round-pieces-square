/-
The corner gadget: far cells, and Lemma "corner"(i) of the paper for all cells.
-/
import RoundLean.Gadgets.CornerMargin

open Metric Set

namespace RoundLean

/-- the name of a vertex on the side of wall 1 in the strip gadget -/
def CV.toSV : CV → SV
  | tip => .foot 0
  | foot _ k => .foot k
  | ridge _ k => .ridge k
  | eaveL _ k => .eaveL k
  | eaveR _ k => .eaveR k
  | up a b => .up a b
  | dn a b => .dn a b

theorem CV.strip_eq {v : CV} (hv : v ≠ tip) : v.strip = 3 / 2 + v.toSV.pos := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact absurd rfl hv
  all_goals rfl

/-- a vertex that is not tabulated and has its flat position in the strip along wall 1 -/
def CV.IsFar (v : CV) : Prop := v ≠ tip ∧ v.small = false ∧ v.mirror.small = false ∧ v.flat = v.strip

theorem CV.IsFar.pos_eq {v : CV} (h : v.IsFar) : v.pos = 10 / 9 * (3 / 2 + v.toSV.pos) ^ (9 / 10 : ℂ) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have t1 : v.tab = none := by by_contra hc; rw [small_of_tab hc] at h1; exact absurd h1 (by simp)
  have t2 : v.mirror.tab = none := by by_contra hc; rw [small_of_tab hc] at h2; exact absurd h2 (by simp)
  unfold pos
  rw [ite_eq_right h0, t1, t2]
  simp only
  rw [h3, strip_eq h0]

theorem far_up {a b : ℕ} (ha : 8 ≤ a) : (CV.up a b).IsFar :=
  ⟨by simp, by simp [CV.small]; omega, by simp [CV.small, CV.mirror]; omega, flat_up (by omega)⟩

theorem far_dn {a b : ℕ} (ha : 8 ≤ a) : (CV.dn a b).IsFar :=
  ⟨by simp, by simp [CV.small]; omega, by simp [CV.small, CV.mirror]; omega, flat_dn (by omega)⟩

theorem poly_far {c : CC} {c' : SC} (h1 : ∀ v ∈ c.verts, v.IsFar) (h2 : c.verts.map CV.toSV = c'.verts) :
    c.poly = (c'.poly.map fun z => 3 / 2 + z).map fun z => 10 / 9 * z ^ (9 / 10 : ℂ) := by
  unfold CC.poly SC.poly
  rw [← h2, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro v hv
  exact (h1 v hv).pos_eq

/-- the cells `(a,b)`, `a ≥ 9`, are cells of the strip (in all rows `b`) -/
theorem hex_far {a b : ℕ} (ha : 9 ≤ a) (hb : 3 ≤ b) :
    (∀ v ∈ (CC.C a b).verts, v.IsFar) ∧ (CC.C a b).verts.map CV.toSV = (SC.hex a b).verts := by
  by_cases h3 : b = 3
  · subst h3
    by_cases h2 : a % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 5 := ⟨(a - 5) / 2, by omega⟩
      constructor
      · intro v hv
        rw [CC.verts_odd1] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact far_up (by omega)
        · exact far_dn (by omega)
        · exact far_up (by omega)
        · refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]
          -- the eave of the house `k ≥ 2`: excluded below
          all_goals omega
        · refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]
          all_goals omega
        · refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]
          all_goals omega
      · rw [CC.verts_odd1, show (((2 * k + 5 : ℕ)) : ℤ) = 2 * ((k : ℤ) + 1) + 3 by push_cast; ring, SC.verts_odd]
        simp [CV.toSV]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 4 := ⟨(a - 4) / 2, by omega⟩
      constructor
      · intro v hv
        rw [CC.verts_even1] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact far_up (by omega)
        · exact far_dn (by omega)
        · exact far_up (by omega)
        · refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]
          all_goals omega
        · refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other]
          all_goals omega
      · rw [CC.verts_even1, show (((2 * k + 4 : ℕ)) : ℤ) = 2 * (k : ℤ) + 4 by push_cast; ring, SC.verts_even]
        simp [CV.toSV]
  · obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ i, b = i + 1 := ⟨b - 1, by omega⟩
    constructor
    · intro v hv
      rw [CC.verts_six (by omega) (by omega)] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact far_up (by omega) | exact far_dn (by omega)
    · rw [CC.verts_six (by omega) (by omega), SC.verts_high _ (by omega)]
      simp [CV.toSV]

theorem house_far {k : ℕ} (hk : 3 ≤ k) :
    (∀ v ∈ (CC.H .one k).verts, v.IsFar) ∧ (CC.H .one k).verts.map CV.toSV = (SC.house k).verts := by
  constructor
  · intro v hv
    simp only [CC.verts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨by simp, ?_, ?_, rfl⟩ <;> simp [CV.small, CV.mirror, Wall.other] <;> omega)
  · simp [CC.verts, SC.verts, CV.toSV]

theorem twelve_le {z : ℂ} (h : 144 ≤ z.re ^ 2 + z.im ^ 2) : 12 ≤ ‖z‖ := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg z) two_ne_zero).1
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith

/-- a cell of the strip whose circle has its centre at distance at least 12 from the corner -/
theorem far_of_shape {c' : SC} {S : Shape} {t : ℂ} (h : HasShape c' S t)
    (h1 : 144 ≤ (3 / 2 + t + ipt S.o).re ^ 2 + (3 / 2 + t + ipt S.o).im ^ 2) (h2 : 13 / 10 < (3 / 2 + t + ipt S.o).re) :
    Margin 0 (128037 / 100000) ((c'.poly.map fun z => 3 / 2 + z).map fun z => 10 / 9 * z ^ (9 / 10 : ℂ)) ∧
    Margin (1 / 1000) (12885 / 10000) ((c'.poly.map fun z => 3 / 2 + z).map fun z => 10 / 9 * z ^ (9 / 10 : ℂ)) := by
  have hs : IsShape S (3 / 2 + t) (c'.poly.map fun z => 3 / 2 + z) := by
    have := h.isShape
    unfold IsShape at this ⊢
    rw [List.map_map]
    have e : ((fun z => z - (3 / 2 + t)) ∘ fun z => 3 / 2 + z) = fun z : ℂ => z - t := by
      ext z; simp only [Function.comp]; ring
    rwa [e]
  have hR : ((S.R : ℝ) + 2) / 10 ^ 9 ≤ 13 / 10 := by
    have : S.R + 2 ≤ 1300000000 := by cases h <;> decide +kernel
    have : (S.R : ℝ) + 2 ≤ 1300000000 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hρ : ((12000000000 : ℤ) : ℝ) / 10 ^ 9 ≤ ‖3 / 2 + t + ipt S.o‖ := by
    refine le_trans ?_ (twelve_le h1); push_cast; norm_num
  have e1 : ((((10:ℕ) : ℂ) - 1) / ((10:ℕ) : ℂ)) = 9 / 10 := by push_cast; norm_num
  obtain ⟨⟨E, s, k1⟩, ⟨E', s', k2⟩⟩ := h.far_ok
  have m1 := Shape.far_sound k1 (by norm_num) hs hρ (hR.trans_lt h2) (β := 10 / 9) (by norm_num)
  have m2 := Shape.far_sound k2 (by norm_num) hs hρ (hR.trans_lt h2) (β := 10 / 9) (by norm_num)
  rw [e1] at m1 m2
  have z0 : (((0:ℤ) : ℝ) / 1000) = 0 := by norm_num
  have z1 : (((1:ℤ) : ℝ) / 1000) = 1 / 1000 := by norm_num
  rw [z0] at m1
  rw [z1] at m2
  exact ⟨m1.mono (by norm_num), m2.mono (by norm_num)⟩

theorem far_house {k : ℕ} (hk : 5 ≤ k) :
    Margin 0 (128037 / 100000) (CC.H .one k).poly ∧ Margin (1 / 1000) (12885 / 10000) (CC.H .one k).poly := by
  obtain ⟨h1, h2⟩ := house_far (show 3 ≤ k by omega)
  rw [poly_far h1 h2]
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  apply far_of_shape (.house k)
  · simp [ipt, GD.house]; nlinarith
  · simp [ipt, GD.house]; norm_num; linarith

theorem far_hex {a b : ℕ} (hb : 3 ≤ b) (hab : b ≤ a) (h : 14 ≤ a ∨ (a = 13 ∧ 11 ≤ b)) :
    Margin 0 (128037 / 100000) (CC.C a b).poly ∧ Margin (1 / 1000) (12885 / 10000) (CC.C a b).poly := by
  obtain ⟨h1, h2⟩ := hex_far (show 9 ≤ a by omega) hb
  rw [poly_far h1 h2]
  obtain ⟨S, t, hS⟩ := SC.hasShape (c := .hex a b) hb
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have key : ∀ x y y' : ℝ, 23 / 2 ≤ x → y = y' → 1443 / 1000 ≤ y' → 9 ≤ x → 144 ≤ x ^ 2 + y ^ 2 ∨ x < 12 := by
    intro x y y' h1 h2 h3 h4
    rcases lt_or_ge x 12 with h | h
    · exact Or.inr h
    · left; nlinarith [sq_nonneg y]
  generalize hc' : (SC.hex (a : ℤ) b) = c' at hS ⊢
  cases hS with
  | house k => simp at hc'
  | odd3 k =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ 2 * k + 3 := by
      have : (14:ℤ) ≤ 2 * k + 3 := by omega
      exact_mod_cast this
    apply far_of_shape (.odd3 k)
    · simp [ipt, GD.odd3]; nlinarith
    · simp [ipt, GD.odd3]; linarith
  | even3 k =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ 2 * k + 4 := by
      have : (14:ℤ) ≤ 2 * k + 4 := by omega
      exact_mod_cast this
    apply far_of_shape (.even3 k)
    · simp [ipt, GD.even3]; nlinarith
    · simp [ipt, GD.even3]; linarith
  | odd4 a' ha' =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ a' := by
      have : (14:ℤ) ≤ a' := by omega
      exact_mod_cast this
    apply far_of_shape (.odd4 a' ha')
    · simp [ipt, GD.odd4]; nlinarith
    · simp [ipt, GD.odd4]; norm_num; linarith
  | even4 a' ha' =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ a' := by
      have : (14:ℤ) ≤ a' := by omega
      exact_mod_cast this
    apply far_of_shape (.even4 a' ha')
    · simp [ipt, GD.even4]; nlinarith
    · simp [ipt, GD.even4]; norm_num; linarith
  | row5o a' ha' =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ a' := by
      have : (14:ℤ) ≤ a' := by omega
      exact_mod_cast this
    apply far_of_shape (.row5o a' ha')
    · simp [ipt, GD.row5o]; nlinarith
    · simp [ipt, GD.row5o]; norm_num; linarith
  | row5e a' ha' =>
    simp only [SC.hex.injEq] at hc'
    have ha : (14:ℝ) ≤ a' := by
      have : (14:ℤ) ≤ a' := by omega
      exact_mod_cast this
    apply far_of_shape (.row5e a' ha')
    · simp [ipt, GD.row5e]; nlinarith
    · simp [ipt, GD.row5e]; norm_num; linarith
  | reg a' j hj =>
    simp only [SC.hex.injEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    have hN : (144:ℝ) ≤ (a:ℝ) ^ 2 - a * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (144:ℤ) ≤ (a:ℤ) ^ 2 - a * ((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) ^ 2 := by
        rcases h with h | ⟨rfl, h⟩
        · have h5 : (14:ℤ) ≤ a := by exact_mod_cast h
          nlinarith [sq_nonneg ((a:ℤ) - 2 * ((j + 1 : ℕ) : ℤ))]
        · have h6 : j = 10 ∨ j = 11 ∨ j = 12 := by omega
          rcases h6 with rfl | rfl | rfl <;> norm_num
      exact_mod_cast this
    have hab' : ((j + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast hab
    have ha : (13:ℝ) ≤ a := by
      have : 13 ≤ a := by omega
      exact_mod_cast this
    apply far_of_shape (.reg a j hj)
    · simp only [ipt, GD.reg, Complex.add_re, Complex.add_im]
      norm_num
      push_cast at hN hab'
      nlinarith
    · simp only [ipt, GD.reg, Complex.add_re]
      norm_num
      push_cast at hab'
      linarith

/-! ### all cells -/

/-- the near cells on the side of wall 1 are in the list -/
theorem in_list_house : ∀ k < 5, ∃ x ∈ GD.near, x.1 = .H .one k := by decide +kernel
theorem in_list_hex' : ∀ a ∈ List.range 14, ∀ b ∈ List.range 14, (3 ≤ b ∧ b ≤ a ∧ ¬ (a = 13 ∧ 11 ≤ b)) →
    CC.C a b ∈ GD.near.map Prod.fst := by decide +kernel
theorem in_list_hex {a b : ℕ} (ha : a < 14) (hb : 3 ≤ b) (hab : b ≤ a) (h : ¬ (a = 13 ∧ 11 ≤ b)) :
    ∃ x ∈ GD.near, x.1 = .C a b := by
  have := in_list_hex' a (List.mem_range.2 ha) b (List.mem_range.2 (by omega)) ⟨hb, hab, h⟩
  obtain ⟨x, hx, h⟩ := List.mem_map.1 this
  exact ⟨x, hx, h⟩
theorem in_list_K : ∃ x ∈ GD.near, x.1 = .K := by decide +kernel

/-- cells on the side of wall 1 (with `K` and the cells `(a,a)`) -/
def CC.Side1 : CC → Prop
  | K => True
  | H s _ => s = .one
  | C a b => b ≤ a
  | W _ => False

theorem side1_margin {c : CC} (hc : c.Valid) (h1 : c.Side1) :
    Margin 0 (128037 / 100000) c.poly ∧ Margin (1 / 1000) (12885 / 10000) c.poly := by
  have hl : (∃ x ∈ GD.near, x.1 = c) →
      Margin 0 (128037 / 100000) c.poly ∧ Margin (1 / 1000) (12885 / 10000) c.poly := by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨m1, m2⟩ := near_margin hx
    exact ⟨m1.mono (by norm_num), m2⟩
  rcases c with s | _ | ⟨s, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact hl in_list_K
  · obtain rfl : s = .one := h1
    rcases Nat.lt_or_ge k 5 with hk | hk
    · exact hl (in_list_house k hk)
    · exact far_house hk
  · obtain ⟨_, hb⟩ := hc
    have hab : b ≤ a := h1
    by_cases h : 14 ≤ a ∨ (a = 13 ∧ 11 ≤ b)
    · exact far_hex hb hab h
    · push Not at h
      exact hl (in_list_hex h.1 hb hab (fun h' => absurd h'.2 (not_le.2 (h.2 h'.1))))

theorem side1_or {c : CC} (hc : c.Valid) : c.Side1 ∨ (c.mirror.Side1 ∧ c.mirror.Valid ∧ c.mirror.mirror = c) := by
  rcases c with s | _ | ⟨_ | _, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact Or.inl trivial
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, trivial, rfl⟩
  · rcases le_total b a with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ⟨hc.2, hc.1⟩, rfl⟩

theorem corner_both {c : CC} (hc : c.Valid) :
    Margin 0 (128037 / 100000) c.poly ∧ Margin (1 / 1000) (12885 / 10000) c.poly := by
  rcases side1_or hc with h | ⟨h1, h2, h3⟩
  · exact side1_margin hc h
  · obtain ⟨m1, m2⟩ := side1_margin h2 h1
    have m1 := m1.mirror le_rfl h2
    have m2 := m2.mirror (by norm_num) h2
    rw [h3] at m1 m2
    exact ⟨m1, m2⟩

/-- **Lemma "corner"(i) of the paper**: every cell of the corner gadget is strictly convex and counterclockwise, with ratio at most `1.28037` -/
theorem corner_ratio {c : CC} (hc : c.Valid) : StrictCCW c.poly ∧ aspect (cell c.poly) ≤ 128037 / 100000 :=
  (corner_both hc).1.self le_rfl

/-- the corner gadget has the margin `μ = 1/1000` with the ratio `1.2885` -/
theorem corner_margin {c : CC} (hc : c.Valid) : Margin (1 / 1000) (12885 / 10000) c.poly := (corner_both hc).2

/-- the 127 near cells -/
def nearCells : List CC := (GD.near.map Prod.fst ++ GD.near.map fun x => x.1.mirror).dedup

theorem nearCells_length : nearCells.length = 127 := by decide +kernel

/-- **Lemma "corner"(i) of the paper**, near cells: ratio at most `1.27273` -/
theorem near_ratio {c : CC} (hc : c ∈ nearCells) : StrictCCW c.poly ∧ aspect (cell c.poly) ≤ 127273 / 100000 := by
  have hv : ∀ x ∈ GD.near, x.1.Valid := by
    have : ∀ x ∈ GD.near, x.1 = .K ∨ (∃ k < 5, x.1 = .H .one k) ∨ ∃ a < 14, ∃ b < 14, 3 ≤ a ∧ 3 ≤ b ∧ x.1 = .C a b := by
      decide +kernel
    intro x hx
    rcases this x hx with h | ⟨k, _, h⟩ | ⟨a, _, b, _, ha, hb, h⟩ <;> rw [h]
    · trivial
    · trivial
    · exact ⟨ha, hb⟩
  unfold nearCells at hc
  rw [List.mem_dedup, List.mem_append, List.mem_map, List.mem_map] at hc
  rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (near_margin hx).1.self le_rfl
  · exact ((near_margin hx).1.mirror le_rfl (hv x hx)).self le_rfl

end RoundLean
