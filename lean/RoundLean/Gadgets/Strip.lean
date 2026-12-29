/-
The strip gadget (Section 4.1 of the paper): names, positions, matching along edges, symmetry.
Main definitions: `SV.pos`, `SC.Valid`, `SC.verts`.
-/
import RoundLean.Gadgets.IntegerCheck

open Set

namespace RoundLean

/-- names of the vertices of the strip gadget.  `foot k` is `(2k, 0)`; `ridge k`, `eaveL k`, `eaveR k` are the translates by
`2k` of `v₁`, `v₂`, `v₂°`; the lattice point `a + jω` stands for the cell `hex a j`; `up a j` is the vertex between the cells
`(a,j)`, `(a+1,j)` below and `(a+1,j+1)` above; `dn a j` is the vertex between `(a,j)` below and `(a,j+1)`, `(a+1,j+1)` above -/
inductive SV
  | foot (k : ℤ) | ridge (k : ℤ) | eaveL (k : ℤ) | eaveR (k : ℤ) | up (a : ℤ) (j : ℕ) | dn (a : ℤ) (j : ℕ)
  deriving DecidableEq

/-- positions of the vertices (the table of the strip gadget in the paper; from row 5 on these are vertices of regular hexagons) -/
noncomputable def SV.pos : SV → ℂ
  | foot k => ⟨2 * k, 0⟩
  | ridge k => ⟨2 * k, 1.543689013⟩
  | eaveL k => ⟨2 * k + 0.704402257, 2⟩
  | eaveR k => ⟨2 * k + 2 - 0.704402257, 2⟩
  | up a j =>
    if j = 3 then (if a % 2 = 1 then ⟨a - 3 + 0.514259424, 2.627599354⟩ else ⟨a - 2 - 0.514259424, 2.627599354⟩)
    else if j = 4 then (if a % 2 = 1 then ⟨a - 3, 3.656120816⟩ else ⟨a - 3, 3.628763578⟩)
    else ⟨a - j / 2 - 1, j * (√3 / 2) + 1 / (2 * √3)⟩
  | dn a j =>
    if j = 3 then (if a % 2 = 1 then ⟨a - 3, 2.863098566⟩ else ⟨a - 3, 2.955671401⟩)
    else if j = 4 then (if a % 2 = 1 then ⟨a - 3 - 0.488114709, 3.890369255⟩ else ⟨a - 4 + 0.488114709, 3.890369255⟩)
    else ⟨a - j / 2 - 3 / 2, j * (√3 / 2) + 1 / √3⟩

/-- the cells: `house k` stands on `[2k, 2k+2]`; `hex a j` is the cell of row `j` at `x = a - j/2 - 3/2` -/
inductive SC
  | house (k : ℤ) | hex (a : ℤ) (j : ℕ)
  deriving DecidableEq

/-- the rows begin with number 3 -/
def SC.Valid : SC → Prop
  | house _ => True
  | hex _ j => 3 ≤ j

/-- the vertices of each cell, counterclockwise (Section 4.1 of the paper) -/
def SC.verts : SC → List SV
  | house k => [.foot (k + 1), .ridge (k + 1), .eaveR k, .eaveL k, .ridge k, .foot k]
  | hex a j =>
    if j = 3 then
      if a % 2 = 1 then [.up a 3, .dn a 3, .up (a - 1) 3, .eaveR ((a - 3) / 2 - 1), .ridge ((a - 3) / 2), .eaveL ((a - 3) / 2)]
      else [.up a 3, .dn a 3, .up (a - 1) 3, .eaveL ((a - 4) / 2), .eaveR ((a - 4) / 2)]
    else [.up a j, .dn a j, .up (a - 1) j, .dn (a - 1) (j - 1), .up (a - 1) (j - 1), .dn a (j - 1)]

/-- the polygon of a cell -/
noncomputable def SC.poly (c : SC) : List ℂ := c.verts.map SV.pos

/-! ### matching along edges -/

/-- the cell on the left side of an oriented edge -/
def SC.owner : SV → SV → SC
  | .foot k, .foot _ => .house k
  | .foot k, _ => .house (k - 1)
  | .ridge k, .eaveL _ => .hex (2 * k + 3) 3
  | .ridge _, .eaveR k => .house k
  | .ridge k, _ => .house k
  | .eaveR k, .eaveL _ => .house k
  | .eaveR k, .ridge _ => .hex (2 * k + 5) 3
  | .eaveR _, .up a _ => .hex a 3
  | .eaveL k, .ridge _ => .house k
  | .eaveL k, .eaveR _ => .hex (2 * k + 4) 3
  | .eaveL _, .up a _ => .hex a 3
  | .up b i, .dn c i' => if i' = i then (if c = b then .hex b i else .hex (b + 1) (i + 1)) else .hex (b + 1) i
  | .up b _, _ => .hex (b + 1) 3
  | .dn a i, .up b i' => if i' = i then (if b = a then .hex (a + 1) (i + 1) else .hex a i) else .hex a (i + 1)
  | _, _ => .house 0

theorem SC.verts_odd (k : ℤ) : (hex (2 * k + 3) 3).verts
    = [.up (2 * k + 3) 3, .dn (2 * k + 3) 3, .up (2 * k + 2) 3, .eaveR (k - 1), .ridge k, .eaveL k] := by
  have h1 : (2 * k + 3) % 2 = 1 := by omega
  have h2 : (2 * k + 3 - 3) / 2 = k := by omega
  have h3 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
  simp only [verts, h1, h2, h3, ite_true]

theorem SC.verts_even (k : ℤ) : (hex (2 * k + 4) 3).verts
    = [.up (2 * k + 4) 3, .dn (2 * k + 4) 3, .up (2 * k + 3) 3, .eaveL k, .eaveR k] := by
  have h1 : ¬ (2 * k + 4) % 2 = 1 := by omega
  have h2 : (2 * k + 4 - 4) / 2 = k := by omega
  have h3 : 2 * k + 4 - 1 = 2 * k + 3 := by omega
  simp only [verts, h1, h2, h3, ite_true, ite_false]

theorem SC.verts_high (a : ℤ) {j : ℕ} (hj : 3 ≤ j) : (hex a (j + 1)).verts
    = [.up a (j + 1), .dn a (j + 1), .up (a - 1) (j + 1), .dn (a - 1) j, .up (a - 1) j, .dn a j] := by
  have h1 : ¬ j + 1 = 3 := by omega
  simp only [verts, h1, ite_false, Nat.add_sub_cancel]

/-- the four kinds of cells -/
theorem SC.kinds {c : SC} (hc : c.Valid) : (∃ k, c = house k) ∨ (∃ k, c = hex (2 * k + 3) 3) ∨ (∃ k, c = hex (2 * k + 4) 3)
    ∨ ∃ a j, 3 ≤ j ∧ c = hex a (j + 1) := by
  rcases c with k | ⟨a, j⟩
  · exact Or.inl ⟨k, rfl⟩
  · simp only [Valid] at hc
    right
    by_cases h1 : j = 3
    · subst h1
      by_cases h2 : a % 2 = 1
      · exact Or.inl ⟨(a - 3) / 2, by congr 1; omega⟩
      · exact Or.inr (Or.inl ⟨(a - 4) / 2, by congr 1; omega⟩)
    · exact Or.inr (Or.inr ⟨a, j - 1, by omega, by congr 1; omega⟩)

theorem SC.owner_eq {c : SC} (hc : c.Valid) {u w : SV} (h : (u, w) ∈ cyc c.verts) : owner u w = c := by
  rcases kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · simp only [verts, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [owner]
  · simp only [verts_odd, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega
  · simp only [verts_even, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega
  · simp only [verts_high _ hj, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega

/-- the edge is one of the boundary edges `[(2k,0), (2k+2,0)]` -/
def SC.Floor (u w : SV) : Prop := ∃ k : ℤ, u = .foot k ∧ w = .foot (k + 1)

theorem SC.hex3 (a : ℤ) : (a % 2 = 1 ∧ ∃ k, a = 2 * k + 3) ∨ (¬ a % 2 = 1 ∧ ∃ k, a = 2 * k + 4) := by
  by_cases h : a % 2 = 1
  · exact Or.inl ⟨h, (a - 3) / 2, by omega⟩
  · exact Or.inr ⟨h, (a - 4) / 2, by omega⟩

theorem SC.reverse_mem {c : SC} (hc : c.Valid) {u w : SV} (h : (u, w) ∈ cyc c.verts) :
    Floor u w ∨ ((w, u) ∈ cyc (owner w u).verts ∧ (owner w u).Valid) := by
  rcases kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · simp only [verts, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; simp [owner, verts, cyc, Valid]
    · right
      have h1 : 2 * k + 5 = 2 * (k + 1) + 3 := by ring
      simp only [owner, h1, verts_odd]
      simp [cyc, Valid] <;> omega
    · right; simp only [owner, verts_even]; simp [cyc, Valid] <;> omega
    · right; simp only [owner, verts_odd]; simp [cyc, Valid] <;> omega
    · right; simp [owner, verts, cyc, Valid]
    · left; exact ⟨k, rfl, rfl⟩
  · right
    have h1 : 2 * k + 2 = 2 * (k - 1) + 4 := by ring
    simp only [verts_odd, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (owner (.dn (2 * k + 3) 3) (.up (2 * k + 3) 3)) = hex (2 * k + 4) 4 := by simp [owner] <;> omega
      rw [this, verts_high _ le_rfl]; simp [cyc, Valid] <;> omega
    · have : (owner (.up (2 * k + 2) 3) (.dn (2 * k + 3) 3)) = hex (2 * k + 3) 4 := by simp [owner] <;> omega
      rw [this, verts_high _ le_rfl]; simp [cyc, Valid] <;> omega
    · have : (owner (.eaveR (k - 1)) (.up (2 * k + 2) 3)) = hex (2 * (k - 1) + 4) 3 := by simp [owner] <;> omega
      rw [this, verts_even]; simp [cyc, Valid] <;> omega
    · simp [owner, verts, cyc, Valid]
    · simp [owner, verts, cyc, Valid]
    · have : (owner (.up (2 * k + 3) 3) (.eaveL k)) = hex (2 * k + 4) 3 := by simp [owner] <;> omega
      rw [this, verts_even]; simp [cyc, Valid] <;> omega
  · right
    simp only [verts_even, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (owner (.dn (2 * k + 4) 3) (.up (2 * k + 4) 3)) = hex (2 * k + 5) 4 := by simp [owner] <;> omega
      rw [this, verts_high _ le_rfl]; simp [cyc, Valid] <;> omega
    · have : (owner (.up (2 * k + 3) 3) (.dn (2 * k + 4) 3)) = hex (2 * k + 4) 4 := by simp [owner] <;> omega
      rw [this, verts_high _ le_rfl]; simp [cyc, Valid] <;> omega
    · have : (owner (.eaveL k) (.up (2 * k + 3) 3)) = hex (2 * k + 3) 3 := by simp [owner] <;> omega
      rw [this, verts_odd]; simp [cyc, Valid] <;> omega
    · simp [owner, verts, cyc, Valid]
    · have : (owner (.up (2 * k + 4) 3) (.eaveR k)) = hex (2 * (k + 1) + 3) 3 := by simp [owner] <;> omega
      rw [this, verts_odd]; simp [cyc, Valid] <;> omega
  · right
    simp only [verts_high _ hj, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (owner (.dn a (i + 1 + 1)) (.up a (i + 1 + 1))) = hex (a + 1) (i + 1 + 1 + 1) := by simp [owner] <;> omega
      rw [this, verts_high _ (by omega)]; simp [cyc, Valid] <;> omega
    · have : (owner (.up (a - 1) (i + 1 + 1)) (.dn a (i + 1 + 1))) = hex a (i + 1 + 1 + 1) := by simp [owner] <;> omega
      rw [this, verts_high _ (by omega)]; simp [cyc, Valid] <;> omega
    · have : (owner (.dn (a - 1) (i + 1)) (.up (a - 1) (i + 1 + 1))) = hex (a - 1) (i + 1 + 1) := by simp [owner] <;> omega
      rw [this, verts_high _ hj]; simp [cyc, Valid] <;> omega
    · -- below: a cell of row j, possibly row 3
      have : (owner (.up (a - 1) (i + 1)) (.dn (a - 1) (i + 1))) = hex (a - 1) (i + 1) := by simp [owner] <;> omega
      rw [this]
      refine ⟨?_, hj⟩
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · obtain rfl : i = 2 := by omega
        rcases hex3 (a - 1) with ⟨_, k, hk⟩ | ⟨_, k, hk⟩ <;> rw [hk]
        · rw [show 2 + 1 = 3 from rfl, verts_odd]; simp [cyc] <;> omega
        · rw [show 2 + 1 = 3 from rfl, verts_even]; simp [cyc] <;> omega
      · rw [verts_high _ h3]; simp [cyc] <;> omega
    · have : (owner (.dn a (i + 1)) (.up (a - 1) (i + 1))) = hex a (i + 1) := by simp [owner] <;> omega
      rw [this]
      refine ⟨?_, hj⟩
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · obtain rfl : i = 2 := by omega
        rcases hex3 a with ⟨_, k, hk⟩ | ⟨_, k, hk⟩ <;> rw [hk]
        · rw [show 2 + 1 = 3 from rfl, verts_odd]; simp [cyc] <;> omega
        · rw [show 2 + 1 = 3 from rfl, verts_even]; simp [cyc] <;> omega
      · rw [verts_high _ h3]; simp [cyc] <;> omega
    · have : (owner (.up a (i + 1 + 1)) (.dn a (i + 1))) = hex (a + 1) (i + 1 + 1) := by simp [owner] <;> omega
      rw [this, verts_high _ hj]; simp [cyc, Valid] <;> omega

theorem SC.verts_nodup {c : SC} (hc : c.Valid) : c.verts.Nodup := by
  rcases kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · simp [verts]
  · rw [verts_odd]; simp
  · rw [verts_even]; simp
  · rw [verts_high _ hj]; simp <;> omega

/-- **Lemma "strip" of the paper, matching**: an oriented edge belongs to at most one cell; the reverse of an edge of a cell is an edge of exactly
one cell, and this is another cell, except for the boundary edges `(2k,0) → (2k+2,0)`, whose reverses belong to no cell. -/
theorem strip_matched {c : SC} (hc : c.Valid) {u w : SV} (h : (u, w) ∈ cyc c.verts) :
    (∀ c' : SC, c'.Valid → (u, w) ∈ cyc c'.verts → c' = c) ∧
    ((SC.Floor u w ∧ ∀ c' : SC, c'.Valid → (w, u) ∉ cyc c'.verts) ∨
      (¬ SC.Floor u w ∧ ∃ c' : SC, c' ≠ c ∧ c'.Valid ∧ (w, u) ∈ cyc c'.verts ∧
        ∀ c'' : SC, c''.Valid → (w, u) ∈ cyc c''.verts → c'' = c')) := by
  have huniq : ∀ {u w : SV} {c c' : SC}, c.Valid → c'.Valid → (u, w) ∈ cyc c.verts → (u, w) ∈ cyc c'.verts → c' = c :=
    fun h1 h2 h3 h4 => (SC.owner_eq h2 h4).symm.trans (SC.owner_eq h1 h3)
  have hfl : ∀ {u w : SV}, SC.Floor u w → ∀ c' : SC, c'.Valid → (w, u) ∉ cyc c'.verts := by
    rintro u w ⟨k, rfl, rfl⟩ c' hc' h'
    rcases SC.kinds hc' with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
    · simp [SC.verts, cyc] at h'; omega
    · rw [SC.verts_odd] at h'; simp [cyc] at h'
    · rw [SC.verts_even] at h'; simp [cyc] at h'
    · rw [SC.verts_high _ hj] at h'; simp [cyc] at h'
  refine ⟨fun c' hc' h' => huniq hc hc' h h', ?_⟩
  by_cases hf : SC.Floor u w
  · exact Or.inl ⟨hf, hfl hf⟩
  · obtain ⟨h1, h2⟩ := (SC.reverse_mem hc h).resolve_left hf
    refine Or.inr ⟨hf, SC.owner w u, ?_, h2, h1, fun c'' hc'' h'' => huniq h2 hc'' h1 h''⟩
    -- a cell never contains an edge in both directions
    intro heq
    rw [heq] at h1
    rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
    · simp [SC.verts, cyc] at h h1; grind
    · rw [SC.verts_odd] at h h1; simp [cyc] at h h1; grind
    · rw [SC.verts_even] at h h1; simp [cyc] at h h1; grind
    · rw [SC.verts_high _ hj] at h h1; simp [cyc] at h h1; grind

/-! ### symmetry -/

/-- reflection of the names in the line `x = m` -/
def SV.refl (m : ℤ) : SV → SV
  | foot k => foot (m - k)
  | ridge k => ridge (m - k)
  | eaveL k => eaveR (m - k - 1)
  | eaveR k => eaveL (m - k - 1)
  | up a j => up (2 * m + j + 2 - a) j
  | dn a j => dn (2 * m + j + 3 - a) j

def SC.refl (m : ℤ) : SC → SC
  | house k => house (m - k - 1)
  | hex a j => hex (2 * m + j + 3 - a) j

theorem SV.pos_refl (m : ℤ) (v : SV) : (v.refl m).pos = 2 * m - (starRingEnd ℂ) v.pos := by
  have key : ∀ x y : ℝ, (2 * (m : ℂ) - (starRingEnd ℂ) ⟨x, y⟩) = ⟨2 * m - x, y⟩ := by
    intro x y; apply Complex.ext <;> simp
  rcases v with k | k | k | k | ⟨a, j⟩ | ⟨a, j⟩
  · simp only [refl, pos, key]; congr 1; push_cast; ring
  · simp only [refl, pos, key]; congr 1; push_cast; ring
  · simp only [refl, pos, key]; congr 1; push_cast; ring
  · simp only [refl, pos, key]; congr 1; push_cast; ring
  · simp only [refl, pos]
    by_cases h3 : j = 3
    · subst h3
      by_cases ha : a % 2 = 1
      · have : ¬ (2 * m + (3:ℕ) + 2 - a) % 2 = 1 := by omega
        simp only [ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
      · have : (2 * m + (3:ℕ) + 2 - a) % 2 = 1 := by omega
        simp only [ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
    · by_cases h4 : j = 4
      · subst h4
        by_cases ha : a % 2 = 1
        · have : (2 * m + (4:ℕ) + 2 - a) % 2 = 1 := by omega
          simp only [h3, ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
        · have : ¬ (2 * m + (4:ℕ) + 2 - a) % 2 = 1 := by omega
          simp only [h3, ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
      · simp only [h3, h4, ite_false, key]; congr 1; push_cast; ring
  · simp only [refl, pos]
    by_cases h3 : j = 3
    · subst h3
      by_cases ha : a % 2 = 1
      · have : (2 * m + (3:ℕ) + 3 - a) % 2 = 1 := by omega
        simp only [ha, this, ite_true, key]; congr 1; push_cast; ring
      · have : ¬ (2 * m + (3:ℕ) + 3 - a) % 2 = 1 := by omega
        simp only [ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
    · by_cases h4 : j = 4
      · subst h4
        by_cases ha : a % 2 = 1
        · have : ¬ (2 * m + (4:ℕ) + 3 - a) % 2 = 1 := by omega
          simp only [h3, ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
        · have : (2 * m + (4:ℕ) + 3 - a) % 2 = 1 := by omega
          simp only [h3, ha, this, ite_true, ite_false, key]; congr 1; push_cast; ring
      · simp only [h3, h4, ite_false, key]; congr 1; push_cast; ring

/-- **Lemma "strip" of the paper, symmetry**: the reflection in the line `x = m` maps the cell `c` to the cell `c.refl m` (its vertices are the
images, in the opposite order and from another starting point) -/
theorem strip_symmetric (m : ℤ) {c : SC} (hc : c.Valid) :
    (c.refl m).Valid ∧ (c.refl m).verts ~r (c.verts.map (SV.refl m)).reverse := by
  rcases SC.kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · refine ⟨trivial, 0, ?_⟩
    simp [SC.verts, SC.refl, SV.refl]; omega
  · refine ⟨le_rfl, 3, ?_⟩
    have : SC.refl m (.hex (2 * k + 3) 3) = .hex (2 * (m - k) + 3) 3 := by simp [SC.refl]; ring
    rw [this, SC.verts_odd, SC.verts_odd]
    simp [SV.refl]; omega
  · refine ⟨le_rfl, 3, ?_⟩
    have : SC.refl m (.hex (2 * k + 4) 3) = .hex (2 * (m - k - 1) + 4) 3 := by simp [SC.refl]; ring
    rw [this, SC.verts_even, SC.verts_even]
    simp [SV.refl]; omega
  · refine ⟨show 3 ≤ j + 1 by omega, 3, ?_⟩
    simp only [SC.refl]
    rw [SC.verts_high _ hj, SC.verts_high _ hj]
    simp [SV.refl]; omega

end RoundLean
