/-
The corner gadget (Section 4.3 of the paper): names of the cells and vertices, matching along edges.
Main definitions: `CC.nbrs` (the list of neighbours in Section 4.3 of the paper), `CV.cells` (a vertex is named by the three cells or walls that meet there),
`CC.verts`; the theorem `corner_names` says that `CC.verts` is what the paper describes.
-/
import RoundLean.Gadgets.Strip

open Set

namespace RoundLean

/-- the two sides of the wedge -/
inductive Wall | one | two
  deriving DecidableEq

def Wall.other : Wall → Wall
  | one => two
  | two => one

/-- cells (and the two walls) of the corner gadget: `K`, the houses `H s k`, and the cells `C a b`, `a, b ≥ 3` -/
inductive CC
  | W (s : Wall) | K | H (s : Wall) (k : ℕ) | C (a b : ℕ)
  deriving DecidableEq

def CC.Valid : CC → Prop
  | W _ => False
  | K => True
  | H _ _ => True
  | C a b => 3 ≤ a ∧ 3 ≤ b

/-- exchange of the two walls -/
def CC.mirror : CC → CC
  | W s => W s.other
  | K => K
  | H s k => H s.other k
  | C a b => C b a

/-- the cells and walls next to a cell, counterclockwise (the list of neighbours in Section 4.3 of the paper).  For the cells on the side of wall 2 the
list is the mirror image, in the opposite order. -/
def CC.nbrs : CC → List CC
  | W _ => []
  | K => [W .one, H .one 0, C 3 3, H .two 0, W .two]
  | H .one k => [W .one, H .one (k + 1), C (2 * k + 5) 3, C (2 * k + 4) 3, C (2 * k + 3) 3, if k = 0 then K else H .one (k - 1)]
  | H .two k => ([W .one, H .one (k + 1), C (2 * k + 5) 3, C (2 * k + 4) 3, C (2 * k + 3) 3,
      if k = 0 then K else H .one (k - 1)].map mirror).reverse
  | C a b =>
    if 4 ≤ a ∧ 4 ≤ b then [C (a + 1) b, C (a + 1) (b + 1), C a (b + 1), C (a - 1) b, C (a - 1) (b - 1), C a (b - 1)]
    else if a = 3 ∧ b = 3 then [C 4 3, C 4 4, C 3 4, H .two 0, K, H .one 0]
    else if b = 3 then low a else ((low b).map mirror).reverse
where
  /-- the cells `(a,3)`, `a ≥ 4` -/
  low (a : ℕ) : List CC :=
    if a % 2 = 1 then [C (a + 1) 3, C (a + 1) 4, C a 4, C (a - 1) 3, H .one ((a - 5) / 2), H .one ((a - 3) / 2)]
    else [C (a + 1) 3, C (a + 1) 4, C a 4, C (a - 1) 3, H .one ((a - 4) / 2)]

/-- names of the vertices -/
inductive CV
  | tip | foot (s : Wall) (k : ℕ) | ridge (s : Wall) (k : ℕ) | eaveL (s : Wall) (k : ℕ) | eaveR (s : Wall) (k : ℕ)
  | up (a b : ℕ) | dn (a b : ℕ)
  deriving DecidableEq

def CV.mirror : CV → CV
  | tip => tip
  | foot s k => foot s.other k
  | ridge s k => ridge s.other k
  | eaveL s k => eaveL s.other k
  | eaveR s k => eaveR s.other k
  | up a b => dn b a
  | dn a b => up b a

/-- the house `k-1` on wall `s`, where the house number `-1` is `K` -/
def CC.prev (s : Wall) : ℕ → CC
  | 0 => K
  | k + 1 => H s k

/-- the cell `(a,3)`, or its mirror image -/
def CC.at3 : Wall → ℕ → CC
  | .one, a => C a 3
  | .two, a => C 3 a

/-- the three cells or walls that meet at a vertex -/
def CV.cells : CV → Finset CC
  | tip => {.K, .W .one, .W .two}
  | foot s k => {.W s, .prev s k, .H s k}
  | ridge s k => {.prev s k, .H s k, .at3 s (2 * k + 3)}
  | eaveL s k => {.H s k, .at3 s (2 * k + 3), .at3 s (2 * k + 4)}
  | eaveR s k => {.H s k, .at3 s (2 * k + 4), .at3 s (2 * k + 5)}
  | up a b => {.C a b, .C (a + 1) b, .C (a + 1) (b + 1)}
  | dn a b => {.C a b, .C (a + 1) (b + 1), .C a (b + 1)}

/-- the mirror image of a list of vertices, in the opposite order -/
def CV.mlist (L : List CV) : List CV := ((L.map CV.mirror).reverse).rotate 1

/-- the vertices of each cell, counterclockwise -/
def CC.verts : CC → List CV
  | W _ => []
  | K => [.foot .one 0, .ridge .one 0, .ridge .two 0, .foot .two 0, .tip]
  | H .one k => [.foot .one (k + 1), .ridge .one (k + 1), .eaveR .one k, .eaveL .one k, .ridge .one k, .foot .one k]
  | H .two k => CV.mlist [.foot .one (k + 1), .ridge .one (k + 1), .eaveR .one k, .eaveL .one k, .ridge .one k, .foot .one k]
  | C a b =>
    if 4 ≤ a ∧ 4 ≤ b then [.up a b, .dn a b, .up (a - 1) b, .dn (a - 1) (b - 1), .up (a - 1) (b - 1), .dn a (b - 1)]
    else if a = 3 ∧ b = 3 then [.up 3 3, .dn 3 3, .eaveL .two 0, .ridge .two 0, .ridge .one 0, .eaveL .one 0]
    else if b = 3 then low a else CV.mlist (low b)
where
  /-- the cells `(a,3)`, `a ≥ 4` -/
  low (a : ℕ) : List CV :=
    if a % 2 = 1 then
      [.up a 3, .dn a 3, .up (a - 1) 3, .eaveR .one ((a - 5) / 2), .ridge .one ((a - 3) / 2), .eaveL .one ((a - 3) / 2)]
    else [.up a 3, .dn a 3, .up (a - 1) 3, .eaveL .one ((a - 4) / 2), .eaveR .one ((a - 4) / 2)]

/-! ### explicit lists -/

namespace CC
open CV

theorem verts_H2 (k : ℕ) : (H .two k).verts
    = [ridge .two k, eaveL .two k, eaveR .two k, ridge .two (k + 1), foot .two (k + 1), foot .two k] := by
  simp [verts, mlist, CV.mirror, Wall.other]

theorem verts_six {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : (C (a + 1) (b + 1)).verts
    = [up (a + 1) (b + 1), dn (a + 1) (b + 1), up a (b + 1), dn a b, up a b, dn (a + 1) b] := by
  have : 4 ≤ a + 1 ∧ 4 ≤ b + 1 := by omega
  simp only [verts, this, and_self, ite_true, Nat.add_sub_cancel]

theorem verts_33 : (C 3 3).verts = [up 3 3, dn 3 3, eaveL .two 0, ridge .two 0, ridge .one 0, eaveL .one 0] := by
  simp [verts]

theorem low_odd (k : ℕ) : verts.low (2 * k + 5)
    = [up (2 * k + 5) 3, dn (2 * k + 5) 3, up (2 * k + 4) 3, eaveR .one k, ridge .one (k + 1), eaveL .one (k + 1)] := by
  have h1 : (2 * k + 5) % 2 = 1 := by omega
  have h2 : (2 * k + 5 - 5) / 2 = k := by omega
  have h3 : (2 * k + 5 - 3) / 2 = k + 1 := by omega
  have h4 : 2 * k + 5 - 1 = 2 * k + 4 := by omega
  simp only [verts.low, h1, h2, h3, h4, ite_true]

theorem low_even (k : ℕ) : verts.low (2 * k + 4)
    = [up (2 * k + 4) 3, dn (2 * k + 4) 3, up (2 * k + 3) 3, eaveL .one k, eaveR .one k] := by
  have h1 : ¬ (2 * k + 4) % 2 = 1 := by omega
  have h2 : (2 * k + 4 - 4) / 2 = k := by omega
  have h4 : 2 * k + 4 - 1 = 2 * k + 3 := by omega
  simp only [verts.low, h1, h2, h4, ite_false]

theorem verts_low {a : ℕ} (ha : 4 ≤ a) : (C a 3).verts = verts.low a := by
  have h2 : ¬ a = 3 := by omega
  simp [verts, h2]

theorem verts_low2 {b : ℕ} (hb : 4 ≤ b) : (C 3 b).verts = mlist (verts.low b) := by
  have h2 : ¬ b = 3 := by omega
  simp [verts, h2]

theorem verts_odd1 (k : ℕ) : (C (2 * k + 5) 3).verts
    = [up (2 * k + 5) 3, dn (2 * k + 5) 3, up (2 * k + 4) 3, eaveR .one k, ridge .one (k + 1), eaveL .one (k + 1)] := by
  rw [verts_low (by omega), low_odd]

theorem verts_even1 (k : ℕ) : (C (2 * k + 4) 3).verts
    = [up (2 * k + 4) 3, dn (2 * k + 4) 3, up (2 * k + 3) 3, eaveL .one k, eaveR .one k] := by
  rw [verts_low (by omega), low_even]

theorem verts_odd2 (k : ℕ) : (C 3 (2 * k + 5)).verts
    = [ridge .two (k + 1), eaveR .two k, dn 3 (2 * k + 4), up 3 (2 * k + 5), dn 3 (2 * k + 5), eaveL .two (k + 1)] := by
  rw [verts_low2 (by omega), low_odd]; simp [mlist, CV.mirror, Wall.other]

theorem verts_even2 (k : ℕ) : (C 3 (2 * k + 4)).verts
    = [eaveL .two k, dn 3 (2 * k + 3), up 3 (2 * k + 4), dn 3 (2 * k + 4), eaveR .two k] := by
  rw [verts_low2 (by omega), low_even]; simp [mlist, CV.mirror, Wall.other]

/-- the kinds of cells -/
theorem kinds {c : CC} (hc : c.Valid) : c = K ∨ (∃ k, c = H .one k) ∨ (∃ k, c = H .two k) ∨ c = C 3 3
    ∨ (∃ k, c = C (2 * k + 5) 3) ∨ (∃ k, c = C (2 * k + 4) 3) ∨ (∃ k, c = C 3 (2 * k + 5)) ∨ (∃ k, c = C 3 (2 * k + 4))
    ∨ ∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ c = C (a + 1) (b + 1) := by
  rcases c with s | _ | ⟨s, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact Or.inl rfl
  · cases s
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · obtain ⟨ha, hb⟩ := hc
    right; right; right
    by_cases h1 : b = 3
    · subst h1
      by_cases h2 : a = 3
      · subst h2; exact Or.inl rfl
      by_cases h3 : a % 2 = 1
      · exact Or.inr (Or.inl ⟨(a - 5) / 2, by congr 1; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(a - 4) / 2, by congr 1; omega⟩))
    by_cases h2 : a = 3
    · subst h2
      by_cases h3 : b % 2 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(b - 5) / 2, by congr 1; omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(b - 4) / 2, by congr 1; omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a - 1, b - 1, by omega, by omega, by congr 1 <;> omega⟩))))

/-! ### the names agree with the paper -/

/-- "a cell with neighbours `N₁, …, N_l` has the `l` vertices `{c, N_i, N_{i+1}}`" -/
def triples (c : CC) : List (Finset CC) := (cyc c.nbrs).map fun e => {c, e.1, e.2}

theorem nlow_odd (k : ℕ) : nbrs.low (2 * k + 5)
    = [C (2 * k + 6) 3, C (2 * k + 6) 4, C (2 * k + 5) 4, C (2 * k + 4) 3, H .one k, H .one (k + 1)] := by
  have h1 : (2 * k + 5) % 2 = 1 := by omega
  have h2 : (2 * k + 5 - 5) / 2 = k := by omega
  have h3 : (2 * k + 5 - 3) / 2 = k + 1 := by omega
  have h4 : 2 * k + 5 - 1 = 2 * k + 4 := by omega
  simp only [nbrs.low, h1, h2, h3, h4, ite_true]

theorem nlow_even (k : ℕ) : nbrs.low (2 * k + 4)
    = [C (2 * k + 5) 3, C (2 * k + 5) 4, C (2 * k + 4) 4, C (2 * k + 3) 3, H .one k] := by
  have h1 : ¬ (2 * k + 4) % 2 = 1 := by omega
  have h2 : (2 * k + 4 - 4) / 2 = k := by omega
  have h4 : 2 * k + 4 - 1 = 2 * k + 3 := by omega
  simp only [nbrs.low, h1, h2, h4, ite_false]

theorem nbrs_low {a : ℕ} (ha : 4 ≤ a) : (C a 3).nbrs = nbrs.low a := by
  have h2 : ¬ a = 3 := by omega
  simp [nbrs, h2]

theorem nbrs_low2 {b : ℕ} (hb : 4 ≤ b) : (C 3 b).nbrs = ((nbrs.low b).map mirror).reverse := by
  have h2 : ¬ b = 3 := by omega
  simp [nbrs, h2]

theorem nbrs_six {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : (C (a + 1) (b + 1)).nbrs
    = [C (a + 2) (b + 1), C (a + 2) (b + 2), C (a + 1) (b + 2), C a (b + 1), C a b, C (a + 1) b] := by
  have : 4 ≤ a + 1 ∧ 4 ≤ b + 1 := by omega
  simp only [nbrs, this, and_self, ite_true, Nat.add_sub_cancel]

theorem corner_names {c : CC} (hc : c.Valid) : c.verts.map CV.cells = c.triples := by
  have p3 : ∀ a b d : CC, ({a, b, d} : Finset CC) = {b, a, d} := fun a b d => Finset.insert_comm a b {d}
  have p4 : ∀ a b d : CC, ({a, b, d} : Finset CC) = {a, d, b} := fun a b d => by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · decide
  · rcases k with _ | k
    · decide
    · simp only [verts, triples, nbrs, cyc, CV.cells, prev, at3, List.map, List.zip, List.zipWith, List.cons_append, List.nil_append]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (try rw [show 2 * (k + 1 + 1) + 3 = 2 * (k + 1) + 5 by ring]); tauto)
  · rcases k with _ | k
    · decide
    · rw [verts_H2]
      simp only [triples, nbrs, cyc, CV.cells, prev, at3, List.map, List.zip, List.zipWith, List.reverse_cons, List.reverse_nil,
        List.cons_append, List.nil_append, mirror, Wall.other]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; (try rw [show 2 * (k + 1 + 1) + 3 = 2 * (k + 1) + 5 by ring]); tauto)
  · decide
  · rw [verts_odd1]
    simp only [triples, nbrs_low (show 4 ≤ 2 * k + 5 by omega), nlow_odd, cyc, CV.cells, prev, at3, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, show 2 * (k + 1) + 3 = 2 * k + 5 by ring,
        show 2 * (k + 1) + 4 = 2 * k + 6 by ring, Nat.add_assoc, Nat.reduceAdd]; tauto)
  · rw [verts_even1]
    simp only [triples, nbrs_low (show 4 ≤ 2 * k + 4 by omega), nlow_even, cyc, CV.cells, prev, at3, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_assoc, Nat.reduceAdd]; tauto)
  · rw [verts_odd2]
    simp only [triples, nbrs_low2 (show 4 ≤ 2 * k + 5 by omega), nlow_odd, cyc, CV.cells, prev, at3, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil, mirror, Wall.other,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, show 2 * (k + 1) + 3 = 2 * k + 5 by ring,
        show 2 * (k + 1) + 4 = 2 * k + 6 by ring, Nat.add_assoc, Nat.reduceAdd]; tauto)
  · rw [verts_even2]
    simp only [triples, nbrs_low2 (show 4 ≤ 2 * k + 4 by omega), nlow_even, cyc, CV.cells, prev, at3, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil, mirror, Wall.other,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_assoc, Nat.reduceAdd]; tauto)
  · rw [verts_six ha hb]
    simp only [triples, nbrs_six ha hb, cyc, CV.cells, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | trivial | skip) <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_assoc, Nat.reduceAdd]; tauto)

/-! ### matching along edges -/

/-- the cell on the left side of an oriented edge -/
def owner : CV → CV → CC
  | .tip, _ => K
  | _, .tip => K
  | .foot .one k, .foot _ _ => H .one k
  | .foot .two _, .foot _ k => H .two k
  | .foot .one k, _ => prev .one k
  | .foot .two k, _ => H .two k
  | .ridge .one _, .ridge _ _ => K
  | .ridge .two _, .ridge _ _ => C 3 3
  | .ridge .one k, .foot _ _ => H .one k
  | .ridge .two k, .foot _ _ => prev .two k
  | .ridge .one k, .eaveL _ _ => C (2 * k + 3) 3
  | .ridge .two k, .eaveL _ _ => H .two k
  | .ridge .one _, .eaveR _ k => H .one k
  | .ridge .two _, .eaveR _ k => C 3 (2 * k + 5)
  | .ridge _ _, _ => K
  | .eaveL .one k, .ridge _ _ => H .one k
  | .eaveL .two k, .ridge _ _ => C 3 (2 * k + 3)
  | .eaveL .one k, .eaveR _ _ => C (2 * k + 4) 3
  | .eaveL .two k, .eaveR _ _ => H .two k
  | .eaveL _ _, .up a _ => C a 3
  | .eaveL _ _, .dn _ b => C 3 (b + 1)
  | .eaveR .one k, .ridge _ _ => C (2 * k + 5) 3
  | .eaveR .two k, .ridge _ _ => H .two k
  | .eaveR .one k, .eaveL _ _ => H .one k
  | .eaveR .two k, .eaveL _ _ => C 3 (2 * k + 4)
  | .eaveR _ _, .up a _ => C a 3
  | .eaveR _ _, .dn _ b => C 3 (b + 1)
  | .up a b, .dn a' b' => if b' = b then (if a' = a then C a b else C (a + 1) (b + 1)) else C (a + 1) b
  | .up a _, _ => C (a + 1) 3
  | .dn a b, .up a' b' => if b' = b then (if a' = a then C (a + 1) (b + 1) else C a b) else C a (b + 1)
  | .dn _ b, _ => C 3 b
  | _, _ => K

theorem owner_eq {c : CC} (hc : c.Valid) {u w : CV} (h : (u, w) ∈ cyc c.verts) : owner u w = c := by
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp [verts_H2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp [verts_33, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · simp [verts_odd1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega
  · simp [verts_even1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [owner] <;> omega
  · simp [verts_odd2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega
  · simp [verts_even2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [owner] <;> omega
  · simp [verts_six ha hb, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner] <;> omega

/-- the boundary edges: down the feet of wall 2 to the corner vertex, and from it up the feet of wall 1 -/
def Bdry (u w : CV) : Prop :=
  (∃ k, u = foot .two (k + 1) ∧ w = foot .two k) ∨ (u = foot .two 0 ∧ w = tip) ∨ (u = tip ∧ w = foot .one 0) ∨
    ∃ k, u = foot .one k ∧ w = foot .one (k + 1)

/-- some cell has the oriented edge `u → w` -/
def Has (u w : CV) : Prop := ∃ c : CC, c.Valid ∧ (u, w) ∈ cyc c.verts

theorem low_kinds {x : ℕ} (hx : 3 ≤ x) : x = 3 ∨ (∃ k, x = 2 * k + 5) ∨ ∃ k, x = 2 * k + 4 := by
  by_cases h1 : x = 3
  · exact Or.inl h1
  by_cases h2 : x % 2 = 1
  · exact Or.inr (Or.inl ⟨(x - 5) / 2, by omega⟩)
  · exact Or.inr (Or.inr ⟨(x - 4) / 2, by omega⟩)

theorem has_up_dn {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) : Has (up x y) (dn x y) := by
  refine ⟨C x y, ⟨hx, hy⟩, ?_⟩
  by_cases h1 : y = 3
  · subst h1
    rcases low_kinds hx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [verts_33, cyc]
    · simp [verts_odd1, cyc]
    · simp [verts_even1, cyc]
  by_cases h2 : x = 3
  · subst h2
    rcases low_kinds hy with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd rfl h1
    · simp [verts_odd2, cyc]
    · simp [verts_even2, cyc]
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  rw [verts_six (by omega) (by omega)]; simp [cyc]

theorem has_dn_up1 {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) : Has (dn (x + 1) y) (up x y) := by
  refine ⟨C (x + 1) y, ⟨by omega, hy⟩, ?_⟩
  by_cases h1 : y = 3
  · subst h1
    rcases low_kinds hx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := verts_even1 0; simp only [Nat.mul_zero, Nat.zero_add] at this; rw [this]; simp [cyc]
    · rw [show 2 * k + 5 + 1 = 2 * (k + 1) + 4 by ring, verts_even1]; simp [cyc]; omega
    · rw [show 2 * k + 4 + 1 = 2 * k + 5 by ring, verts_odd1]; simp [cyc]
  · obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [verts_six hx (by omega)]; simp [cyc]

theorem has_dn_up2 {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) : Has (dn x y) (up x (y + 1)) := by
  refine ⟨C x (y + 1), ⟨hx, by omega⟩, ?_⟩
  by_cases h1 : x = 3
  · subst h1
    rcases low_kinds hy with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := verts_even2 0; simp only [Nat.mul_zero, Nat.zero_add] at this; rw [this]; simp [cyc]
    · rw [show 2 * k + 5 + 1 = 2 * (k + 1) + 4 by ring, verts_even2]; simp [cyc]; omega
    · rw [show 2 * k + 4 + 1 = 2 * k + 5 by ring, verts_odd2]; simp [cyc]
  · obtain ⟨x, rfl⟩ : ∃ y', x = y' + 1 := ⟨x - 1, by omega⟩
    rw [verts_six (by omega) hy]; simp [cyc]

theorem has_six {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    Has (up x (y + 1)) (dn x y) ∧ Has (dn x y) (up x y) ∧ Has (up x y) (dn (x + 1) y) := by
  have hv : (C (x + 1) (y + 1)).Valid := ⟨by omega, by omega⟩
  refine ⟨⟨_, hv, ?_⟩, ⟨_, hv, ?_⟩, ⟨_, hv, ?_⟩⟩ <;> (rw [verts_six hx hy]; simp [cyc])

/-- edges at the houses, on both walls -/
theorem has_house (k : ℕ) :
    Has (ridge .one k) (eaveL .one k) ∧ Has (eaveL .one k) (up (2 * k + 3) 3) ∧
    Has (up (2 * k + 4) 3) (eaveR .one k) ∧ Has (eaveR .one k) (ridge .one (k + 1)) ∧
    Has (up (2 * k + 3) 3) (eaveL .one k) ∧ Has (eaveL .one k) (eaveR .one k) ∧ Has (eaveR .one k) (up (2 * k + 4) 3) ∧
    Has (eaveL .two k) (ridge .two k) ∧ Has (dn 3 (2 * k + 3)) (eaveL .two k) ∧
    Has (eaveR .two k) (dn 3 (2 * k + 4)) ∧ Has (ridge .two (k + 1)) (eaveR .two k) ∧
    Has (eaveL .two k) (dn 3 (2 * k + 3)) ∧ Has (eaveR .two k) (eaveL .two k) ∧ Has (dn 3 (2 * k + 4)) (eaveR .two k) := by
  have v1 : (C (2 * k + 5) 3).Valid := ⟨by omega, le_rfl⟩
  have v2 : (C (2 * k + 4) 3).Valid := ⟨by omega, le_rfl⟩
  have v3 : (C 3 (2 * k + 5)).Valid := ⟨le_rfl, by omega⟩
  have v4 : (C 3 (2 * k + 4)).Valid := ⟨le_rfl, by omega⟩
  have a1 : Has (ridge .one k) (eaveL .one k) ∧ Has (eaveL .one k) (up (2 * k + 3) 3) := by
    rcases k with _ | k
    · exact ⟨⟨C 3 3, ⟨le_rfl, le_rfl⟩, by decide⟩, ⟨C 3 3, ⟨le_rfl, le_rfl⟩, by decide⟩⟩
    · have v : (C (2 * k + 5) 3).Valid := ⟨by omega, le_rfl⟩
      constructor <;> refine ⟨_, v, ?_⟩ <;> rw [verts_odd1] <;> simp [cyc] <;> omega
  have a2 : Has (eaveL .two k) (ridge .two k) ∧ Has (dn 3 (2 * k + 3)) (eaveL .two k) := by
    rcases k with _ | k
    · exact ⟨⟨C 3 3, ⟨le_rfl, le_rfl⟩, by decide⟩, ⟨C 3 3, ⟨le_rfl, le_rfl⟩, by decide⟩⟩
    · have v : (C 3 (2 * k + 5)).Valid := ⟨le_rfl, by omega⟩
      constructor <;> refine ⟨_, v, ?_⟩ <;> rw [verts_odd2] <;> simp [cyc] <;> omega
  refine ⟨a1.1, a1.2, ⟨_, v1, ?_⟩, ⟨_, v1, ?_⟩, ⟨_, v2, ?_⟩, ⟨_, v2, ?_⟩, ⟨_, v2, ?_⟩, a2.1, a2.2, ⟨_, v3, ?_⟩, ⟨_, v3, ?_⟩,
    ⟨_, v4, ?_⟩, ⟨_, v4, ?_⟩, ⟨_, v4, ?_⟩⟩
  all_goals first
    | (rw [verts_odd1]; simp [cyc]; done) | (rw [verts_even1]; simp [cyc]; done)
    | (rw [verts_odd2]; simp [cyc]; done) | (rw [verts_even2]; simp [cyc]; done)

/-- edges of the houses -/
theorem has_house' (k : ℕ) :
    Has (foot .one (k + 1)) (ridge .one (k + 1)) ∧ Has (ridge .one (k + 1)) (eaveR .one k) ∧
    Has (eaveR .one k) (eaveL .one k) ∧ Has (eaveL .one k) (ridge .one k) ∧ Has (ridge .one k) (foot .one k) ∧
    Has (ridge .two (k + 1)) (foot .two (k + 1)) ∧ Has (eaveR .two k) (ridge .two (k + 1)) ∧
    Has (eaveL .two k) (eaveR .two k) ∧ Has (ridge .two k) (eaveL .two k) ∧ Has (foot .two k) (ridge .two k) := by
  refine ⟨⟨H .one k, trivial, ?_⟩, ⟨H .one k, trivial, ?_⟩, ⟨H .one k, trivial, ?_⟩, ⟨H .one k, trivial, ?_⟩,
    ⟨H .one k, trivial, ?_⟩, ⟨H .two k, trivial, ?_⟩, ⟨H .two k, trivial, ?_⟩, ⟨H .two k, trivial, ?_⟩,
    ⟨H .two k, trivial, ?_⟩, ⟨H .two k, trivial, ?_⟩⟩
  all_goals first
    | (rw [verts_H2]; simp [cyc]; done) | (simp [verts, cyc]; done)

theorem has_K : Has (foot .one 0) (ridge .one 0) ∧ Has (ridge .one 0) (ridge .two 0) ∧ Has (ridge .two 0) (foot .two 0) ∧
    Has (ridge .two 0) (ridge .one 0) := by
  refine ⟨⟨K, trivial, by decide⟩, ⟨K, trivial, by decide⟩, ⟨K, trivial, by decide⟩, ⟨C 3 3, ⟨le_rfl, le_rfl⟩, by decide⟩⟩

/-- a ridge or a foot has the edges of the next house, or of `K` -/
theorem has_foot (k : ℕ) : Has (foot .one k) (ridge .one k) ∧ Has (ridge .two k) (foot .two k) := by
  rcases k with _ | k
  · exact ⟨has_K.1, has_K.2.2.1⟩
  · obtain ⟨h1, _, _, _, _, h2, _⟩ := has_house' k
    exact ⟨h1, h2⟩

theorem reverse_has {c : CC} (hc : c.Valid) {u w : CV} (h : (u, w) ∈ cyc c.verts) : Bdry u w ∨ Has w u := by
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := has_K
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' 0
    simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr g5
    · exact Or.inr h4
    · exact Or.inr g10
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' (k + 1)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr g5
    · exact Or.inr m4
    · exact Or.inr m6
    · exact Or.inr m1
    · exact Or.inr (has_foot k).1
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl⟩)))
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' (k + 1)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    simp [verts_H2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr m8
    · exact Or.inr m13
    · exact Or.inr m11
    · exact Or.inr g10
    · exact Or.inl (Or.inl ⟨k, rfl, rfl⟩)
    · exact Or.inr (has_foot k).2
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house 0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' 0
    right
    simp [verts_33, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (has_six le_rfl le_rfl).2.1
    · exact m12
    · exact g9
    · exact has_K.2.1
    · exact g4
    · exact m5
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := has_house (k + 1)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' k
    obtain ⟨g1', g2', g3', g4', g5', g6', g7', g8', g9', g10'⟩ := has_house' (k + 1)
    right
    simp [verts_odd1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (has_six (by omega) le_rfl).2.1
    · exact (has_six (by omega) le_rfl).2.2
    · exact m7
    · exact g2
    · exact g4'
    · exact n5
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' k
    right
    simp [verts_even1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (has_six (by omega) le_rfl).2.1
    · exact (has_six (by omega) le_rfl).2.2
    · exact m2
    · exact g3
    · exact m3
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := has_house (k + 1)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' k
    obtain ⟨g1', g2', g3', g4', g5', g6', g7', g8', g9', g10'⟩ := has_house' (k + 1)
    right
    simp [verts_odd2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g7
    · exact m14
    · exact (has_six le_rfl (by omega)).1
    · exact (has_six le_rfl (by omega)).2.1
    · exact n12
    · exact g9'
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := has_house k
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := has_house' k
    right
    simp [verts_even2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m9
    · exact (has_six le_rfl (by omega)).1
    · exact (has_six le_rfl (by omega)).2.1
    · exact m10
    · exact g8
  · right
    simp [verts_six ha hb, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (has_six (by omega) (by omega)).2.1
    · exact (has_six (by omega) (by omega)).2.2
    · exact has_dn_up2 ha hb
    · exact has_up_dn ha hb
    · exact has_dn_up1 ha hb
    · exact (has_six (by omega) hb).1

theorem verts_nodup {c : CC} (hc : c.Valid) : c.verts.Nodup := by
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · decide
  · simp [verts]
  · simp [verts_H2]
  · decide
  · simp [verts_odd1]
  · simp [verts_even1]
  · simp [verts_odd2]
  · simp [verts_even2]
  · simp [verts_six ha hb]

theorem bdry_not_has {u w : CV} (h : Bdry u w) : ¬ Has w u := by
  rintro ⟨c, hc, h'⟩
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ <;>
    rcases h with ⟨m, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;>
    first
    | (simp [verts, cyc] at h'; done)
    | (simp [verts_H2, cyc] at h'; done)
    | (simp [verts, cyc] at h'; omega)
    | (simp [verts_H2, cyc] at h'; omega)
    | (simp [verts_33, cyc] at h'; done)
    | (simp [verts_odd1, cyc] at h'; done)
    | (simp [verts_even1, cyc] at h'; done)
    | (simp [verts_odd2, cyc] at h'; done)
    | (simp [verts_even2, cyc] at h'; done)
    | (simp [verts_six ha hb, cyc] at h'; done)

theorem not_both {c : CC} (hc : c.Valid) {u w : CV} (h : (u, w) ∈ cyc c.verts) : (w, u) ∉ cyc c.verts := by
  intro h1
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · simp [verts, cyc] at h h1; grind
  · simp [verts, cyc] at h h1; grind
  · simp [verts_H2, cyc] at h h1; grind
  · simp [verts_33, cyc] at h h1; grind
  · simp [verts_odd1, cyc] at h h1; grind
  · simp [verts_even1, cyc] at h h1; grind
  · simp [verts_odd2, cyc] at h h1; grind
  · simp [verts_even2, cyc] at h h1; grind
  · simp [verts_six ha hb, cyc] at h h1; grind

/-- **Lemma "corner"(ii) of the paper**: an oriented edge belongs to at most one cell; the reverse of an edge of a cell is an edge of exactly one
cell, and this is another cell, except for the boundary edges, whose reverses belong to no cell. -/
theorem corner_matched {c : CC} (hc : c.Valid) {u w : CV} (h : (u, w) ∈ cyc c.verts) :
    (∀ c' : CC, c'.Valid → (u, w) ∈ cyc c'.verts → c' = c) ∧
    ((Bdry u w ∧ ∀ c' : CC, c'.Valid → (w, u) ∉ cyc c'.verts) ∨
      (¬ Bdry u w ∧ ∃ c' : CC, c' ≠ c ∧ c'.Valid ∧ (w, u) ∈ cyc c'.verts ∧
        ∀ c'' : CC, c''.Valid → (w, u) ∈ cyc c''.verts → c'' = c')) := by
  have huniq : ∀ {u w : CV} {c c' : CC}, c.Valid → c'.Valid → (u, w) ∈ cyc c.verts → (u, w) ∈ cyc c'.verts → c' = c :=
    fun h1 h2 h3 h4 => (owner_eq h2 h4).symm.trans (owner_eq h1 h3)
  refine ⟨fun c' hc' h' => huniq hc hc' h h', ?_⟩
  by_cases hf : Bdry u w
  · exact Or.inl ⟨hf, fun c' hc' h' => bdry_not_has hf ⟨c', hc', h'⟩⟩
  · obtain ⟨c', h1, h2⟩ := (reverse_has hc h).resolve_left hf
    refine Or.inr ⟨hf, c', ?_, h1, h2, fun c'' hc'' h'' => huniq h1 hc'' h2 h''⟩
    rintro rfl
    exact not_both hc h h2

/-- all boundary edges are edges of `K` or of a house -/
theorem bdry_mem {u w : CV} (h : Bdry u w) : ∃ c : CC, (c = K ∨ ∃ s k, c = H s k) ∧ (u, w) ∈ cyc c.verts := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact ⟨H .two k, Or.inr ⟨_, _, rfl⟩, by rw [verts_H2]; simp [cyc]⟩
  · exact ⟨K, Or.inl rfl, by decide⟩
  · exact ⟨K, Or.inl rfl, by decide⟩
  · exact ⟨H .one k, Or.inr ⟨_, _, rfl⟩, by simp [verts, cyc]⟩

/-- the mirror image of a cell -/
theorem verts_mirror {c : CC} (hc : c.Valid) :
    c.mirror.Valid ∧ c.mirror.verts ~r (c.verts.map CV.mirror).reverse := by
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · exact ⟨trivial, 4, by decide⟩
  · refine ⟨trivial, 5, ?_⟩
    simp only [mirror, Wall.other]; rw [verts_H2]; simp [verts, CV.mirror, Wall.other]
  · refine ⟨trivial, 5, ?_⟩
    rw [verts_H2]; simp only [mirror, Wall.other]; simp [verts, CV.mirror, Wall.other]
  · exact ⟨⟨le_rfl, le_rfl⟩, 2, by decide⟩
  · refine ⟨⟨le_rfl, by omega⟩, 5, ?_⟩
    simp only [mirror]; rw [verts_odd1, verts_odd2]; simp [CV.mirror, Wall.other]
  · refine ⟨⟨le_rfl, by omega⟩, 4, ?_⟩
    simp only [mirror]; rw [verts_even1, verts_even2]; simp [CV.mirror, Wall.other]
  · refine ⟨⟨by omega, le_rfl⟩, 5, ?_⟩
    simp only [mirror]; rw [verts_odd1, verts_odd2]; simp [CV.mirror, Wall.other]
  · refine ⟨⟨by omega, le_rfl⟩, 4, ?_⟩
    simp only [mirror]; rw [verts_even1, verts_even2]; simp [CV.mirror, Wall.other]
  · refine ⟨⟨by omega, by omega⟩, 2, ?_⟩
    simp only [mirror]; rw [verts_six ha hb, verts_six hb ha]; simp [CV.mirror]

end CC

end RoundLean
