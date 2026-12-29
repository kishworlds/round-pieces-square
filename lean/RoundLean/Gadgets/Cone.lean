/-
The cone gadget (Section 4.4 of the paper): seven sectors of angle 60° around the apex, mapped by `z ↦ z^{6/7}` to the plane.
Main definitions: `zeta`, `e7`, `NV.flat`, `NV.pos`, `NC.Valid`, `NC.verts`.
-/
import RoundLean.Gadgets.CornerFar

open Metric Set

namespace RoundLean

/-- `ζ = e^{πi/3}` -/
noncomputable def zeta : ℂ := ⟨1 / 2, √3 / 2⟩
/-- `e^{2πi s/7}` -/
noncomputable def e7 (s : ZMod 7) : ℂ := Complex.exp ((2 * Real.pi * s.val / 7 : ℝ) * Complex.I)

/-- vertices of the Voronoi cells of the lattice in the cone.  In the sector `s` the lattice points are `a + b ζ`, `a, b ≥ 0`;
`up s a b` is the centre of the triangle `a+bζ, a+1+bζ, a+(b+1)ζ`, and `dn s a b` that of `a+1+bζ, a+1+(b+1)ζ, a+(b+1)ζ`. -/
inductive NV
  | up (s : ZMod 7) (a b : ℕ) | dn (s : ZMod 7) (a b : ℕ)
  deriving DecidableEq

/-- the coordinate of a vertex in its sector -/
noncomputable def NV.flat : NV → ℂ
  | up _ a b => a + b * zeta + ⟨1 / 2, 1 / (2 * √3)⟩
  | dn _ a b => a + b * zeta + ⟨1, 1 / √3⟩

def NV.sector : NV → ZMod 7
  | up s _ _ => s
  | dn s _ _ => s

/-- the image under `z ↦ z^{6/7}`, which maps the sector `s` to the sector of angle `360°/7` that begins at `e^{2πi s/7}` -/
noncomputable def NV.pos (v : NV) : ℂ := e7 v.sector * v.flat ^ (6 / 7 : ℂ)

/-- the cells: that of the apex, and that of the lattice point `a + b ζ` of the sector `s`, `a ≥ 1`, `b ≥ 0`
(the points `bζ` on the other side of the sector `s` belong to the sector `s + 1`) -/
inductive NC
  | apex | pt (s : ZMod 7) (a b : ℕ)
  deriving DecidableEq

def NC.Valid : NC → Prop
  | apex => True
  | pt _ a _ => 1 ≤ a

/-- the vertices of each cell, counterclockwise -/
def NC.verts : NC → List NV
  | apex => [.up 0 0 0, .up 1 0 0, .up 2 0 0, .up 3 0 0, .up 4 0 0, .up 5 0 0, .up 6 0 0]
  | pt s a b =>
    if b = 0 then [.up s a 0, .dn s (a - 1) 0, .up s (a - 1) 0, .up (s - 1) 0 (a - 1), .dn (s - 1) 0 (a - 1), .up (s - 1) 0 a]
    else [.up s a b, .dn s (a - 1) b, .up s (a - 1) b, .dn s (a - 1) (b - 1), .up s a (b - 1), .dn s a (b - 1)]

noncomputable def NC.poly (c : NC) : List ℂ := c.verts.map NV.pos

namespace NC
open NV

theorem verts_zero (s : ZMod 7) (a : ℕ) : (pt s (a + 1) 0).verts
    = [up s (a + 1) 0, dn s a 0, up s a 0, up (s - 1) 0 a, dn (s - 1) 0 a, up (s - 1) 0 (a + 1)] := by
  simp only [verts, ite_true, Nat.add_sub_cancel]

theorem verts_succ (s : ZMod 7) (a b : ℕ) : (pt s (a + 1) (b + 1)).verts
    = [up s (a + 1) (b + 1), dn s a (b + 1), up s a (b + 1), dn s a b, up s (a + 1) b, dn s (a + 1) b] := by
  simp only [verts, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]

theorem kinds {c : NC} (hc : c.Valid) : c = apex ∨ (∃ s a, c = pt s (a + 1) 0) ∨ ∃ s a b, c = pt s (a + 1) (b + 1) := by
  rcases c with _ | ⟨s, a, b⟩
  · exact Or.inl rfl
  · have ha : 1 ≤ a := hc
    obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    rcases b with _ | b
    · exact Or.inr (Or.inl ⟨s, a, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, a, b, rfl⟩)

/-! ### matching along edges -/

theorem apex_edges {u w : NV} : (u, w) ∈ cyc apex.verts ↔ ∃ s, u = up s 0 0 ∧ w = up (s + 1) 0 0 := by
  constructor
  · intro h
    simp only [verts, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ⟨5, rfl, rfl⟩, ⟨6, rfl, rfl⟩]
  · rintro ⟨s, rfl, rfl⟩
    revert s; decide

/-- the cell on the left side of an oriented edge -/
def owner : NV → NV → NC
  | .up s x y, .dn _ x' y' =>
    if x' = x then (if y' = y then (if x = 0 then pt (s + 1) (y + 1) 0 else pt s x (y + 1)) else pt s (x + 1) y) else pt s x y
  | .dn s x y, .up _ x' y' =>
    if x' = x then (if y' = y then pt s (x + 1) y else (if x = 0 then pt (s + 1) (y + 1) 0 else pt s x (y + 1)))
    else pt s (x + 1) (y + 1)
  | .up s x _, .up t x' _ => if t = s - 1 then pt s (x + 1) 0 else if x' = 0 then apex else pt t x' 0
  | .dn _ _ _, .dn _ _ _ => apex

theorem z7 : ∀ s : ZMod 7, s + 1 ≠ s - 1 ∧ s ≠ s - 1 ∧ s - 1 ≠ s ∧ s ≠ s - 1 - 1 := by decide
theorem z7' : ∀ s : ZMod 7, s ≠ s + 1 + 1 := by decide

theorem owner_eq {c : NC} (hc : c.Valid) {u w : NV} (h : (u, w) ∈ cyc c.verts) : owner u w = c := by
  rcases kinds hc with rfl | ⟨s, a, rfl⟩ | ⟨s, a, b, rfl⟩
  · obtain ⟨s, rfl, rfl⟩ := apex_edges.1 h
    simp [owner, (z7 s).1]
  · simp only [verts_zero, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [owner, (z7 s).2.2.2]
  · simp only [verts_succ, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [owner]

/-- some cell has the oriented edge `u → w` -/
def Has (u w : NV) : Prop := ∃ c : NC, c.Valid ∧ (u, w) ∈ cyc c.verts

theorem has1 (s : ZMod 7) (x y : ℕ) : Has (dn s x y) (up s (x + 1) y) :=
  ⟨pt s (x + 1) (y + 1), Nat.le_add_left _ _, by rw [verts_succ]; simp [cyc]⟩

theorem has2 (s : ZMod 7) (x y : ℕ) : Has (up s x y) (dn s x y) := by
  rcases x with _ | x
  · refine ⟨pt (s + 1) (y + 1) 0, Nat.le_add_left _ _, ?_⟩
    rw [verts_zero]; simp [cyc]
  · exact ⟨pt s (x + 1) (y + 1), Nat.le_add_left _ _, by rw [verts_succ]; simp [cyc]⟩

theorem has3 (s : ZMod 7) (x y : ℕ) : Has (dn s x y) (up s x (y + 1)) := by
  rcases x with _ | x
  · refine ⟨pt (s + 1) (y + 1) 0, Nat.le_add_left _ _, ?_⟩
    rw [verts_zero]; simp [cyc]
  · exact ⟨pt s (x + 1) (y + 1), Nat.le_add_left _ _, by rw [verts_succ]; simp [cyc]⟩

theorem has45 (s : ZMod 7) (x y : ℕ) : Has (up s (x + 1) y) (dn s x y) ∧ Has (dn s x y) (up s x y) := by
  rcases y with _ | y
  · constructor <;> exact ⟨pt s (x + 1) 0, Nat.le_add_left _ _, by rw [verts_zero]; simp [cyc]⟩
  · constructor <;> exact ⟨pt s (x + 1) (y + 1), Nat.le_add_left _ _, by rw [verts_succ]; simp [cyc]⟩

theorem has6 (s : ZMod 7) (x y : ℕ) : Has (up s x (y + 1)) (dn s x y) :=
  ⟨pt s (x + 1) (y + 1), Nat.le_add_left _ _, by rw [verts_succ]; simp [cyc]⟩

theorem has7 (s : ZMod 7) (x : ℕ) : Has (up (s - 1) 0 x) (up s x 0) := by
  rcases x with _ | x
  · exact ⟨apex, trivial, apex_edges.2 ⟨s - 1, rfl, by rw [sub_add_cancel]⟩⟩
  · exact ⟨pt s (x + 1) 0, Nat.le_add_left _ _, by rw [verts_zero]; simp [cyc]⟩

theorem has8 (s : ZMod 7) (x : ℕ) : Has (up s x 0) (up (s - 1) 0 x) :=
  ⟨pt s (x + 1) 0, Nat.le_add_left _ _, by rw [verts_zero]; simp [cyc]⟩

theorem reverse_has {c : NC} (hc : c.Valid) {u w : NV} (h : (u, w) ∈ cyc c.verts) : Has w u := by
  rcases kinds hc with rfl | ⟨s, a, rfl⟩ | ⟨s, a, b, rfl⟩
  · obtain ⟨s, rfl, rfl⟩ := apex_edges.1 h
    have := has8 (s + 1) 0
    rwa [add_sub_cancel_right] at this
  · simp only [verts_zero, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [has1 _ _ _, has2 _ _ _, has7 _ _, (has45 _ _ _).2, has6 _ _ _, has8 _ _]
  · simp only [verts_succ, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [has1 _ _ _, has2 _ _ _, has3 _ _ _, (has45 _ _ _).1, (has45 _ _ _).2, has6 _ _ _]

theorem not_both {c : NC} (hc : c.Valid) {u w : NV} (h : (u, w) ∈ cyc c.verts) : (w, u) ∉ cyc c.verts := by
  intro h1
  rcases kinds hc with rfl | ⟨s, a, rfl⟩ | ⟨s, a, b, rfl⟩
  · obtain ⟨s, rfl, rfl⟩ := apex_edges.1 h
    obtain ⟨t, h2, h3⟩ := apex_edges.1 h1
    simp only [up.injEq, and_true] at h2 h3
    rw [← h2] at h3
    exact z7' s h3
  · have hz := z7 s
    simp [verts_zero, cyc] at h h1; grind
  · simp [verts_succ, cyc] at h h1; grind

/-- **cone gadget, matching**: an oriented edge belongs to at most one cell, and the reverse of an edge of a cell is an edge of
exactly one cell, which is another one.  There is no boundary. -/
theorem cone_matched {c : NC} (hc : c.Valid) {u w : NV} (h : (u, w) ∈ cyc c.verts) :
    (∀ c' : NC, c'.Valid → (u, w) ∈ cyc c'.verts → c' = c) ∧
    ∃ c' : NC, c' ≠ c ∧ c'.Valid ∧ (w, u) ∈ cyc c'.verts ∧ ∀ c'' : NC, c''.Valid → (w, u) ∈ cyc c''.verts → c'' = c' := by
  have huniq : ∀ {u w : NV} {c c' : NC}, c.Valid → c'.Valid → (u, w) ∈ cyc c.verts → (u, w) ∈ cyc c'.verts → c' = c :=
    fun h1 h2 h3 h4 => (owner_eq h2 h4).symm.trans (owner_eq h1 h3)
  refine ⟨fun c' hc' h' => huniq hc hc' h h', ?_⟩
  obtain ⟨c', h1, h2⟩ := reverse_has hc h
  refine ⟨c', ?_, h1, h2, fun c'' hc'' h'' => huniq h1 hc'' h2 h''⟩
  rintro rfl
  exact not_both hc h h2

end NC

/-! ### the images of the regular hexagons -/

theorem zeta_exp : zeta = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [zeta]

theorem e7_ne (s : ZMod 7) : e7 s ≠ 0 := Complex.exp_ne_zero _

theorem e7_succ (s : ZMod 7) : e7 (s + 1) = e7 1 * e7 s := by
  have h : ∀ s : ZMod 7, (s + 1).val = s.val + 1 ∨ (s.val = 6 ∧ (s + 1).val = 0) := by decide
  have h1 : (1 : ZMod 7).val = 1 := by decide
  unfold e7
  rw [← Complex.exp_add, h1]
  rcases h s with h2 | ⟨h2, h3⟩
  · rw [h2]; congr 1; push_cast; ring
  · rw [h2, h3]
    have : ((2 * Real.pi * ((1:ℕ):ℝ) / 7 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * ((6:ℕ):ℝ) / 7 : ℝ) : ℂ) * Complex.I
        = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]; simp

/-- passing from a sector to the next one -/
theorem pow_zeta {z : ℂ} (hz : 0 < z.re) : (zeta * z) ^ (6 / 7 : ℂ) = e7 1 * z ^ (6 / 7 : ℂ) := by
  have h0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hpi := Real.pi_pos
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h1 : zeta * z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I + Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log h0, zeta_exp]
  have him : ((Real.pi / 3 : ℝ) * Complex.I + Complex.log z).im = Real.pi / 3 + z.arg := by simp [Complex.log_im]
  have h2 : Complex.log (zeta * z) = (Real.pi / 3 : ℝ) * Complex.I + Complex.log z := by
    rw [h1, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  rw [Complex.cpow_def_of_ne_zero (by rw [h1]; exact Complex.exp_ne_zero _), h2, Complex.cpow_def_of_ne_zero h0, e7,
    ← Complex.exp_add]
  congr 1
  have h1 : (1 : ZMod 7).val = 1 := by decide
  rw [h1]; push_cast; ring

/-- the regular hexagon around `p` (in the order of `GD.reg`) -/
noncomputable def hexAt (p : ℂ) : List ℂ :=
  [p + ⟨1 / 2, √3 / 6⟩, p + ⟨0, √3 / 3⟩, p + ⟨-1 / 2, √3 / 6⟩, p + ⟨-1 / 2, -(√3 / 6)⟩, p + ⟨0, -(√3 / 3)⟩, p + ⟨1 / 2, -(√3 / 6)⟩]

theorem hexAt_shape (p : ℂ) : IsShape GD.reg p (hexAt p) := by
  apply close_of_forall₂ (by norm_num)
  simp only [hexAt, GD.reg, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply near_shape <;> simp only [Complex.add_re, Complex.add_im] <;>
      (obtain ⟨hs1, hs2⟩ := sqrt3_bounds; push_cast; constructor <;> linarith))

/-- **the cone gadget consists of the images of the regular hexagons**: in the chart around `a + bζ` in which the sector `s`
begins at `arg z = 0`, the cell `pt s a b` is the image of the regular hexagon around `a + bζ` under `e^{2πi s/7} z^{6/7}` -/
theorem cone_poly (s : ZMod 7) (a b : ℕ) :
    (NC.pt s (a + 1) b).poly = (hexAt ((a + 1 : ℕ) + b * zeta)).map fun z => e7 s * z ^ (6 / 7 : ℂ) := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hs : ∀ z : ℂ, 0 < z.re → e7 (s - 1) * (zeta * z) ^ (6 / 7 : ℂ) = e7 s * z ^ (6 / 7 : ℂ) := by
    intro z hz
    rw [pow_zeta hz, ← mul_assoc, mul_comm (e7 (s - 1)), ← e7_succ, sub_add_cancel]
  rcases b with _ | b
  · unfold NC.poly
    rw [NC.verts_zero]
    simp only [List.map, hexAt, NV.pos, NV.sector, NV.flat, inv_sqrt3, inv_two_sqrt3, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · trivial
    · congr 2; apply Complex.ext <;> simp <;> ring
    · congr 2; apply Complex.ext <;> simp <;> ring
    · rw [← hs _ (by simp <;> linarith)]
      congr 2; apply Complex.ext
      · simp [zeta]; linear_combination (-1 / 12 : ℝ) * h3
      · simp [zeta]; ring
    · rw [← hs _ (by simp <;> linarith)]
      congr 2; apply Complex.ext
      · simp [zeta]; linear_combination (-1 / 6 : ℝ) * h3
      · simp [zeta]; ring
    · rw [← hs _ (by simp <;> linarith)]
      congr 2; apply Complex.ext
      · simp [zeta]; linear_combination (-1 / 12 : ℝ) * h3
      · simp [zeta]; ring
  · unfold NC.poly
    rw [NC.verts_succ]
    simp only [List.map, hexAt, NV.pos, NV.sector, NV.flat, inv_sqrt3, inv_two_sqrt3, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (congr 2; apply Complex.ext <;> simp [zeta] <;> ring)

/-- cells at distance at least `√3` from the apex -/
theorem cone_far {s : ZMod 7} {a b : ℕ} (h : ¬ (a = 0 ∧ b = 0)) :
    Margin 0 (125336 / 100000) (NC.pt s (a + 1) b).poly ∧ Margin (1 / 1000) (12885 / 10000) (NC.pt s (a + 1) b).poly := by
  rw [cone_poly]
  set p : ℂ := (a + 1 : ℕ) + b * zeta with hp
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hre : p.re = a + 1 + b / 2 := by rw [hp]; simp [zeta]; ring
  have him : p.im = b * (√3 / 2) := by rw [hp]; simp [zeta]
  have hN : 3 ≤ p.re ^ 2 + p.im ^ 2 := by
    rw [hre, him]
    have h1 : (1:ℝ) ≤ a + b := by
      have : 1 ≤ a + b := by omega
      exact_mod_cast this
    have h2 : ((b:ℝ) * (√3 / 2)) ^ 2 = 3 / 4 * b ^ 2 := by linear_combination (b ^ 2 / 4 : ℝ) * h3
    rw [h2]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ a + b - 1 by linarith) (show (0:ℝ) ≤ 2 + b by linarith), sq_nonneg (a:ℝ)]
  have hc : p + ipt GD.reg.o = p := by simp [ipt, GD.reg]; apply Complex.ext <;> simp
  have hρ : ((1732050000 : ℤ) : ℝ) / 10 ^ 9 ≤ ‖p + ipt GD.reg.o‖ := by
    rw [hc]
    apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg p) two_ne_zero).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    push_cast; norm_num; nlinarith
  have hr : ((GD.reg.R : ℝ) + 2) / 10 ^ 9 < (p + ipt GD.reg.o).re := by
    rw [hc, hre]; simp only [GD.reg]; push_cast; norm_num; linarith
  have e1 : ((((7:ℕ) : ℂ) - 1) / ((7:ℕ) : ℂ)) = 6 / 7 := by push_cast; norm_num
  have k1 : GD.reg.far 7 10597 10000 1732050000 21850662 0 125336 100000 21850664 = true := by decide +kernel
  have k2 : GD.reg.far 7 10597 10000 1732050000 21850662 1 12885 10000 22449865 = true := by decide +kernel
  have m1 := Shape.far_sound k1 (by norm_num) (hexAt_shape p) hρ hr (e7_ne s)
  have m2 := Shape.far_sound k2 (by norm_num) (hexAt_shape p) hρ hr (e7_ne s)
  rw [e1] at m1 m2
  rw [show (((0:ℤ) : ℝ) / 1000) = 0 by norm_num] at m1
  rw [show (((1:ℤ) : ℝ) / 1000) = 1 / 1000 by norm_num] at m2
  exact ⟨m1.mono (by norm_num), m2.mono (by norm_num)⟩

/-! ### the neighbours of the apex and the heptagon -/

/-- a certified value of `z^{6/7}`, `z = (X + Y√3 i)/6` -/
theorem pow67 {X Y : ℤ} {p : ℤ × ℤ} (h : powOk 7 3 X Y 6 1 1000000000 120000000 p = true) (hp : ‖ipt p‖ ≤ 3 / 2) :
    ‖(⟨(X : ℝ) / 6, Y * √3 / 6⟩ : ℂ) ^ (6 / 7 : ℂ) - ipt p‖ ≤ 13 / 10 ^ 9 := by
  have h1 := powOk_sound (Or.inl rfl) h
  have e1 : ((((7:ℕ) : ℂ) - 1) / ((7:ℕ) : ℂ)) = 6 / 7 := by push_cast; norm_num
  have e2 : (((((1:ℤ):ℝ) / ((1000000000 : ℤ) : ℝ) : ℝ)) : ℂ) * ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ = ipt p := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, ipt]; push_cast; ring
    · simp only [Complex.im_ofReal_mul, ipt]; push_cast; ring
  have e3 : ((1:ℤ):ℝ) / ((1000000000 : ℤ) : ℝ) * ‖(⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ)‖ = ‖ipt p‖ := by
    rw [← e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by push_cast; norm_num)]
  rw [e1, e2, e3] at h1
  push_cast at h1
  refine h1.trans ?_
  have := norm_nonneg (ipt p)
  norm_num
  linarith

theorem ipt_le {p : ℤ × ℤ} (h : p.1.natAbs + p.2.natAbs ≤ 1500000000) : ‖ipt p‖ ≤ 3 / 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ 1500000000 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    rw [Nat.cast_add, natAbs_real, natAbs_real] at this
    exact_mod_cast this
  simp only [ipt]
  rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 10 ^ 9 by positivity), ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem near_conj {z : ℂ} (hz : 0 < z.re) {x y : ℤ} {ε : ℝ} (h : ‖z ^ (6 / 7 : ℂ) - ipt (x, y)‖ ≤ ε) :
    ‖((starRingEnd ℂ) z) ^ (6 / 7 : ℂ) - ipt (x, -y)‖ ≤ ε := by
  have hpi := Real.pi_pos
  have ha := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))).2
  have h1 : (starRingEnd ℂ) (6 / 7 : ℂ) = 6 / 7 := by
    rw [show (6 / 7 : ℂ) = ((6 / 7 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  have h2 : ((starRingEnd ℂ) z) ^ (6 / 7 : ℂ) = (starRingEnd ℂ) (z ^ (6 / 7 : ℂ)) := by
    rw [Complex.conj_cpow _ _ (by linarith), h1]
  have h3 : ipt (x, -y) = (starRingEnd ℂ) (ipt (x, y)) := by
    apply Complex.ext <;> simp [ipt]; ring
  rw [h2, h3, ← map_sub, Complex.norm_conj]; exact h

theorem p67a : ‖(⟨9 / 6, 1 * √3 / 6⟩ : ℂ) ^ (6 / 7 : ℂ) - ipt (1418769145, 233278197)‖ ≤ 13 / 10 ^ 9 := by
  have := pow67 (X := 9) (Y := 1) (p := (1418769145, 233278197)) (by decide +kernel) (by
    refine norm_le_of_sq (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ipt]; push_cast; norm_num)
  push_cast at this; exact this

theorem p67b : ‖(⟨6 / 6, 2 * √3 / 6⟩ : ℂ) ^ (6 / 7 : ℂ) - ipt (1019189539, 490815814)‖ ≤ 13 / 10 ^ 9 := by
  have := pow67 (X := 6) (Y := 2) (p := (1019189539, 490815814)) (by decide +kernel) (by
    refine norm_le_of_sq (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ipt]; push_cast; norm_num)
  push_cast at this; exact this

theorem p67c : ‖(⟨3 / 6, 1 * √3 / 6⟩ : ℂ) ^ (6 / 7 : ℂ) - ipt (562638241, 270952297)‖ ≤ 13 / 10 ^ 9 := by
  have := pow67 (X := 3) (Y := 1) (p := (562638241, 270952297)) (by decide +kernel) (by
    refine norm_le_of_sq (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ipt]; push_cast; norm_num)
  push_cast at this; exact this

theorem margin_of_close {S : Shape} {γ : ℤ} {s : ℤ} {L : List ℂ} {ε : ℝ} (hε : ε ≤ s / 10 ^ 9) (hL : Close ε S.pts L)
    (h1 : S.ok γ 100000 s = true) (h2 : S.ok 12885 10000 (s + (S.R + s) / 1000 + 1) = true) :
    Margin 0 (γ / 100000) L ∧ Margin (1 / 1000) (12885 / 10000) L := by
  have hL' := hL.mono hε
  constructor
  · have := Shape.margin h1 (μ := 0) le_rfl hL' (by simp)
    exact this.mono (by norm_num)
  · have hR : (S.R : ℝ) + s ≤ 1000 * (((S.R + s) / 1000 : ℤ) : ℝ) + 1000 := by
      have : S.R + s ≤ 1000 * ((S.R + s) / 1000) + 1000 := by omega
      exact_mod_cast this
    have := Shape.margin h2 (μ := 1 / 1000) (by norm_num) hL' (by
      push_cast
      rw [← add_div, div_mul_div_comm, one_mul, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    exact this.mono (by norm_num)

/-- the seven neighbours of the apex -/
theorem cone_near (s : ZMod 7) :
    Margin 0 (116182 / 100000) (NC.pt s 1 0).poly ∧ Margin (1 / 1000) (12885 / 10000) (NC.pt s 1 0).poly := by
  set L : List ℂ := (hexAt 1).map fun z => z ^ (6 / 7 : ℂ) with hL
  have hp : (NC.pt s 1 0).poly = L.map fun z => e7 s * z + 0 := by
    have := cone_poly s 0 0
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at this
    rw [this, hL, List.map_map]
    apply List.map_congr_left
    intro z _; simp
  have hc : Close (13 / 10 ^ 9) GD.coneNb.pts L := by
    apply close_of_forall₂ (by positivity)
    have a1 : (1 + ⟨1 / 2, √3 / 6⟩ : ℂ) = ⟨9 / 6, 1 * √3 / 6⟩ := by apply Complex.ext <;> simp; norm_num
    have a2 : (1 + ⟨0, √3 / 3⟩ : ℂ) = ⟨6 / 6, 2 * √3 / 6⟩ := by apply Complex.ext <;> simp; ring
    have a3 : (1 + ⟨-1 / 2, √3 / 6⟩ : ℂ) = ⟨3 / 6, 1 * √3 / 6⟩ := by apply Complex.ext <;> simp; norm_num
    have a4 : (1 + ⟨-1 / 2, -(√3 / 6)⟩ : ℂ) = (starRingEnd ℂ) ⟨3 / 6, 1 * √3 / 6⟩ := by
      rw [← a3]; apply Complex.ext <;> simp
    have a5 : (1 + ⟨0, -(√3 / 3)⟩ : ℂ) = (starRingEnd ℂ) ⟨6 / 6, 2 * √3 / 6⟩ := by
      rw [← a2]; apply Complex.ext <;> simp
    have a6 : (1 + ⟨1 / 2, -(√3 / 6)⟩ : ℂ) = (starRingEnd ℂ) ⟨9 / 6, 1 * √3 / 6⟩ := by
      rw [← a1]; apply Complex.ext <;> simp
    simp only [hL, hexAt, GD.coneNb, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
    rw [a1, a2, a3, a4, a5, a6]
    exact ⟨p67a, p67b, p67c, near_conj (by norm_num) p67c, near_conj (by norm_num) p67b, near_conj (by norm_num) p67a⟩
  obtain ⟨m1, m2⟩ := margin_of_close (γ := 116182) (s := 20) (by norm_num) hc (by decide +kernel) (by decide +kernel)
  rw [hp]
  exact ⟨(m1.affine le_rfl (e7_ne s) 0).mono (by norm_num), m2.affine (by norm_num) (e7_ne s) 0⟩

/-- `e^{2πi/7}` in units of `10⁻¹⁸` -/
theorem e7_near : ‖e7 1 - ⟨623489801858733530 / 10 ^ 18, 781831482468029809 / 10 ^ 18⟩‖ ≤ 1 / 10 ^ 16 := by
  have h := powOk_sound (q := 7) (Or.inl rfl) (m := 3) (X := 1) (Y := 1) (N := 2) (k := 1) (l := 10 ^ 18) (K := 5 * 10 ^ 16)
    (p := (623489801858733530, 781831482468029809)) (by decide +kernel)
  have hz : (⟨((1:ℤ):ℝ) / ((2:ℤ):ℝ), ((1:ℤ):ℝ) * √((3:ℤ):ℝ) / ((2:ℤ):ℝ)⟩ : ℂ) = zeta := by
    apply Complex.ext <;> simp [zeta]
  have h1 : zeta ^ ((((7:ℕ) : ℂ) - 1) / ((7:ℕ) : ℂ)) = e7 1 := by
    have e1 : ((((7:ℕ) : ℂ) - 1) / ((7:ℕ) : ℂ)) = 6 / 7 := by push_cast; norm_num
    have := pow_zeta (z := 1) (by simp)
    rw [mul_one, Complex.one_cpow, mul_one] at this
    rw [e1, this]
  rw [hz, h1] at h
  have h2 : (((((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) : ℝ)) : ℂ) * ⟨((623489801858733530 : ℤ) : ℝ), ((781831482468029809 : ℤ) : ℝ)⟩
      = ⟨623489801858733530 / 10 ^ 18, 781831482468029809 / 10 ^ 18⟩ := by
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul]; push_cast; ring
    · simp only [Complex.im_ofReal_mul]; push_cast; ring
  simp only at h
  rw [h2] at h
  refine h.trans ?_
  have h3 : ‖(⟨((623489801858733530 : ℤ) : ℝ), ((781831482468029809 : ℤ) : ℝ)⟩ : ℂ)‖ ≤ 2 * 10 ^ 18 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only; norm_num
  have h4 : 1 / (((5 * 10 ^ 16 : ℤ)) : ℝ) * (((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) * ‖(⟨((623489801858733530 : ℤ) : ℝ), ((781831482468029809 : ℤ) : ℝ)⟩ : ℂ)‖)
      ≤ 1 / (((5 * 10 ^ 16 : ℤ)) : ℝ) * (((1:ℤ):ℝ) / ((10 ^ 18 : ℤ) : ℝ) * (2 * 10 ^ 18)) := by gcongr
  refine h4.trans ?_
  push_cast; norm_num

/-- integer check: `q ≈ e^{2πi/7} p` -/
def rotOk (p q : ℤ × ℤ) : Bool :=
  decide ((623489801858733530 * p.1 - 781831482468029809 * p.2 - q.1 * 10 ^ 18).natAbs
    + (623489801858733530 * p.2 + 781831482468029809 * p.1 - q.2 * 10 ^ 18).natAbs ≤ 2 * 10 ^ 18)
  && decide (p.1.natAbs + p.2.natAbs ≤ 1500000000)

theorem rot_step {s : ZMod 7} {c : ℂ} {p q : ℤ × ℤ} {ε : ℝ} (h : ‖e7 s * c - ipt p‖ ≤ ε) (hk : rotOk p q = true) :
    ‖e7 (s + 1) * c - ipt q‖ ≤ ε + 3 / 10 ^ 9 := by
  unfold rotOk at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  have hp := ipt_le h2
  have h7 := e7_near
  set E : ℂ := ⟨623489801858733530 / 10 ^ 18, 781831482468029809 / 10 ^ 18⟩ with hE
  have h1r : |(623489801858733530 * p.1 - 781831482468029809 * p.2 - q.1 * 10 ^ 18 : ℝ)|
      + |(623489801858733530 * p.2 + 781831482468029809 * p.1 - q.2 * 10 ^ 18 : ℝ)| ≤ 2 * 10 ^ 18 := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_add, natAbs_real, natAbs_real] at this
    push_cast at this; norm_num at this ⊢; exact this
  have h3 : ‖E * ipt p - ipt q‖ ≤ 2 / 10 ^ 9 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have k1 : (E * ipt p - ipt q).re = (623489801858733530 * p.1 - 781831482468029809 * p.2 - q.1 * 10 ^ 18 : ℝ) / 10 ^ 27 := by
      simp only [hE, ipt, Complex.sub_re, Complex.mul_re]; ring
    have k2 : (E * ipt p - ipt q).im = (623489801858733530 * p.2 + 781831482468029809 * p.1 - q.2 * 10 ^ 18 : ℝ) / 10 ^ 27 := by
      simp only [hE, ipt, Complex.sub_im, Complex.mul_im]; ring
    rw [k1, k2, abs_div, abs_div, abs_of_pos (show (0:ℝ) < 10 ^ 27 by positivity), ← add_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn : ‖e7 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have e : e7 (s + 1) * c - ipt q = e7 1 * (e7 s * c - ipt p) + ((e7 1 - E) * ipt p + (E * ipt p - ipt q)) := by
    rw [e7_succ]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hn, one_mul]
  have h4 : ‖(e7 1 - E) * ipt p‖ ≤ 1 / 10 ^ 9 := by
    rw [norm_mul]
    calc _ ≤ (1 / 10 ^ 16 : ℝ) * (3 / 2) := mul_le_mul h7 hp (norm_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  have h5 := norm_add_le ((e7 1 - E) * ipt p) (E * ipt p - ipt q)
  have : (3:ℝ) / 10 ^ 9 = 1 / 10 ^ 9 + 2 / 10 ^ 9 := by ring
  linarith

/-- the cell of the apex, a regular heptagon -/
theorem cone_apex : Margin 0 (110992 / 100000) NC.apex.poly ∧ Margin (1 / 1000) (12885 / 10000) NC.apex.poly := by
  set c : ℂ := (⟨3 / 6, 1 * √3 / 6⟩ : ℂ) ^ (6 / 7 : ℂ) with hc
  have hpos : ∀ s, (NV.up s 0 0).pos = e7 s * c := by
    intro s
    have : ((0:ℕ) + (0:ℕ) * zeta + ⟨1 / 2, 1 / (2 * √3)⟩ : ℂ) = ⟨3 / 6, 1 * √3 / 6⟩ := by
      rw [inv_two_sqrt3]; apply Complex.ext <;> simp; norm_num
    simp only [NV.pos, NV.sector, NV.flat, this, hc]
  have e0 : e7 0 = 1 := by simp [e7]
  have v0 : ‖e7 0 * c - ipt (562638241, 270952297)‖ ≤ 13 / 10 ^ 9 := by rw [e0, one_mul]; exact p67c
  have v1 := rot_step (q := (138960170, 608824284)) v0 (by decide +kernel)
  have v2 := rot_step (q := (-389357744, 488239168)) v1 (by decide +kernel)
  have v3 := rot_step (q := (-624481335, 0)) v2 (by decide +kernel)
  have v4 := rot_step (q := (-389357744, -488239168)) v3 (by decide +kernel)
  have v5 := rot_step (q := (138960170, -608824284)) v4 (by decide +kernel)
  have v6 := rot_step (q := (562638241, -270952297)) v5 (by decide +kernel)
  rw [show (0 + 1 : ZMod 7) = 1 by decide] at v1 v2 v3 v4 v5 v6
  rw [show (1 + 1 : ZMod 7) = 2 by decide] at v2 v3 v4 v5 v6
  rw [show (2 + 1 : ZMod 7) = 3 by decide] at v3 v4 v5 v6
  rw [show (3 + 1 : ZMod 7) = 4 by decide] at v4 v5 v6
  rw [show (4 + 1 : ZMod 7) = 5 by decide] at v5 v6
  rw [show (5 + 1 : ZMod 7) = 6 by decide] at v6
  have hcl : Close (60 / 10 ^ 9) GD.hepta.pts NC.apex.poly := by
    apply close_of_forall₂ (by positivity)
    simp only [NC.poly, NC.verts, GD.hepta, List.map, List.forall₂_cons, List.Forall₂.nil, and_true, hpos]
    refine ⟨v0.trans ?_, v1.trans ?_, v2.trans ?_, v3.trans ?_, v4.trans ?_, v5.trans ?_, v6.trans ?_⟩ <;> norm_num
  obtain ⟨m1, m2⟩ := margin_of_close (γ := 110992) (s := 60) (by norm_num) hcl (by decide +kernel) (by decide +kernel)
  exact ⟨m1.mono (by norm_num), m2⟩

/-- **Lemma "cone point" of the paper**: the cells of the cone gadget are strictly convex and counterclockwise; the ratio is at most `1.10992` for the
cell of the apex, `1.16182` for its seven neighbours, and `1.25336` for all others -/
theorem cone_ratio : (StrictCCW NC.apex.poly ∧ aspect (cell NC.apex.poly) ≤ 110992 / 100000) ∧
    (∀ s, StrictCCW (NC.pt s 1 0).poly ∧ aspect (cell (NC.pt s 1 0).poly) ≤ 116182 / 100000) ∧
    ∀ c : NC, c.Valid → StrictCCW c.poly ∧ aspect (cell c.poly) ≤ 125336 / 100000 := by
  refine ⟨cone_apex.1.self le_rfl, fun s => (cone_near s).1.self le_rfl, fun c hc => ?_⟩
  rcases c with _ | ⟨s, a, b⟩
  · exact (cone_apex.1.mono (by norm_num)).self le_rfl
  · have ha : 1 ≤ a := hc
    obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact ((cone_near s).1.mono (by norm_num)).self le_rfl
    · exact (cone_far h).1.self le_rfl

/-- the cone gadget has the margin `μ = 1/1000` with the ratio `1.2885` -/
theorem cone_margin {c : NC} (hc : c.Valid) : Margin (1 / 1000) (12885 / 10000) c.poly := by
  rcases c with _ | ⟨s, a, b⟩
  · exact cone_apex.2
  · have ha : 1 ≤ a := hc
    obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact (cone_near s).2
    · exact (cone_far h).2

end RoundLean
