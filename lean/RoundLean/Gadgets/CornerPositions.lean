/-
The corner gadget: positions of the vertices (Section 4.3 of the paper), and the mirror symmetry of the positions.
Main definitions: `omega`, `e54`, `e108`, `CV.strip`, `CV.flat`, `CV.pos` (and `cornerTable`).
-/
import RoundLean.Gadgets.StripMargin

open Metric Set

namespace RoundLean

/-- `ω = e^{2πi/3}` -/
noncomputable def omega : ℂ := ⟨-1 / 2, √3 / 2⟩
/-- `e^{54° i}` -/
noncomputable def e54 : ℂ := Complex.exp ((3 * Real.pi / 10 : ℝ) * Complex.I)
/-- `e^{108° i}` -/
noncomputable def e108 : ℂ := Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I)

/-- reflection of the wedge of angle 120° -/
noncomputable def mir120 (z : ℂ) : ℂ := omega * (starRingEnd ℂ) z
/-- reflection of the wedge of angle 108° -/
noncomputable def mir108 (z : ℂ) : ℂ := e108 * (starRingEnd ℂ) z

/-- the position in the strip along wall 1: the strip gadget is shifted by `3/2` to the right -/
noncomputable def CV.strip : CV → ℂ
  | tip => 0
  | foot _ k => 3 / 2 + (SV.foot k).pos
  | ridge _ k => 3 / 2 + (SV.ridge k).pos
  | eaveL _ k => 3 / 2 + (SV.eaveL k).pos
  | eaveR _ k => 3 / 2 + (SV.eaveR k).pos
  | up a b => 3 / 2 + (SV.up a b).pos
  | dn a b => 3 / 2 + (SV.dn a b).pos

/-- the flat position of a vertex: in the strip along wall 1, or in its mirror image along wall 2, or (three regular cells) the
common vertex of the cells of the lattice points `a + b ω`.  The corner vertex and the vertices with `a, b ≤ 4` have none
(their value here is not used). -/
noncomputable def CV.flat : CV → ℂ
  | tip => 0
  | foot .one k => (foot .one k).strip
  | foot .two k => mir120 (foot .one k).strip
  | ridge .one k => (ridge .one k).strip
  | ridge .two k => mir120 (ridge .one k).strip
  | eaveL .one k => (eaveL .one k).strip
  | eaveL .two k => mir120 (eaveL .one k).strip
  | eaveR .one k => (eaveR .one k).strip
  | eaveR .two k => mir120 (eaveR .one k).strip
  | up a b =>
    if 5 ≤ a ∧ 5 ≤ b then a + b * omega + ⟨1 / 2, 1 / (2 * √3)⟩
    else if 5 ≤ a then (up a b).strip else mir120 (dn b a).strip
  | dn a b =>
    if 5 ≤ a ∧ 5 ≤ b then a + b * omega + ⟨0, 1 / √3⟩
    else if 5 ≤ a then (dn a b).strip else mir120 (up b a).strip

/-- the row of the table for a vertex, if there is one -/
def CV.tab (v : CV) : Option (ℤ × ℤ) := cornerTable.lookup v

/-- the position of a vertex in the gadget: the corner vertex; the table; the mirror image of the table; `(10/9) z^{9/10}` -/
noncomputable def CV.pos (v : CV) : ℂ :=
  if v = tip then -0.368951471 * e54
  else match v.tab with
    | some q => ipt q
    | none => match v.mirror.tab with
      | some q => mir108 (ipt q)
      | none => 10 / 9 * v.flat ^ (9 / 10 : ℂ)

/-- the vertex is tabulated (itself or its mirror image) -/
def CV.Tabulated (v : CV) : Prop := v = tip ∨ v.tab ≠ none ∨ v.mirror.tab ≠ none

/-- the polygon of a cell -/
noncomputable def CC.poly (c : CC) : List ℂ := c.verts.map CV.pos

/-! ### the rotations -/

theorem omega_exp : omega = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omega]
  norm_num

theorem norm_e108 : ‖e108‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem norm_omega : ‖omega‖ = 1 := by rw [omega_exp]; exact Complex.norm_exp_ofReal_mul_I _

theorem mul_conj_of_norm {a : ℂ} (h : ‖a‖ = 1) : a * (starRingEnd ℂ) a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem mir_mir {a : ℂ} (h : ‖a‖ = 1) (z : ℂ) : a * (starRingEnd ℂ) (a * (starRingEnd ℂ) z) = z := by
  rw [map_mul, Complex.conj_conj, ← mul_assoc, mul_conj_of_norm h, one_mul]

theorem mir120_mir120 (z : ℂ) : mir120 (mir120 z) = z := mir_mir norm_omega z
theorem mir108_mir108 (z : ℂ) : mir108 (mir108 z) = z := mir_mir norm_e108 z

theorem e54_sq : e54 * e54 = e108 := by
  unfold e54 e108
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- the map `P(z) = (10/9) z^{9/10}` takes one reflection to the other -/
theorem pow_mir {z : ℂ} (h0 : z ≠ 0) (him : 0 ≤ z.im) : (mir120 z) ^ (9 / 10 : ℂ) = mir108 (z ^ (9 / 10 : ℂ)) := by
  have hpi := Real.pi_pos
  have a1 := Complex.arg_nonneg_iff.2 him
  have a2 := Complex.arg_le_pi z
  have h1 : mir120 z = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I + (starRingEnd ℂ) (Complex.log z)) := by
    rw [Complex.exp_add, Complex.exp_conj, Complex.exp_log h0, mir120, omega_exp]
  have hm : mir120 z ≠ 0 := by rw [h1]; exact Complex.exp_ne_zero _
  have him' : ((2 * Real.pi / 3 : ℝ) * Complex.I + (starRingEnd ℂ) (Complex.log z)).im = 2 * Real.pi / 3 - z.arg := by
    simp only [Complex.add_im, Complex.conj_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re]
    ring
  have h2 : Complex.log (mir120 z) = (2 * Real.pi / 3 : ℝ) * Complex.I + (starRingEnd ℂ) (Complex.log z) := by
    rw [h1, Complex.log_exp]
    · rw [him']; linarith
    · rw [him']; linarith
  rw [Complex.cpow_def_of_ne_zero hm, h2, mir108, Complex.cpow_def_of_ne_zero h0, e108, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul]
  have : (starRingEnd ℂ) (9 / 10 : ℂ) = 9 / 10 := by
    rw [show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [this]; push_cast; ring

/-! ### properties of the table -/

theorem lookup_mem {α β : Type} [DecidableEq α] : ∀ (L : List (α × β)) (a : α) (b : β), L.lookup a = some b → (a, b) ∈ L
  | [], a, b, h => by simp at h
  | (x, y) :: t, a, b, h => by
    rw [List.lookup_cons] at h
    by_cases hax : a = x
    · subst hax; simp at h; subst h; exact List.mem_cons_self
    · have : (a == x) = false := by simpa using hax
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem t a b h)

/-- bounds for the names in the table -/
def CV.small : CV → Bool
  | tip => false
  | foot s k => decide (s = .one) && decide (k ≤ 2)
  | ridge s k => decide (s = .one) && decide (k ≤ 2)
  | eaveL s k => decide (s = .one) && decide (k ≤ 2)
  | eaveR s k => decide (s = .one) && decide (k ≤ 1)
  | up a b => decide (b ≤ a) && decide (a ≤ 7)
  | dn a b => decide (b < a) && decide (a ≤ 7)

theorem table_small : ∀ x ∈ cornerTable, x.1.small = true := by decide +kernel

theorem CV.small_of_tab {v : CV} (h : v.tab ≠ none) : v.small = true := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h
  exact table_small _ (lookup_mem _ _ _ hq)

theorem CV.mirror_mirror (v : CV) : v.mirror.mirror = v := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> first | rfl | (cases s <;> rfl)

/-- a vertex and its mirror image are not both in the table -/
theorem CV.not_both {v : CV} (h : v.tab ≠ none) : v.mirror.tab = none := by
  by_contra h2
  have h3 := small_of_tab h
  have h4 := small_of_tab h2
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp [small] at h3
  all_goals first
    | (cases s <;> simp [small, mirror, Wall.other] at h3 h4; done)
    | (simp [small, mirror] at h3 h4; omega)

/-! ### symmetry of the positions -/

theorem CV.mirror_tip {v : CV} (h : v ≠ tip) : v.mirror ≠ tip := by
  intro h1; apply h; rw [← v.mirror_mirror, h1]; rfl

theorem mir108_tip : mir108 (-0.368951471 * e54) = -0.368951471 * e54 := by
  have h1 : (starRingEnd ℂ) (-0.368951471 : ℂ) = -0.368951471 := by
    rw [show (-0.368951471 : ℂ) = ((-0.368951471 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  have h2 : e54 * (starRingEnd ℂ) e54 = 1 := mul_conj_of_norm (Complex.norm_exp_ofReal_mul_I _)
  rw [mir108, map_mul, h1, ← e54_sq]
  linear_combination (-0.368951471 * e54) * h2

/-- the names that occur: `a, b ≥ 3` -/
def CV.Ok : CV → Prop
  | up a b => 3 ≤ a ∧ 3 ≤ b
  | dn a b => 3 ≤ a ∧ 3 ≤ b
  | _ => True

theorem SV.pos_im_nonneg (v : SV) : 0 ≤ v.pos.im := by
  rcases v with k | k | k | k | ⟨a, j⟩ | ⟨a, j⟩ <;> simp only [pos] <;> (try split_ifs) <;> first | positivity | norm_num

theorem strip_regular_up (a b : ℕ) (hb : 5 ≤ b) : (CV.up a b).strip = a + b * omega + ⟨1 / 2, 1 / (2 * √3)⟩ := by
  have h3 : ¬ b = 3 := by omega
  have h4 : ¬ b = 4 := by omega
  simp only [CV.strip, SV.pos, h3, h4, ite_false]
  apply Complex.ext
  · simp [omega]; ring
  · simp [omega]

theorem strip_regular_dn (a b : ℕ) (hb : 5 ≤ b) : (CV.dn a b).strip = a + b * omega + ⟨0, 1 / √3⟩ := by
  have h3 : ¬ b = 3 := by omega
  have h4 : ¬ b = 4 := by omega
  simp only [CV.strip, SV.pos, h3, h4, ite_false]
  apply Complex.ext
  · simp [omega]; ring
  · simp [omega]

/-- for `a ≥ 5` the flat position is the one in the strip along wall 1, in all rows -/
theorem flat_up {a b : ℕ} (ha : 5 ≤ a) : (CV.up a b).flat = (CV.up a b).strip := by
  by_cases hb : 5 ≤ b
  · simp only [CV.flat, ha, hb, and_self, ite_true, strip_regular_up a b hb]
  · simp only [CV.flat, ha, hb, and_false, ite_false, ite_true]

theorem flat_dn {a b : ℕ} (ha : 5 ≤ a) : (CV.dn a b).flat = (CV.dn a b).strip := by
  by_cases hb : 5 ≤ b
  · simp only [CV.flat, ha, hb, and_self, ite_true, strip_regular_dn a b hb]
  · simp only [CV.flat, ha, hb, and_false, ite_false, ite_true]

/-- the regular vertices are symmetric -/
theorem regular_mirror (a b : ℕ) :
    (b + a * omega + ⟨0, 1 / √3⟩ : ℂ) = mir120 (a + b * omega + ⟨1 / 2, 1 / (2 * √3)⟩) := by
  have h := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [inv_sqrt3, inv_two_sqrt3]
  apply Complex.ext
  · simp [omega, mir120]; linear_combination (-(b:ℝ) / 4 - 1 / 12) * h
  · simp [omega, mir120]; ring

theorem pos_mirror_tab {v : CV} (hv : v ≠ .tip) (h : v.tab ≠ none ∨ v.mirror.tab ≠ none) :
    v.mirror.pos = mir108 v.pos := by
  have hm := CV.mirror_tip hv
  unfold CV.pos
  rw [ite_eq_right hv, ite_eq_right hm, CV.mirror_mirror]
  rcases h3 : v.tab with _ | q
  · rcases h4 : v.mirror.tab with _ | q
    · simp [h3, h4] at h
    · simp only [mir108_mir108]
  · have h4 := CV.not_both (v := v) (by rw [h3]; simp)
    simp only [h4]

theorem CV.strip_im_nonneg (v : CV) : 0 ≤ v.strip.im := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp [CV.strip]
  all_goals (simp only [CV.strip, Complex.add_im]; norm_num; exact SV.pos_im_nonneg _)

/-- the main case of the symmetry: `v` has a flat position in the strip along wall 1 -/
theorem pos_mirror_aux {v : CV} (hv : v ≠ .tip) (h1 : v.flat = v.strip) (h2 : v.mirror.flat = mir120 v.strip)
    (h0 : v.strip ≠ 0) : v.mirror.pos = mir108 v.pos := by
  by_cases h : v.tab ≠ none ∨ v.mirror.tab ≠ none
  · exact pos_mirror_tab hv h
  push Not at h
  have hm := CV.mirror_tip hv
  unfold CV.pos
  rw [ite_eq_right hv, ite_eq_right hm, CV.mirror_mirror, h.1, h.2]
  simp only [h1, h2]
  rw [pow_mir h0 v.strip_im_nonneg, mir108, mir108, map_mul]
  have : (starRingEnd ℂ) (10 / 9 : ℂ) = 10 / 9 := by
    rw [show (10 / 9 : ℂ) = ((10 / 9 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [this]; ring

theorem strip_ne_zero {v : CV} (h : 0 < v.strip.re ∨ 0 < v.strip.im) : v.strip ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

theorem strip_up_ne (a b : ℕ) : (CV.up a b).strip ≠ 0 := by
  apply strip_ne_zero; right
  simp only [CV.strip, Complex.add_im, SV.pos]
  norm_num
  split_ifs <;> first | positivity | norm_num

theorem strip_dn_ne (a b : ℕ) : (CV.dn a b).strip ≠ 0 := by
  apply strip_ne_zero; right
  simp only [CV.strip, Complex.add_im, SV.pos]
  norm_num
  split_ifs <;> first | positivity | norm_num

theorem flip_mirror {v : CV} (h : v.mirror.mirror.pos = mir108 v.mirror.pos) : v.mirror.pos = mir108 v.pos := by
  rw [CV.mirror_mirror] at h
  rw [h, mir108_mir108]

theorem pos_mirror_up {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : (CV.up a b).mirror.pos = mir108 (CV.up a b).pos := by
  by_cases h1 : 5 ≤ a
  · refine pos_mirror_aux (by simp) (flat_up h1) ?_ (strip_up_ne a b)
    simp only [CV.mirror]
    by_cases h2 : 5 ≤ b
    · rw [flat_dn h2, strip_regular_dn b a h1, strip_regular_up a b h2, regular_mirror]
    · simp only [CV.flat, h2, false_and, ite_false]
  · by_cases h2 : 5 ≤ b
    · apply flip_mirror
      simp only [CV.mirror]
      refine pos_mirror_aux (v := .dn b a) (by simp) (flat_dn h2) ?_ (strip_dn_ne b a)
      simp only [CV.mirror, CV.flat, h1, false_and, ite_false]
    · apply pos_mirror_tab (by simp)
      have h3 : a = 3 ∨ a = 4 := by omega
      have h4 : b = 3 ∨ b = 4 := by omega
      rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> decide +kernel

theorem pos_mirror_dn {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : (CV.dn a b).mirror.pos = mir108 (CV.dn a b).pos := by
  apply flip_mirror
  exact pos_mirror_up hb ha

/-- **symmetry**: the position of the mirror image of a vertex is the mirror image of its position -/
theorem pos_mirror {v : CV} (hv : v.Ok) : v.mirror.pos = mir108 v.pos := by
  have hf : ∀ k : ℕ, 0 < (3 / 2 + 2 * (k:ℝ)) := fun k => by positivity
  have h1 : ∀ k, (CV.foot .one k).mirror.pos = mir108 (CV.foot .one k).pos := fun k => by
    refine pos_mirror_aux (by simp) rfl rfl (strip_ne_zero (Or.inl ?_))
    simp [CV.strip, SV.pos]; positivity
  have h2 : ∀ k, (CV.ridge .one k).mirror.pos = mir108 (CV.ridge .one k).pos := fun k => by
    refine pos_mirror_aux (by simp) rfl rfl (strip_ne_zero (Or.inl ?_))
    simp [CV.strip, SV.pos]; positivity
  have h3 : ∀ k, (CV.eaveL .one k).mirror.pos = mir108 (CV.eaveL .one k).pos := fun k => by
    refine pos_mirror_aux (by simp) rfl rfl (strip_ne_zero (Or.inr ?_))
    simp [CV.strip, SV.pos]
  have h4 : ∀ k, (CV.eaveR .one k).mirror.pos = mir108 (CV.eaveR .one k).pos := fun k => by
    refine pos_mirror_aux (by simp) rfl rfl (strip_ne_zero (Or.inr ?_))
    simp [CV.strip, SV.pos]
  rcases v with _ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have : CV.pos .tip = -0.368951471 * e54 := by unfold CV.pos; simp
    rw [show CV.mirror .tip = .tip from rfl, this, mir108_tip]
  · exact h1 k
  · exact flip_mirror (h1 k)
  · exact h2 k
  · exact flip_mirror (h2 k)
  · exact h3 k
  · exact flip_mirror (h3 k)
  · exact h4 k
  · exact flip_mirror (h4 k)
  · exact pos_mirror_up hv.1 hv.2
  · exact pos_mirror_dn hv.1 hv.2

theorem verts_ok {c : CC} (hc : c.Valid) : ∀ v ∈ c.verts, v.Ok := by
  intro v hv
  rcases CC.kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · simp [CC.verts] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [CC.verts] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [CC.verts_H2] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [CC.verts_33] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨le_rfl, le_rfl⟩
  · simp [CC.verts_odd1] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨by omega, by omega⟩
  · simp [CC.verts_even1] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨by omega, by omega⟩
  · simp [CC.verts_odd2] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨by omega, by omega⟩
  · simp [CC.verts_even2] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨by omega, by omega⟩
  · simp [CC.verts_six ha hb] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- a margin passes to the mirror image of a cell -/
theorem Margin.mirror {μ γ : ℝ} (hμ : 0 ≤ μ) {c : CC} (hc : c.Valid) (h : Margin μ γ c.poly) : Margin μ γ c.mirror.poly := by
  obtain ⟨_, n, hn⟩ := CC.verts_mirror hc
  -- the list of the mirror image, before the rotation
  have h1 : (c.verts.map CV.mirror).reverse.map CV.pos = ((c.poly.map (starRingEnd ℂ)).reverse).map fun z => e108 * z + 0 := by
    unfold CC.poly
    rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp, add_zero]
    exact pos_mirror (verts_ok hc v hv)
  have h2 : Margin μ γ ((c.verts.map CV.mirror).reverse.map CV.pos) := by
    rw [h1]
    exact (h.conj_reverse hμ).affine hμ (by unfold e108; exact Complex.exp_ne_zero _) 0
  rw [← hn, List.map_rotate] at h2
  -- rotate back
  have h3 : 0 < (c.mirror.verts.map CV.pos).length := by
    have := h2.three_le hμ; rw [List.length_rotate] at this; omega
  have h4 := h2.rotate hμ (n * (c.mirror.verts.map CV.pos).length - n)
  rw [List.rotate_rotate] at h4
  have h5 : n + (n * (c.mirror.verts.map CV.pos).length - n) = n * (c.mirror.verts.map CV.pos).length := by
    have : n ≤ n * (c.mirror.verts.map CV.pos).length := Nat.le_mul_of_pos_right _ h3
    omega
  rw [h5, ← List.rotate_mod, Nat.mul_mod_left, List.rotate_zero] at h4
  exact h4

end RoundLean
