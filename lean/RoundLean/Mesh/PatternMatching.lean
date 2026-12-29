/-
The patterns of the wedge and the cone: different names are different positions; the cells with tabulated vertices are near the
corner; an edge that is not on the boundary has an end point off the walls; the cells of the cone in the flat sectors.
-/
import RoundLean.Mesh.WedgePattern

open Metric Set

namespace RoundLean

/-! ### different names are different positions: the wedge -/

/-- the vertex has its flat position in the strip along wall 1 -/
def CV.One : CV → Prop
  | tip => False
  | foot s _ => s = .one
  | ridge s _ => s = .one
  | eaveL s _ => s = .one
  | eaveR s _ => s = .one
  | up a _ => 5 ≤ a
  | dn a _ => 5 ≤ a

theorem CV.One.flat_eq {v : CV} (h : v.One) : v ≠ .tip ∧ v.flat = v.strip := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact h.elim
  · obtain rfl : s = .one := h; exact ⟨by simp, rfl⟩
  · obtain rfl : s = .one := h; exact ⟨by simp, rfl⟩
  · obtain rfl : s = .one := h; exact ⟨by simp, rfl⟩
  · obtain rfl : s = .one := h; exact ⟨by simp, rfl⟩
  · exact ⟨by simp, flat_up h⟩
  · exact ⟨by simp, flat_dn h⟩

theorem CV.one_or {v : CV} (hv : v.Ok) (ht : ¬ v.Tabulated) : v.One ∨ v.mirror.One := by
  rcases v with _ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨_ | _, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact absurd (Or.inl rfl) ht
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · by_cases h : 5 ≤ a
    · exact Or.inl h
    · by_cases h' : 5 ≤ b
      · exact Or.inr h'
      · exact absurd (tab_small hv.1 hv.2 (by omega) (by omega)).1 ht
  · by_cases h : 5 ≤ a
    · exact Or.inl h
    · by_cases h' : 5 ≤ b
      · exact Or.inr h'
      · exact absurd (tab_small hv.1 hv.2 (by omega) (by omega)).2 ht

theorem CV.ok_mirror {v : CV} (hv : v.Ok) : v.mirror.Ok := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> first | trivial | exact ⟨hv.2, hv.1⟩

theorem CV.one_inj {v w : CV} (hv : v.One) (hw : w.One) (hv' : v.Ok) (hw' : w.Ok) (h : v.flat = w.flat) : v = w := by
  rw [hv.flat_eq.2, hw.flat_eq.2, strip_eq hv.flat_eq.1, strip_eq hw.flat_eq.1] at h
  have ok : ∀ v : CV, v.Ok → v.toSV.Ok := by
    intro v hv
    rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> first | trivial | exact hv.2
  have h1 := SV.pos_inj (ok v hv') (ok w hw') (add_left_cancel h)
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases w with _ | ⟨s', k'⟩ | ⟨s', k'⟩ | ⟨s', k'⟩ | ⟨s', k'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
    simp only [One, toSV, SV.foot.injEq, SV.ridge.injEq, SV.eaveL.injEq, SV.eaveR.injEq, SV.up.injEq, SV.dn.injEq,
      Nat.cast_inj, reduceCtorEq] at h1 hv hw <;>
    first
    | (subst hv; subst hw; rw [h1]; done)
    | (rw [h1.1, h1.2]; done)

/-- a vertex of the first rows along wall 1 that is not tabulated is far from wall 2 -/
theorem CV.sep {v : CV} (hv : v.Ok) (ht : ¬ v.Tabulated) (h1 : v.One) (h2 : ¬ v.mirror.One) :
    v.strip.im < 4 ∧ 4 < (mir120 v.strip).im := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have e1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  have e2 : (3 / 2 : ℂ).im = 0 := by norm_num
  have fin : ∀ x y : ℝ, 5.9 ≤ 3 / 2 + x → 0 ≤ y → y < 4 → ((3 / 2 : ℂ) + ⟨x, y⟩).im < 4 ∧ 4 < (mir120 ((3 / 2 : ℂ) + ⟨x, y⟩)).im := by
    intro x y hx hy hy'
    rw [mir120_im]; simp only [Complex.add_re, Complex.add_im, e1, e2]
    constructor
    · linarith
    · nlinarith
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact h1.elim
  · obtain rfl : s = .one := h1
    have hk : 3 ≤ k := by
      by_contra hcon; apply ht; have : k < 3 := by omega
      interval_cases k <;> exact Or.inr (by decide +kernel)
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    exact fin _ _ (by push_cast; linarith) le_rfl (by norm_num)
  · obtain rfl : s = .one := h1
    have hk : 3 ≤ k := by
      by_contra hcon; apply ht; have : k < 3 := by omega
      interval_cases k <;> exact Or.inr (by decide +kernel)
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
  · obtain rfl : s = .one := h1
    have hk : 3 ≤ k := by
      by_contra hcon; apply ht; have : k < 3 := by omega
      interval_cases k <;> exact Or.inr (by decide +kernel)
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
  · obtain rfl : s = .one := h1
    have hk : 2 ≤ k := by
      by_contra hcon; apply ht; have : k < 2 := by omega
      interval_cases k <;> exact Or.inr (by decide +kernel)
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
  · have ha : 5 ≤ a := h1
    have hb : ¬ 5 ≤ b := h2
    have hb3 : 3 ≤ b := hv.2
    have ha8 : 8 ≤ a := by
      by_contra hcon; apply ht
      have h3 : a < 8 := by omega
      have h4 : b < 5 := by omega
      interval_cases a <;> interval_cases b <;> exact Or.inr (by decide +kernel)
    have ha' : (8:ℝ) ≤ a := by exact_mod_cast ha8
    have h4 : b = 3 ∨ b = 4 := by omega
    rcases h4 with rfl | rfl
    · simp only [CV.strip, SV.pos, ite_true]
      split_ifs <;> exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
    · simp only [CV.strip, SV.pos, ite_true, show ¬ (4:ℕ) = 3 by norm_num, ite_false]
      split_ifs <;> exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
  · have ha : 5 ≤ a := h1
    have hb : ¬ 5 ≤ b := h2
    have hb3 : 3 ≤ b := hv.2
    have ha8 : 8 ≤ a := by
      by_contra hcon; apply ht
      have h3 : a < 8 := by omega
      have h4 : b < 5 := by omega
      interval_cases a <;> interval_cases b <;> exact Or.inr (by decide +kernel)
    have ha' : (8:ℝ) ≤ a := by exact_mod_cast ha8
    have h4 : b = 3 ∨ b = 4 := by omega
    rcases h4 with rfl | rfl
    · simp only [CV.strip, SV.pos, ite_true]
      split_ifs <;> exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)
    · simp only [CV.strip, SV.pos, ite_true, show ¬ (4:ℕ) = 3 by norm_num, ite_false]
      split_ifs <;> exact fin _ _ (by push_cast; linarith) (by norm_num) (by norm_num)

/-- **the wedge**: different names without a place in the table are different flat positions -/
theorem CV.flat_inj {v w : CV} (hv : v.Ok) (hw : w.Ok) (htv : ¬ v.Tabulated) (htw : ¬ w.Tabulated) (h : v.flat = w.flat) : v = w := by
  have htv' : ¬ v.mirror.Tabulated := by rwa [tabulated_mirror]
  have htw' : ¬ w.mirror.Tabulated := by rwa [tabulated_mirror]
  have hm : v.mirror.flat = w.mirror.flat := by rw [flat_mirror hv htv, flat_mirror hw htw, h]
  -- one vertex only along wall 1, the other one only along wall 2
  have key : ∀ {v w : CV}, v.Ok → w.Ok → ¬ v.Tabulated → ¬ w.Tabulated → v.flat = w.flat → v.One → ¬ v.mirror.One → ¬ w.One → False := by
    intro v w hv hw htv htw h h1 h2 h3
    have h4 := (one_or hw htw).resolve_left h3
    have s1 := (sep hv htv h1 h2).2
    have s2 := (sep (ok_mirror hw) (by rwa [tabulated_mirror]) h4 (by rwa [mirror_mirror])).1
    rw [← h4.flat_eq.2, flat_mirror hw htw, ← h, h1.flat_eq.2] at s2
    linarith
  by_cases h1 : v.One
  · by_cases h2 : w.One
    · exact one_inj h1 h2 hv hw h
    · by_cases h3 : v.mirror.One
      · have := one_inj h3 ((one_or hw htw).resolve_left h2) (ok_mirror hv) (ok_mirror hw) hm
        rw [← v.mirror_mirror, this, mirror_mirror]
      · exact (key hv hw htv htw h h1 h3 h2).elim
  · have h1' := (one_or hv htv).resolve_left h1
    by_cases h2 : w.mirror.One
    · have := one_inj h1' h2 (ok_mirror hv) (ok_mirror hw) hm
      rw [← v.mirror_mirror, this, mirror_mirror]
    · exact (key hw hv htw htv h.symm ((one_or hw htw).resolve_right h2) h2 h1).elim

/-! ### cells with tabulated vertices are near the corner -/

def CV.tabB (v : CV) : Bool := decide (v = .tip) || v.tab.isSome || v.mirror.tab.isSome

theorem CV.tabB_iff (v : CV) : v.tabB = true ↔ v.Tabulated := by
  unfold tabB Tabulated
  simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none]
  tauto

/-- a finite list of names that contains all vertices of the cells with a tabulated vertex -/
def CV.nearB (v : CV) : Bool := v.tabB || match v with
  | tip => true
  | foot _ k => decide (k ≤ 3)
  | ridge _ k => decide (k ≤ 3)
  | eaveL _ k => decide (k ≤ 2)
  | eaveR _ k => decide (k ≤ 2)
  | up a b => decide (a ≤ 8 ∧ b ≤ 8 ∧ 3 * (a * a + b * b) + 3 * a + 1 ≤ 192 + 3 * a * b)
  | dn a b => decide (a ≤ 8 ∧ b ≤ 8 ∧ 3 * (a * a + b * b) + 3 * b + 1 ≤ 192 + 3 * a * b)

theorem near_hex : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, 3 ≤ a → 3 ≤ b → (CC.C a b).verts.any CV.tabB = true →
    (CC.C a b).verts.all CV.nearB = true := by decide +kernel
theorem near_house : ∀ k ∈ List.range 3, (CC.H .one k).verts.all CV.nearB = true ∧ (CC.H .two k).verts.all CV.nearB = true := by
  decide +kernel

theorem mirror_verts_mem {c : CC} (hc : c.Valid) {v : CV} : v ∈ c.mirror.verts ↔ v.mirror ∈ c.verts := by
  rw [(CC.verts_mirror hc).2.mem_iff, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [CV.mirror_mirror]
  · intro h; exact ⟨_, h, CV.mirror_mirror v⟩

theorem near_of_tab {c : CC} (hc : c.Valid) (ht : ∃ v ∈ c.verts, v.Tabulated) : ∀ v ∈ c.verts, v.nearB = true := by
  obtain ⟨w, hw, hwt⟩ := ht
  rcases c with s | _ | ⟨_ | _, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · have : CC.K.verts.all CV.nearB = true := by decide +kernel
    exact List.all_eq_true.1 this
  · by_cases hk : 3 ≤ k
    · exact absurd hwt ((house_far hk).1 w hw).not_tab
    · exact List.all_eq_true.1 (near_house k (List.mem_range.2 (by omega))).1
  · by_cases hk : 3 ≤ k
    · have h1 : w.mirror ∈ (CC.H .one k).verts := (mirror_verts_mem (c := .H .one k) trivial).1 hw
      have h2 := ((house_far hk).1 _ h1).not_tab
      rw [CV.tabulated_mirror] at h2; exact absurd hwt h2
    · exact List.all_eq_true.1 (near_house k (List.mem_range.2 (by omega))).2
  · obtain ⟨ha, hb⟩ := hc
    by_cases ha9 : 9 ≤ a
    · exact absurd hwt ((hex_far ha9 hb).1 w hw).not_tab
    by_cases hb9 : 9 ≤ b
    · have h1 : w.mirror ∈ (CC.C b a).verts := (mirror_verts_mem (c := .C b a) ⟨hb, ha⟩).1 hw
      have h2 := ((hex_far hb9 ha).1 _ h1).not_tab
      rw [CV.tabulated_mirror] at h2; exact absurd hwt h2
    · refine List.all_eq_true.1 (near_hex a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) ha hb ?_)
      exact List.any_eq_true.2 ⟨w, hw, w.tabB_iff.2 hwt⟩

theorem norm_le_eight {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ 64) : ‖z‖ ≤ 8 := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 8) two_ne_zero).1
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith

/-- the flat positions of the vertices of the cells with a tabulated vertex -/
theorem wedge_tab {c : CC} (hc : c.Valid) (ht : ∃ v ∈ c.verts, v.Tabulated) : ∀ v ∈ c.verts, ¬ v.Tabulated → ‖v.flat‖ ≤ 8 := by
  have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have e1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  have e2 : (3 / 2 : ℂ).im = 0 := by norm_num
  have fin : ∀ x y : ℝ, 0 ≤ 3 / 2 + x → 3 / 2 + x ≤ 15 / 2 → 0 ≤ y → y ≤ 2.7 ∨ (y ≤ 4 ∧ 3 / 2 + x ≤ 6.9) → ‖(3 / 2 : ℂ) + ⟨x, y⟩‖ ≤ 8 := by
    intro x y h1 h2 h3 h4
    apply norm_le_eight
    simp only [Complex.add_re, Complex.add_im, e1, e2, zero_add]
    rcases h4 with h4 | ⟨h4, h5⟩ <;> nlinarith
  have key : ∀ v : CV, v.Ok → ¬ v.Tabulated → v.One → v.nearB = true → ‖v.flat‖ ≤ 8 := by
    intro v hok hnt h1 hn
    have hnt' : v.tabB = false := by
      rw [Bool.eq_false_iff]; exact fun h => hnt (v.tabB_iff.1 h)
    unfold CV.nearB at hn
    rw [hnt', Bool.false_or] at hn
    rw [h1.flat_eq.2]
    rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact h1.elim
    all_goals simp only [decide_eq_true_eq] at hn
    · have hk : (k:ℝ) ≤ 3 := by exact_mod_cast hn
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) le_rfl (Or.inl (by norm_num))
    · have hk : (k:ℝ) ≤ 3 := by exact_mod_cast hn
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (Or.inl (by norm_num))
    · have hk : (k:ℝ) ≤ 2 := by exact_mod_cast hn
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (Or.inl (by norm_num))
    · have hk : (k:ℝ) ≤ 2 := by exact_mod_cast hn
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (Or.inl (by norm_num))
    · obtain ⟨ha8, hb8, hq⟩ := hn
      have ha : 5 ≤ a := h1
      have ha' : (a:ℝ) ≤ 8 := by exact_mod_cast ha8
      have ha5 : (5:ℝ) ≤ a := by exact_mod_cast ha
      by_cases hb : 5 ≤ b
      · rw [strip_regular_up a b hb]
        apply norm_le_eight
        have hq' : (3:ℝ) * (a * a + b * b) + 3 * a + 1 ≤ 192 + 3 * a * b := by exact_mod_cast hq
        rw [inv_two_sqrt3]
        have e : (a + b * omega + ⟨1 / 2, √3 / 6⟩ : ℂ).re ^ 2 + (a + b * omega + ⟨1 / 2, √3 / 6⟩ : ℂ).im ^ 2
            = a * a - a * b + b * b + a + 1 / 3 := by
          simp [omega]; linear_combination ((b:ℝ) ^ 2 / 4 + b / 6 + 1 / 36) * h3
        rw [e]; linarith
      · have h4 : b = 3 ∨ b = 4 := by have := hok.2; omega
        rcases h4 with rfl | rfl
        · simp only [CV.strip, SV.pos, ite_true]
          split_ifs <;> exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (Or.inl (by norm_num))
        · simp only [CV.strip, SV.pos, ite_true, show ¬ (4:ℕ) = 3 by norm_num, ite_false]
          split_ifs <;> exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
            (Or.inr ⟨by norm_num, by push_cast; linarith⟩)
    · obtain ⟨ha8, hb8, hq⟩ := hn
      have ha : 5 ≤ a := h1
      have ha' : (a:ℝ) ≤ 8 := by exact_mod_cast ha8
      have ha5 : (5:ℝ) ≤ a := by exact_mod_cast ha
      by_cases hb : 5 ≤ b
      · rw [strip_regular_dn a b hb]
        apply norm_le_eight
        have hq' : (3:ℝ) * (a * a + b * b) + 3 * b + 1 ≤ 192 + 3 * a * b := by exact_mod_cast hq
        rw [inv_sqrt3]
        have e : (a + b * omega + ⟨0, √3 / 3⟩ : ℂ).re ^ 2 + (a + b * omega + ⟨0, √3 / 3⟩ : ℂ).im ^ 2
            = a * a - a * b + b * b + b + 1 / 3 := by
          simp [omega]; linear_combination ((b:ℝ) ^ 2 / 4 + b / 3 + 1 / 9) * h3
        rw [e]; linarith
      · have h4 : b = 3 ∨ b = 4 := by have := hok.2; omega
        rcases h4 with rfl | rfl
        · simp only [CV.strip, SV.pos, ite_true]
          split_ifs <;> exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
            (Or.inr ⟨by norm_num, by push_cast; linarith⟩)
        · simp only [CV.strip, SV.pos, ite_true, show ¬ (4:ℕ) = 3 by norm_num, ite_false]
          split_ifs <;> exact fin _ _ (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
            (Or.inr ⟨by norm_num, by push_cast; linarith⟩)
  intro v hv hnt
  have hok := verts_ok hc v hv
  rcases CV.one_or hok hnt with h1 | h1
  · exact key v hok hnt h1 (near_of_tab hc ht v hv)
  · have hnt' : ¬ v.mirror.Tabulated := by rwa [CV.tabulated_mirror]
    have hc' := (CC.verts_mirror hc).1
    obtain ⟨w, hw, hwt⟩ := ht
    have h2 := near_of_tab hc' ⟨w.mirror, (mirror_verts_mem hc).2 (by rwa [CV.mirror_mirror]), by rwa [CV.tabulated_mirror]⟩
      v.mirror ((mirror_verts_mem hc).2 (by rwa [CV.mirror_mirror]))
    have h3 := key v.mirror (CV.ok_mirror hok) hnt' h1 h2
    rwa [CV.flat_mirror hok hnt, norm_mir120] at h3

/-! ### edges that are not on the boundary -/

/-- the vertex is on a wall -/
def CV.OnWall : CV → Prop
  | tip => True
  | foot _ _ => True
  | _ => False

/-- **an edge of a cell of the wedge that is not a boundary edge has an end point off the walls** -/
theorem CC.off_wall {c : CC} (hc : c.Valid) {u w : CV} (h : (u, w) ∈ cyc c.verts) (hb : ¬ CC.Bdry u w) : ¬ u.OnWall ∨ ¬ w.OnWall := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hw⟩ := hcon
  apply hb
  rcases kinds hc with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hu.elim | exact hw.elim | skip
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simp [verts, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hu.elim | exact hw.elim | skip
    exact Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl⟩))
  · simp [verts_H2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hu.elim | exact hw.elim | skip
    exact Or.inl ⟨k, rfl, rfl⟩
  · simp [verts_33, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim
  · simp [verts_odd1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim
  · simp [verts_even1, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim
  · simp [verts_odd2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim
  · simp [verts_even2, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim
  · simp [verts_six ha hb, cyc] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hu.elim

/-! ### different names are different positions: the cone -/

theorem NV.flat_eq (v : NV) : ∃ a b : ℕ, (v = .up v.sector a b ∧ v.flat = ⟨a + b / 2 + 1 / 2, (3 * b + 1) * (√3 / 6)⟩) ∨
    (v = .dn v.sector a b ∧ v.flat = ⟨a + b / 2 + 1, (3 * b + 2) * (√3 / 6)⟩) := by
  rcases v with ⟨s, a, b⟩ | ⟨s, a, b⟩
  · refine ⟨a, b, Or.inl ⟨rfl, ?_⟩⟩
    rw [NV.flat, inv_two_sqrt3]; apply Complex.ext <;> simp [zeta] <;> ring
  · refine ⟨a, b, Or.inr ⟨rfl, ?_⟩⟩
    rw [NV.flat, inv_sqrt3]; apply Complex.ext <;> simp [zeta] <;> ring

theorem NV.flat_inj {v w : NV} (hs : v.sector = w.sector) (h : v.flat = w.flat) : v = w := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hs0 : √3 / 6 ≠ 0 := by linarith
  have him : ∀ m n : ℕ, (m:ℝ) * (√3 / 6) = n * (√3 / 6) → m = n := fun m n e => by exact_mod_cast mul_right_cancel₀ hs0 e
  obtain ⟨a, b, hv⟩ := v.flat_eq
  obtain ⟨a', b', hw⟩ := w.flat_eq
  rcases hv with ⟨hv, hv'⟩ | ⟨hv, hv'⟩ <;> rcases hw with ⟨hw, hw'⟩ | ⟨hw, hw'⟩ <;> rw [hv', hw'] at h <;>
    have h1 := congrArg Complex.re h <;> have h2 := congrArg Complex.im h <;> simp only at h1 h2
  · have h3 := him (3 * b + 1) (3 * b' + 1) (by push_cast; exact h2)
    obtain rfl : b = b' := by omega
    have h4 : (a:ℝ) = a' := by linarith
    obtain rfl : a = a' := by exact_mod_cast h4
    rw [hv, hw, hs]
  · have h3 := him (3 * b + 1) (3 * b' + 2) (by push_cast; exact h2); omega
  · have h3 := him (3 * b + 2) (3 * b' + 1) (by push_cast; exact h2); omega
  · have h3 := him (3 * b + 2) (3 * b' + 2) (by push_cast; exact h2)
    obtain rfl : b = b' := by omega
    have h4 : (a:ℝ) = a' := by linarith
    obtain rfl : a = a' := by exact_mod_cast h4
    rw [hv, hw, hs]

/-- the vertices are strictly inside their sectors -/
theorem NV.arg_flat (v : NV) : 0 < v.flat.re ∧ 0 < v.flat.arg ∧ v.flat.arg < Real.pi / 3 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hpi := Real.pi_pos
  obtain ⟨a, b, hv⟩ := v.flat_eq
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have h : 0 < v.flat.re ∧ 0 < v.flat.im ∧ v.flat.im < √3 * v.flat.re := by
    rcases hv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> first | positivity | nlinarith
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : v.flat ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hn : 0 < ‖v.flat‖ := norm_pos_iff.2 h0
  have a1 : 0 < v.flat.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h2.le) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  refine ⟨h1, a1, ?_⟩
  by_contra hcon
  push Not at hcon
  have h4 : Real.sin (Real.pi / 3 - v.flat.arg) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [a2.2])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, Complex.cos_arg h0, Complex.sin_arg] at h4
  have h5 : √3 / 2 * (v.flat.re / ‖v.flat‖) - 1 / 2 * (v.flat.im / ‖v.flat‖) = (√3 * v.flat.re - v.flat.im) / 2 / ‖v.flat‖ := by ring
  rw [h5] at h4
  have : 0 < (√3 * v.flat.re - v.flat.im) / 2 / ‖v.flat‖ := div_pos (by linarith) hn
  linarith

/-- **the cone**: different names are different positions -/
theorem NV.pos_inj {v w : NV} (h : v.pos = w.pos) : v = w := by
  have hpi := Real.pi_pos
  obtain ⟨v1, v2, v3⟩ := v.arg_flat
  obtain ⟨w1, w2, w3⟩ := w.arg_flat
  have hv0 : v.flat ≠ 0 := by intro h0; rw [h0] at v1; simp at v1
  have hw0 : w.flat ≠ 0 := by intro h0; rw [h0] at w1; simp at w1
  unfold NV.pos e7 at h
  rw [Complex.cpow_def_of_ne_zero hv0, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have r7 : (6 / 7 : ℂ) = ((6 / 7 : ℝ) : ℂ) := by push_cast; ring
  rw [r7] at hn
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp [Complex.log_im, Complex.log_re, -ZMod.natCast_val] at hre him
  have s1 : v.sector.val < 7 := ZMod.val_lt _
  have s2 : w.sector.val < 7 := ZMod.val_lt _
  -- the sectors agree
  have key : ((v.sector.val : ℤ) - w.sector.val - 7 * n : ℤ) = 0 := by
    have h1 : 2 * Real.pi * ((v.sector.val : ℝ) - w.sector.val - 7 * n) = 6 * (w.flat.arg - v.flat.arg) := by
      linear_combination 7 * him
    have h2 : ((v.sector.val : ℝ) - w.sector.val - 7 * n) < 1 := by nlinarith
    have h3 : -1 < ((v.sector.val : ℝ) - w.sector.val - 7 * n) := by nlinarith
    have h4 : ((v.sector.val : ℤ) - w.sector.val - 7 * n : ℤ) < 1 := by exact_mod_cast h2
    have h5 : -1 < ((v.sector.val : ℤ) - w.sector.val - 7 * n : ℤ) := by exact_mod_cast h3
    omega
  obtain rfl : n = 0 := by omega
  have hs : v.sector = w.sector := ZMod.val_injective 7 (by omega)
  refine NV.flat_inj hs ?_
  rw [hs] at him
  have harg : v.flat.arg = w.flat.arg := by simpa using him
  refine Complex.ext_norm_arg ?_ harg
  have hl : Real.log ‖v.flat‖ = Real.log ‖w.flat‖ := by simpa using hre
  exact Real.log_injOn_pos (norm_pos_iff.2 hv0) (norm_pos_iff.2 hw0) hl

/-! ### the cells of the cone in the flat sectors -/

/-- passing to the next sector -/
theorem fan_rot (s : ZMod 7) {p : ℂ} (h : ∀ z ∈ hexAt p, 0 < z.re) :
    (hexAt p).map (fun z => e7 s * z ^ (6 / 7 : ℂ)) ~r (hexAt (zeta * p)).map fun z => e7 (s - 1) * z ^ (6 / 7 : ℂ) := by
  have h1 := (hexAt_zeta p 0).map fun z => e7 (s - 1) * z ^ (6 / 7 : ℂ)
  rw [List.map_map, add_zero] at h1
  convert h1 using 1
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp, add_zero]
  rw [pow_zeta (h z hz), ← mul_assoc, mul_comm (e7 (s - 1)), ← e7_succ, sub_add_cancel]

theorem hexAt_re {p z : ℂ} (hz : z ∈ hexAt p) : p.re - 1 / 2 ≤ z.re ∧ z.re ≤ p.re + 1 / 2 := by
  have := abs_le.1 (hexAt_im hz).2.2
  constructor <;> linarith [this.1, this.2]

theorem lattice_re (u v : ℤ) : (u + v * zeta : ℂ).re = u + v / 2 := by simp [zeta]; ring

/-- the cells of the cone are the images of the regular hexagons -/
theorem cone_hex (s : ZMod 7) {u v : ℤ} (h : ∀ z ∈ hexAt (u + v * zeta), 0 < z.re) :
    ∃ c : NC, c.Valid ∧ c ≠ .apex ∧ ((hexAt (u + v * zeta)).map fun z => e7 s * z ^ (6 / 7 : ℂ)) ~r c.poly := by
  have base : ∀ (s : ZMod 7) (a b : ℤ), 1 ≤ a → 0 ≤ b →
      ∃ c : NC, c.Valid ∧ c ≠ .apex ∧ ((hexAt (a + b * zeta)).map fun z => e7 s * z ^ (6 / 7 : ℂ)) ~r c.poly := by
    intro s a b ha hb
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = ((m + 1 : ℕ) : ℤ) := ⟨a.toNat - 1, by omega⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    refine ⟨.pt s (m + 1) n, Nat.le_add_left _ _, by simp, ?_⟩
    rw [cone_poly]; push_cast; exact List.IsRotated.refl _
  have hq : 1 / 2 < (u + v / 2 : ℝ) := by
    have h1 := h ((u + v * zeta) + ⟨-1 / 2, √3 / 6⟩) (by simp [hexAt])
    rw [Complex.add_re, lattice_re] at h1; simp only at h1; linarith
  have hq' : 1 < 2 * u + v := by
    have : (1:ℝ) < 2 * u + v := by linarith
    exact_mod_cast this
  have pos : ∀ a b : ℤ, 1 < 2 * a + b → ∀ z ∈ hexAt (a + b * zeta), 0 < z.re := by
    intro a b hab z hz
    have h1 := (hexAt_re hz).1
    rw [lattice_re] at h1
    have : (2:ℝ) ≤ 2 * a + b := by exact_mod_cast (show 2 ≤ 2 * a + b by omega)
    linarith
  rcases le_or_gt 0 v with hv | hv
  · rcases le_or_gt 1 u with hu | hu
    · exact base s u v hu hv
    · -- the angle is between 60° and 90°
      obtain ⟨c, hc, hc', hr⟩ := base (s + 1) (u + v) (-u) (by omega) (by omega)
      refine ⟨c, hc, hc', List.IsRotated.trans ?_ hr⟩
      have h1 := fan_rot (s + 1) (pos (u + v) (-u) (by omega))
      rw [add_sub_cancel_right] at h1
      have e : zeta * (((u + v : ℤ) : ℂ) + ((-u : ℤ) : ℂ) * zeta) = u + v * zeta := by
        push_cast; linear_combination (-u : ℂ) * zeta_sq
      rw [e] at h1; exact h1.symm
  · have h1 := fan_rot s h
    have e : zeta * (u + v * zeta) = ((-v : ℤ) : ℂ) + ((u + v : ℤ) : ℂ) * zeta := by
      push_cast; linear_combination (v : ℂ) * zeta_sq
    rw [e] at h1
    rcases le_or_gt 0 (u + v) with huv | huv
    · obtain ⟨c, hc, hc', hr⟩ := base (s - 1) (-v) (u + v) (by omega) huv
      exact ⟨c, hc, hc', h1.trans hr⟩
    · have h2 := fan_rot (s - 1) (pos (-v) (u + v) (by omega))
      have e : zeta * (((-v : ℤ) : ℂ) + ((u + v : ℤ) : ℂ) * zeta) = ((-(u + v) : ℤ) : ℂ) + ((u : ℤ) : ℂ) * zeta := by
        push_cast; linear_combination ((u : ℂ) + v) * zeta_sq
      rw [e] at h2
      obtain ⟨c, hc, hc', hr⟩ := base (s - 1 - 1) (-(u + v)) u (by omega) (by omega)
      exact ⟨c, hc, hc', (h1.trans h2).trans hr⟩

theorem cone_all {c : NC} (hc : c.Valid) (h : c ≠ .apex) : ∃ (s : ZMod 7) (u v : ℤ), 1 ≤ u ∧ 0 ≤ v ∧
    (∀ z ∈ hexAt (u + v * zeta), 0 < z.re) ∧ c.poly = (hexAt (u + v * zeta)).map fun z => e7 s * z ^ (6 / 7 : ℂ) := by
  rcases c with _ | ⟨s, a, b⟩
  · exact absurd rfl h
  · obtain ⟨a, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by have : 1 ≤ a := hc; omega⟩
    refine ⟨s, (a + 1 : ℕ), b, by omega, by omega, ?_, by rw [cone_poly]; push_cast; rfl⟩
    intro z hz
    have h1 := (hexAt_re hz).1
    rw [lattice_re] at h1
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
    push_cast at h1; linarith

end RoundLean
