/-
The strip gadget: every cell is a translate of one of 8 shapes, with ratio at most 1.26323 (Lemma "strip" of the paper), and with a margin.
Also the general statement for images of such cells under `z ↦ β z^((q-1)/q)` far from the origin.
-/
import RoundLean.Gadgets.Data

open Metric Set

namespace RoundLean

/-- bounds of `√3` -/
theorem sqrt3_bounds : (1.7320508075 : ℝ) ≤ √3 ∧ √3 ≤ 1.7320508076 := by
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num
  · apply Real.sqrt_le_iff.2; norm_num

theorem inv_sqrt3 : 1 / √3 = √3 / 3 := by
  have h := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  field_simp
  linarith

theorem inv_two_sqrt3 : 1 / (2 * √3) = √3 / 6 := by
  have := inv_sqrt3
  rw [one_div, mul_inv, ← one_div √3, this]; ring

theorem close_of_forall₂ {s : ℝ} (hs : 0 ≤ s) {p : List (ℤ × ℤ)} {L : List ℂ}
    (h : List.Forall₂ (fun q z => ‖z - ipt q‖ ≤ s) p L) : Close s (p.map ipt) L := by
  have hl := h.length_eq
  refine ⟨by rw [List.length_map, hl], fun i => ?_⟩
  rcases Nat.eq_zero_or_pos L.length with h0 | h0
  · have h1 : p = [] := List.eq_nil_of_length_eq_zero (hl.trans h0)
    have h2 : L = [] := List.eq_nil_of_length_eq_zero h0
    subst h1 h2; simpa [poly, cg]
  · have hi : i % L.length < L.length := Nat.mod_lt _ h0
    have hi' : i % L.length < (p.map ipt).length := by rw [List.length_map, hl]; exact hi
    have e : poly (p.map ipt) i = (p.map ipt)[i % L.length] := by
      rw [← poly_mod]; simp only [List.length_map, hl]; exact poly_lt hi'
    rw [e, ← poly_mod L, poly_lt hi, List.getElem_map]
    exact (List.forall₂_iff_get.1 h).2 _ (by rw [hl]; exact hi) hi

theorem norm_le_two {z : ℂ} {s : ℝ} (h1 : |z.re| ≤ s / 2) (h2 : |z.im| ≤ s / 2) : ‖z‖ ≤ s :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

/-- the error of the integer shapes -/
theorem near_shape {z t : ℂ} {q : ℤ × ℤ} (h1 : -(1 / 10 ^ 9) ≤ z.re - t.re - q.1 / 10 ^ 9 ∧ z.re - t.re - q.1 / 10 ^ 9 ≤ 1 / 10 ^ 9)
    (h2 : -(1 / 10 ^ 9) ≤ z.im - t.im - q.2 / 10 ^ 9 ∧ z.im - t.im - q.2 / 10 ^ 9 ≤ 1 / 10 ^ 9) :
    ‖z - t - ipt q‖ ≤ 2 / 10 ^ 9 := by
  apply norm_le_two
  · simp only [Complex.sub_re, ipt]; exact (abs_le.2 h1).trans (by norm_num)
  · simp only [Complex.sub_im, ipt]; exact (abs_le.2 h2).trans (by norm_num)

/-- `c` is the translate by `t` of the shape `S`, up to an error of `2·10⁻⁹` at each vertex -/
def IsShape (S : Shape) (t : ℂ) (L : List ℂ) : Prop := Close (2 / 10 ^ 9) S.pts (L.map fun z => z - t)

/-- closes the numeric goals of the shapes -/
macro "shape_num" : tactic => `(tactic|
  (apply near_shape <;>
    (have hs := sqrt3_bounds; obtain ⟨hs1, hs2⟩ := hs; simp only [inv_sqrt3, inv_two_sqrt3]; push_cast;
      constructor <;> linarith)))

namespace SC

theorem shape_house (k : ℤ) : IsShape GD.house ⟨2 * k, 0⟩ (house k).poly := by
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts, GD.house, SV.pos, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_odd3 (k : ℤ) : IsShape GD.odd3 ⟨2 * k, 0⟩ (hex (2 * k + 3) 3).poly := by
  have h1 : (2 * k + 3) % 2 = 1 := by omega
  have h2 : ¬ (2 * k + 2) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_odd, GD.odd3, SV.pos, h1, h2, ite_true, ite_false, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_even3 (k : ℤ) : IsShape GD.even3 ⟨2 * k + 1, 0⟩ (hex (2 * k + 4) 3).poly := by
  have h1 : ¬ (2 * k + 4) % 2 = 1 := by omega
  have h2 : (2 * k + 3) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_even, GD.even3, SV.pos, h1, h2, ite_true, ite_false, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_odd4 {a : ℤ} (ha : a % 2 = 1) : IsShape GD.odd4 ⟨a - 3, 0⟩ (hex a 4).poly := by
  have h2 : ¬ (a - 1) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_high a le_rfl, GD.odd4, SV.pos, ha, h2, ite_true, ite_false, List.map, List.forall₂_cons, List.Forall₂.nil, and_true,
    Nat.reduceAdd, Nat.reduceEqDiff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_even4 {a : ℤ} (ha : ¬ a % 2 = 1) : IsShape GD.even4 ⟨a - 3, 0⟩ (hex a 4).poly := by
  have h2 : (a - 1) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_high a le_rfl, GD.even4, SV.pos, ha, h2, ite_true, ite_false, List.map, List.forall₂_cons, List.Forall₂.nil, and_true,
    Nat.reduceAdd, Nat.reduceEqDiff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_row5o {a : ℤ} (ha : a % 2 = 1) : IsShape GD.row5o ⟨a - 3, 0⟩ (hex a 5).poly := by
  have h2 : ¬ (a - 1) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_high a (show 3 ≤ 4 by norm_num), GD.row5o, SV.pos, ha, h2, ite_true, ite_false, List.map, List.forall₂_cons,
    List.Forall₂.nil, and_true, Nat.reduceAdd, Nat.reduceEqDiff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

theorem shape_row5e {a : ℤ} (ha : ¬ a % 2 = 1) : IsShape GD.row5e ⟨a - 3, 0⟩ (hex a 5).poly := by
  have h2 : (a - 1) % 2 = 1 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_high a (show 3 ≤ 4 by norm_num), GD.row5e, SV.pos, ha, h2, ite_true, ite_false, List.map, List.forall₂_cons,
    List.Forall₂.nil, and_true, Nat.reduceAdd, Nat.reduceEqDiff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

/-- from row 6 on the cells are regular hexagons -/
theorem shape_reg (a : ℤ) {j : ℕ} (hj : 5 ≤ j) :
    IsShape GD.reg ⟨a - (j + 1 : ℕ) / 2 - 3 / 2, (j + 1 : ℕ) * (√3 / 2)⟩ (hex a (j + 1)).poly := by
  have h1 : ¬ j = 3 := by omega
  have h2 : ¬ j = 4 := by omega
  have h3 : ¬ j + 1 = 3 := by omega
  have h4 : ¬ j + 1 = 4 := by omega
  apply close_of_forall₂ (by norm_num)
  simp only [poly, verts_high a (show 3 ≤ j by omega), GD.reg, SV.pos, h1, h2, h3, h4, ite_false, List.map, List.forall₂_cons,
    List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> shape_num

end SC

/-- the shapes of the strip gadget, and where they stand: the abscissa `x` of the translation `t` of `c` and the kind -/
inductive HasShape : SC → Shape → ℂ → Prop
  | house (k : ℤ) : HasShape (.house k) GD.house ⟨2 * k, 0⟩
  | odd3 (k : ℤ) : HasShape (.hex (2 * k + 3) 3) GD.odd3 ⟨2 * k, 0⟩
  | even3 (k : ℤ) : HasShape (.hex (2 * k + 4) 3) GD.even3 ⟨2 * k + 1, 0⟩
  | odd4 (a : ℤ) (ha : a % 2 = 1) : HasShape (.hex a 4) GD.odd4 ⟨a - 3, 0⟩
  | even4 (a : ℤ) (ha : ¬ a % 2 = 1) : HasShape (.hex a 4) GD.even4 ⟨a - 3, 0⟩
  | row5o (a : ℤ) (ha : a % 2 = 1) : HasShape (.hex a 5) GD.row5o ⟨a - 3, 0⟩
  | row5e (a : ℤ) (ha : ¬ a % 2 = 1) : HasShape (.hex a 5) GD.row5e ⟨a - 3, 0⟩
  | reg (a : ℤ) (j : ℕ) (hj : 5 ≤ j) : HasShape (.hex a (j + 1)) GD.reg ⟨a - (j + 1 : ℕ) / 2 - 3 / 2, (j + 1 : ℕ) * (√3 / 2)⟩

theorem HasShape.isShape {c : SC} {S : Shape} {t : ℂ} (h : HasShape c S t) : IsShape S t c.poly := by
  cases h with
  | house k => exact SC.shape_house k
  | odd3 k => exact SC.shape_odd3 k
  | even3 k => exact SC.shape_even3 k
  | odd4 a ha => exact SC.shape_odd4 ha
  | even4 a ha => exact SC.shape_even4 ha
  | row5o a ha => exact SC.shape_row5o ha
  | row5e a ha => exact SC.shape_row5e ha
  | reg a j hj => exact SC.shape_reg a hj

theorem SC.hasShape {c : SC} (hc : c.Valid) : ∃ S t, HasShape c S t := by
  rcases kinds hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, j, hj, rfl⟩
  · exact ⟨_, _, .house k⟩
  · exact ⟨_, _, .odd3 k⟩
  · exact ⟨_, _, .even3 k⟩
  · by_cases ha : a % 2 = 1
    · by_cases h3 : j = 3
      · subst h3; exact ⟨_, _, .odd4 a ha⟩
      by_cases h4 : j = 4
      · subst h4; exact ⟨_, _, .row5o a ha⟩
      · exact ⟨_, _, .reg a j (by omega)⟩
    · by_cases h3 : j = 3
      · subst h3; exact ⟨_, _, .even4 a ha⟩
      by_cases h4 : j = 4
      · subst h4; exact ⟨_, _, .row5e a ha⟩
      · exact ⟨_, _, .reg a j (by omega)⟩

/-! ### ratios and margins of the strip -/

theorem Margin.mono {μ γ γ' : ℝ} {L : List ℂ} (h : Margin μ γ L) (hγ : γ ≤ γ') : Margin μ γ' L :=
  fun M hM => ⟨(h M hM).1, (h M hM).2.trans hγ⟩

theorem Margin.of_translate {μ γ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ} {t : ℂ} (h : Margin μ γ (L.map fun z => z - t)) : Margin μ γ L := by
  have := h.affine hμ one_ne_zero t
  rw [List.map_map] at this
  have e : ((fun z => 1 * z + t) ∘ fun z => z - t) = (id : ℂ → ℂ) := by ext z; simp
  rwa [e, List.map_id] at this

/-- **Lemma "strip" of the paper**: the cells of the strip gadget are strictly convex, with ratio at most `1.26323` -/
theorem strip_ratio {c : SC} (hc : c.Valid) : StrictCCW c.poly ∧ aspect (cell c.poly) ≤ 126323 / 100000 := by
  obtain ⟨S, t, h⟩ := SC.hasShape hc
  have hS : S.ok 126323 100000 2 = true := by cases h <;> decide +kernel
  have := (Shape.margin hS (μ := 0) le_rfl h.isShape (by norm_num)).of_translate le_rfl
  have := this.self le_rfl
  exact ⟨this.1, this.2.trans (le_of_eq (by norm_num))⟩

/-! ### far cells -/

/-- integer check for the image of a shape under `z ↦ z^((q-1)/q)`, when the centre of its outer circle is at distance at least
`ρ` from the origin.  `κ/κ'` bounds `(ρ/(ρ-R))^(1/q)`, `E` is the bound of the distortion, `m/1000` the margin `μ`. -/
def Shape.far (q : ℕ) (κ κ' ρ E m g d s : ℤ) (S : Shape) : Bool :=
  S.ok g d s && decide (0 < q) && decide (0 < κ) && decide (0 < κ') && decide (0 ≤ m) && decide (0 ≤ S.R) && decide (S.R + 2 < ρ)
  && decide ((S.R + 2) * (S.R + 2) * κ ≤ 2 * q * κ' * E * (ρ - (S.R + 2)))
  && decide (ρ * κ' ^ q ≤ κ ^ q * (ρ - (S.R + 2)))
  && decide (1000 * (2 + E) + m * (S.R + 2 + E) ≤ 1000 * s)

theorem Shape.far_sound {q : ℕ} {κ κ' ρ E m g d s : ℤ} {S : Shape} (h : S.far q κ κ' ρ E m g d s = true) (hq2 : 2 ≤ q) {L : List ℂ} {t : ℂ}
    (hL : IsShape S t L) (hρ : (ρ : ℝ) / 10 ^ 9 ≤ ‖t + ipt S.o‖)
    (hre : ((S.R : ℝ) + 2) / 10 ^ 9 < (t + ipt S.o).re) {β : ℂ} (hβ : β ≠ 0) :
    Margin ((m : ℝ) / 1000) ((g : ℝ) / d) (L.map fun z => β * z ^ (((q : ℂ) - 1) / q)) := by
  unfold Shape.far at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hq⟩, hκ⟩, hκ'⟩, hm⟩, hR⟩, hRρ⟩, h1⟩, h2⟩, h3⟩ := h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq2' : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hκr : (0:ℝ) < κ := by exact_mod_cast hκ
  have hκr' : (0:ℝ) < κ' := by exact_mod_cast hκ'
  have hRr : (0:ℝ) ≤ S.R := by exact_mod_cast hR
  have hmr : (0:ℝ) ≤ m := by exact_mod_cast hm
  have hRρr : (S.R : ℝ) + 2 < ρ := by exact_mod_cast hRρ
  have h1r : ((S.R : ℝ) + 2) * (S.R + 2) * κ ≤ 2 * q * κ' * E * (ρ - (S.R + 2)) := by exact_mod_cast h1
  have h2r : (ρ : ℝ) * κ' ^ q ≤ κ ^ q * (ρ - (S.R + 2)) := by exact_mod_cast h2
  have h3r : (1000 : ℝ) * (2 + E) + m * (S.R + 2 + E) ≤ 1000 * s := by exact_mod_cast h3
  have he : (((1 - 1 / q : ℝ)) : ℂ) = ((q : ℂ) - 1) / q := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
    push_cast; field_simp
  rw [← he]
  refine Shape.margin_pow h0 (δ := 2 / 10 ^ 9) (η := (E : ℝ) / 10 ^ 9) (ρ₀ := (ρ : ℝ) / 10 ^ 9) (Rf := ((S.R : ℝ) + 2) / 10 ^ 9)
    (κ := (κ : ℝ) / κ') (q := q) (by positivity) hL ?_ hq (by ring) (by rw [← add_div]) (by gcongr) hρ ?_ (by positivity) ?_ ?_ ?_ hβ
  · have : (1:ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq2'
    linarith
  · intro z hz
    left
    rw [mem_closedBall, dist_eq_norm] at hz
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re] at h5
    linarith
  · rw [div_pow, ← sub_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) < 10 ^ 9 := by positivity
    nlinarith
  · rw [← sub_div]
    have h6 : (0:ℝ) < ρ - (S.R + 2) := by linarith
    have e : (1 - (1 - 1 / (q:ℝ))) / 2 * (((S.R : ℝ) + 2) / 10 ^ 9) ^ 2 * (κ / κ') / ((ρ - (S.R + 2)) / 10 ^ 9)
        = (((S.R : ℝ) + 2) * (S.R + 2) * κ) / (2 * q * κ' * (ρ - (S.R + 2))) / 10 ^ 9 := by field_simp; ring
    rw [e]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have e : (2:ℝ) / 10 ^ 9 + E / 10 ^ 9 + m / 1000 * (S.R / 10 ^ 9 + (2 / 10 ^ 9 + E / 10 ^ 9))
        = (1000 * (2 + E) + m * (S.R + 2 + E)) / 1000 / 10 ^ 9 := by ring
    rw [e]
    gcongr
    linarith

/-- the bounds of the distortion (in units of 10⁻⁹) at distance 12, for the shapes of the strip -/
theorem HasShape.far_ok {c : SC} {S : Shape} {t : ℂ} (h : HasShape c S t) :
    (∃ E s, S.far 10 10113 10000 12000000000 E 0 128037 100000 s = true) ∧
    ∃ E s, S.far 10 10113 10000 12000000000 E 1 12885 10000 s = true := by
  cases h with
  | house k => exact ⟨⟨7515182, 7515184, by decide +kernel⟩, ⟨7515182, 8785927, by decide +kernel⟩⟩
  | odd3 k => exact ⟨⟨2317129, 2317131, by decide +kernel⟩, ⟨2317129, 3038440, by decide +kernel⟩⟩
  | even3 k => exact ⟨⟨1207861, 1207863, by decide +kernel⟩, ⟨1207861, 1732656, by decide +kernel⟩⟩
  | odd4 a ha => exact ⟨⟨1774351, 1774353, by decide +kernel⟩, ⟨1774351, 2407731, by decide +kernel⟩⟩
  | even4 a ha => exact ⟨⟨1774351, 1774353, by decide +kernel⟩, ⟨1774351, 2407731, by decide +kernel⟩⟩
  | row5o a ha => exact ⟨⟨1819424, 1819426, by decide +kernel⟩, ⟨1819424, 2460603, by decide +kernel⟩⟩
  | row5e a ha => exact ⟨⟨1740310, 1740312, by decide +kernel⟩, ⟨1740310, 2367731, by decide +kernel⟩⟩
  | reg a j hj => exact ⟨⟨1475578, 1475580, by decide +kernel⟩, ⟨1475578, 2054406, by decide +kernel⟩⟩

/-- the strip gadget has the margin `μ = 1/1000` with the ratio `1.2885` -/
theorem strip_margin {c : SC} (hc : c.Valid) : Margin (1 / 1000) (12885 / 10000) c.poly := by
  obtain ⟨S, t, h⟩ := SC.hasShape hc
  obtain ⟨E, s, h2⟩ := h.far_ok.2
  unfold Shape.far at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, _⟩, hκ⟩, hκ'⟩, _⟩, hR⟩, hRρ⟩, h1⟩, _⟩, h3⟩ := h2
  have hE : 0 ≤ E := by
    by_contra hneg
    push Not at hneg
    have : (S.R + 2) * (S.R + 2) * 10113 ≤ 2 * (10:ℕ) * 10000 * E * (12000000000 - (S.R + 2)) := h1
    have h5 : 0 ≤ (S.R + 2) * (S.R + 2) * 10113 := by positivity
    have h6 : 2 * ((10:ℕ):ℤ) * 10000 * E * (12000000000 - (S.R + 2)) < 0 := by
      apply mul_neg_of_neg_of_pos <;> [skip; linarith]
      push_cast; linarith
    linarith
  have hEr : (0:ℝ) ≤ E := by exact_mod_cast hE
  have h3r : (1000 : ℝ) * (2 + E) + 1 * (S.R + 2 + E) ≤ 1000 * s := by exact_mod_cast h3
  have := (Shape.margin h0 (μ := 1 / 1000) (by norm_num) h.isShape (by
    rw [← add_div, div_mul_div_comm, one_mul, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)).of_translate (by norm_num)
  exact this.mono (by norm_num)

end RoundLean
