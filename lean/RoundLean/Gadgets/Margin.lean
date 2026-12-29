/-
A uniform margin for all cells of the three gadgets (Corollary "uniform margin" (Section 4.5) of the paper).
-/
import RoundLean.Gadgets.CornerFeet
import RoundLean.Gadgets.Cone

open Metric Set

namespace RoundLean

/-- the cells of the three gadgets, and the regular cells, as lists of vertices -/
inductive IsGadgetCell : List ℂ → Prop
  | strip (c : SC) (hc : c.Valid) : IsGadgetCell c.poly
  | corner (c : CC) (hc : c.Valid) : IsGadgetCell c.poly
  | cone (c : NC) (hc : c.Valid) : IsGadgetCell c.poly
  | regular (p : ℂ) : IsGadgetCell (hexAt p)

theorem regular_margin (p : ℂ) : Margin (1 / 1000) (12885 / 10000) (hexAt p) :=
  (margin_of_close (S := GD.reg) (γ := 115471) (s := 2) (ε := 2 / 10 ^ 9) (by norm_num) (hexAt_shape p)
    (by decide +kernel) (by decide +kernel)).2.of_translate (by norm_num)

theorem IsGadgetCell.margin {T : List ℂ} (h : IsGadgetCell T) : Margin (1 / 1000) (12885 / 10000) T := by
  cases h with
  | strip c hc => exact strip_margin hc
  | corner c hc => exact corner_margin hc
  | cone c hc => exact cone_margin hc
  | regular p => exact regular_margin p

/-- **Corollary "uniform margin" (Section 4.5) of the paper** with the constant `μ = 1/1000`: if each vertex of a cell of a gadget is moved by at most `μ` times the
circumradius of the cell, the result is strictly convex and counterclockwise, and its ratio is less than `1.2886`. -/
theorem gadget_margin_explicit {T T' : List ℂ} (hT : IsGadgetCell T) (hl : T'.length = T.length)
    (hc : ∀ i, ‖poly T' i - poly T i‖ ≤ 1 / 1000 * outRadius (cell T)) : StrictCCW T' ∧ aspect (cell T') < 1.2886 := by
  obtain ⟨h1, h2⟩ := hT.margin T' ⟨hl, hc⟩
  exact ⟨h1, h2.trans_lt (by norm_num)⟩

/-- **Corollary "uniform margin" (Section 4.5) of the paper** -/
theorem gadget_margin : ∃ μ : ℝ, 0 < μ ∧ ∀ T T' : List ℂ, IsGadgetCell T → T'.length = T.length →
    (∀ i, ‖poly T' i - poly T i‖ ≤ μ * outRadius (cell T)) → StrictCCW T' ∧ aspect (cell T') < 1.2886 :=
  ⟨1 / 1000, by norm_num, fun _ _ hT hl hc => gadget_margin_explicit hT hl hc⟩

/-- the form in which it is used later: `T'` is close to an image of a cell under a similarity `z ↦ α z + β` -/
theorem gadget_margin_similar {T T' : List ℂ} (hT : IsGadgetCell T) {α : ℂ} (hα : α ≠ 0) (β : ℂ) (hl : T'.length = T.length)
    (hc : ∀ i, ‖poly T' i - (α * poly T i + β)‖ ≤ 1 / 1000 * (‖α‖ * outRadius (cell T))) :
    StrictCCW T' ∧ aspect (cell T') < 1.2886 := by
  have hm := hT.margin.affine (by norm_num) hα β
  have h0 : 0 < T.length := by have := hT.margin.three_le (by norm_num); omega
  obtain ⟨h1, h2⟩ := hm T' ⟨by rw [hl, List.length_map], fun i => by
    rw [image_cell_affine, (sim_affine hα).outRadius, poly_map h0]; exact hc i⟩
  exact ⟨h1, h2.trans_lt (by norm_num)⟩

/-- the cells themselves: strictly convex, counterclockwise, ratio at most `1.28037` -/
theorem gadget_ratio {T : List ℂ} (hT : IsGadgetCell T) : StrictCCW T ∧ aspect (cell T) ≤ 128037 / 100000 := by
  cases hT with
  | strip c hc => exact ⟨(strip_ratio hc).1, (strip_ratio hc).2.trans (by norm_num)⟩
  | corner c hc => exact corner_ratio hc
  | cone c hc => exact ⟨(cone_ratio.2.2 c hc).1, (cone_ratio.2.2 c hc).2.trans (by norm_num)⟩
  | regular p =>
    have := ((margin_of_close (S := GD.reg) (γ := 115471) (s := 2) (ε := 2 / 10 ^ 9) (by norm_num) (hexAt_shape p)
      (by decide +kernel) (by decide +kernel)).1.of_translate le_rfl).self le_rfl
    exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- last statement of Lemma "distortion" of the paper: the bound of the distortion decreases with `ρ` -/
theorem distortion_antitone {e R ρ₁ ρ₂ : ℝ} (he1 : e < 1) (hR0 : 0 ≤ R) (hR : R < ρ₁) (h : ρ₁ ≤ ρ₂) :
    (1 - e) / 2 * R ^ 2 * ρ₂ ^ (1 - e) * (ρ₂ - R) ^ (e - 2) ≤ (1 - e) / 2 * R ^ 2 * ρ₁ ^ (1 - e) * (ρ₁ - R) ^ (e - 2) := by
  have h1 : 0 < ρ₁ - R := by linarith
  have h2 : 0 < ρ₂ - R := by linarith
  have key : ∀ ρ : ℝ, 0 < ρ - R → ρ ^ (1 - e) * (ρ - R) ^ (e - 2) = (ρ / (ρ - R)) ^ (1 - e) / (ρ - R) := by
    intro ρ hρ
    rw [Real.div_rpow (by linarith) hρ.le, show e - 2 = -(1 - e) - 1 by ring, Real.rpow_sub_one hρ.ne', Real.rpow_neg hρ.le]
    field_simp
  rw [mul_assoc, mul_assoc ((1 - e) / 2 * R ^ 2) (ρ₁ ^ (1 - e)), key _ h1, key _ h2]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (sq_nonneg R))
  have h3 : ρ₂ / (ρ₂ - R) ≤ ρ₁ / (ρ₁ - R) := by
    rw [div_le_div_iff₀ h2 h1]; nlinarith
  exact div_le_div₀ (Real.rpow_nonneg (div_nonneg (by linarith) h1.le) _)
    (Real.rpow_le_rpow (div_nonneg (by linarith) h2.le) h3 (by linarith)) h1 (by linarith)

end RoundLean
