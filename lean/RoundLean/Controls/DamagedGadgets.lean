/-
Negative controls for the gadgets: damaged cells, positions and matchings are rejected by the same checks.  For the damaged shapes the
circles were computed again for the damaged polygon, so the checks do not fail merely because of old circles.
-/
import RoundLean.Gadgets.Margin

open Set

namespace RoundLean.Controls.Gadgets

/-! ### damaged polygons -/

/-- cell (5,4) with the vertex (5,4),(6,4),(6,5) moved by 0.15 -/
def moved54 : Shape := ⟨[(3728242214, 3058440501), (3021025141, 3385183447), (2737466654, 3239824334), (2657974688, 2702728281), (3119414022, 2372203028), (3481679022, 2544996444)],
    (3162367008, 2857620995), 419638332, (3187035702, 2898856088), 564244339, 1127831442⟩
theorem moved54_rejected : moved54.ok 12886 10000 0 = false := by decide +kernel
/-- it is only the ratio that fails: with a larger bound the same polygon passes -/
theorem moved54_other : moved54.ok 13446 10000 0 = true := by decide +kernel

/-- the house with `v₁` moved up by 0.1 -/
def house' : Shape := ⟨[(2000000000, 0), (2000000000, 1643689013), (1295597743, 2000000000), (704402257, 2000000000), (0, 1643689013), (0, 0)],
    (1000000000, 1000000000), 1000000000, (1000000000, 821844506), 1294383403, 2588766806⟩
theorem house'_rejected : house'.ok 12886 10000 0 = false := by decide +kernel

/-- the house, clockwise -/
theorem clockwise_rejected : ({ GD.house with p := GD.house.p.reverse } : Shape).ok 12886 10000 0 = false := by decide +kernel

/-- the margin cannot be 1/100 for the far houses (distortion 7515184, circumradius 1.2632 + 0.0075) -/
theorem large_margin_rejected : GD.house.ok 12886 10000 (7515184 + 12707427) = false := by decide +kernel

/-- the distortion bound for distance 12 is not accepted at distance 11 -/
theorem closer_rejected : GD.house.far 10 10113 10000 11000000000 7515182 0 128037 100000 7515184 = false := by decide +kernel

/-! ### damaged positions -/

theorem position_ok : (CV.up 5 4).near (3578242214, 3058440501) = true := by decide +kernel
theorem position_moved : (CV.up 5 4).near (3578242215, 3058440501) = false := by decide +kernel
/-- two vertices exchanged -/
theorem position_exchanged : (CV.up 5 4).near (3021025141, 3385183447) = false := by decide +kernel
/-- a certified power, 10⁻⁷ off -/
theorem power_ok : (CV.foot .one 3).near (6812595881, 0) = true := by decide +kernel
theorem power_moved : (CV.foot .one 3).near (6812595981, 0) = false := by decide +kernel
/-- a neighbouring tenth root (rotated by 36°) of the same number -/
theorem power_other_root : (CV.foot .one 3).near (5511505857, 4004343376) = false := by decide +kernel
/-- the corner vertex inside the wedge -/
theorem tip_inside : CV.tip.near (216864233, 298488010) = false := by decide +kernel

/-! ### the definition `StrictCCW` is not fooled -/

/-- a triangle that is run through twice -/
theorem twice_rejected : ¬ StrictCCW [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩] := by
  intro h
  have := h.2 0 3 (by decide) (by decide)
  simp [poly, cg, cross] at this

/-- a pentagram: all three consecutive vertices turn left, but it is not convex -/
theorem star_rejected : ¬ StrictCCW [⟨0, 4⟩, ⟨-2, -3⟩, ⟨4, 1⟩, ⟨-4, 1⟩, ⟨2, -3⟩] := by
  intro h
  have := h.2 0 3 (by decide) (by decide)
  simp [poly, cg, cross] at this
  norm_num at this

/-- a vertex with angle 180° is not allowed in a gadget cell -/
theorem straight_rejected : ¬ StrictCCW [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩] := by
  intro h
  have := h.2 0 2 (by decide) (by decide)
  simp [poly, cg, cross] at this

/-! ### damaged matching -/

/-- if the vertices `dn 5 4` and `up 4 4` of the cell (5,4) are exchanged in its list, the edge `up 5 4 → up 4 4` appears; it is an
edge of no cell, in neither direction -/
theorem wrong_edge : ∀ c : CC, c.Valid → (CV.up 5 4, CV.up 4 4) ∉ cyc c.verts ∧ (CV.up 4 4, CV.up 5 4) ∉ cyc c.verts := by
  intro c hc
  constructor
  · intro h
    have h1 := CC.owner_eq hc h
    subst h1
    revert h; decide
  · intro h
    have h1 := CC.owner_eq hc h
    subst h1
    revert h; decide

end RoundLean.Controls.Gadgets
