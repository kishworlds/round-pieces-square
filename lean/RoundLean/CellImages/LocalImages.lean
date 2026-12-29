/-
Images of cells near a point where the map is conformal, and near a corner of angle 120° that is opened to 108°.
(The first statement also covers the cone points, in the coordinate `z^(6/7)`.)
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import RoundLean.Gadgets.Bend

open Metric Set Filter Topology

namespace RoundLean

/-! ### where the map is holomorphic with derivative `≠ 0` -/

/-- **Cells near a regular point.**  If `g` is holomorphic at `c` and `g'(c) ≠ 0`, there is a radius `ρ` such that every cell of a
gadget, moved into the disk of radius `ρ` around `c` by any similarity `z ↦ a z + b`, has a strictly convex image of ratio less
than `1.2886`. -/
theorem regular_gadget {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) (h0 : deriv g c ≠ 0) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → ∀ a b : ℂ, a ≠ 0 → (∀ z ∈ T, ‖a * z + b - c‖ ≤ ρ) →
      StrictCCW (T.map fun z => g (a * z + b)) ∧ aspect (cell (T.map fun z => g (a * z + b))) < 1.2886 := by
  have hn : 0 < ‖deriv g c‖ := norm_pos_iff.2 h0
  have hs : HasStrictDerivAt g (deriv g c) c := hg.hasStrictDerivAt
  have ho := hs.isLittleO.def (show 0 < ‖deriv g c‖ / 2000 by positivity)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 ho
  refine ⟨ρ₀ / 2, by linarith, fun T hT a b ha hin => ?_⟩
  have hpos := (gadget_ratio hT).1.pos
  have hmem : ∀ i, a * poly T i + b ∈ ball c ρ₀ := by
    intro i
    rw [mem_ball, dist_eq_norm]
    linarith [hin _ (poly_mem hpos i)]
  refine gadget_margin_similar hT (α := deriv g c * a) (mul_ne_zero h0 ha) (g (a * poly T 0 + b) - deriv g c * a * poly T 0)
    (List.length_map _) fun i => ?_
  rw [poly_map hpos]
  have h1 := hball (a * poly T i + b, a * poly T 0 + b) (by
    rw [← ball_prod_same]; exact ⟨hmem i, hmem 0⟩)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
  have e1 : g (a * poly T i + b) - (deriv g c * a * poly T i + (g (a * poly T 0 + b) - deriv g c * a * poly T 0))
      = g (a * poly T i + b) - g (a * poly T 0 + b) - (a * poly T i + b - (a * poly T 0 + b)) * deriv g c := by ring
  have e2 : a * poly T i + b - (a * poly T 0 + b) = a * (poly T i - poly T 0) := by ring
  rw [e1]
  refine h1.trans ?_
  rw [e2, norm_mul, norm_mul]
  have h2 := mul_le_mul_of_nonneg_left (poly_dist_le hpos i 0) (show 0 ≤ ‖deriv g c‖ / 2000 * ‖a‖ by positivity)
  calc _ = ‖deriv g c‖ / 2000 * ‖a‖ * ‖poly T i - poly T 0‖ := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-! ### powers in polar form -/

theorem cpow_eq_polar {s : ℝ} (hs : 0 < s) {o : ℂ} (ho : o ≠ 0) (v : ℂ) :
    v ^ (s : ℂ) = o ^ (s : ℂ) * polarPow (‖v‖ / ‖o‖) (v.arg - o.arg) s := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases hv : v = 0
  · rw [hv, Complex.zero_cpow hsC, norm_zero, zero_div]
    unfold polarPow
    rw [Real.zero_rpow hs.ne']; simp
  · have hr0 : 0 < ‖v‖ / ‖o‖ := div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 ho)
    rw [polarPow_eq_exp hr0, Complex.cpow_def_of_ne_zero hv, Complex.cpow_def_of_ne_zero ho, eq_mul_exp_of_ne ho hv, add_mul,
      Complex.exp_add, mul_comm (s : ℂ) (_ + _)]

theorem norm_cpow_sub {s : ℝ} (hs : 0 < s) {o : ℂ} (ho : o ≠ 0) (v : ℂ) :
    ‖v ^ (s : ℂ) - o ^ (s : ℂ)‖ = ‖o ^ (s : ℂ)‖ * ‖1 - polarPow (‖v‖ / ‖o‖) (v.arg - o.arg) s‖ := by
  rw [cpow_eq_polar hs ho v, ← norm_mul, ← norm_neg]
  congr 1; ring

theorem norm_sub_eq_polar {o : ℂ} (ho : o ≠ 0) (v : ℂ) : ‖v - o‖ = ‖o‖ * ‖1 - polarPow (‖v‖ / ‖o‖) (v.arg - o.arg) 1‖ := by
  have := norm_cpow_sub one_pos ho v
  simpa only [Complex.ofReal_one, Complex.cpow_one] using this

/-- `K2` for two points: `e |o^e| |v - o| ≤ |o| |v^e - o^e|` -/
theorem cpow_sub_ge {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) {o v : ℂ} (ho : o ≠ 0) (h : ‖v‖ ≤ ‖o‖) (harg : |v.arg - o.arg| ≤ Real.pi) :
    e * ‖o ^ (e : ℂ)‖ * ‖v - o‖ ≤ ‖o‖ * ‖v ^ (e : ℂ) - o ^ (e : ℂ)‖ := by
  have ho0 := norm_pos_iff.2 ho
  have := K2 (r := ‖v‖ / ‖o‖) (by positivity) ((div_le_one ho0).2 h) harg he0 he1
  rw [norm_cpow_sub he0 ho, norm_sub_eq_polar ho]
  have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg ho0.le (norm_nonneg (o ^ (e : ℂ))))
  linarith

/-- `K3` for two points: `|o| |v^(3/2) - o^(3/2)| ≤ (3/2) |o^(3/2)| |v - o|` -/
theorem cpow_sub_le {o v : ℂ} (ho : o ≠ 0) (h : ‖v‖ ≤ ‖o‖) (harg : |v.arg - o.arg| ≤ 2 * Real.pi / 3) :
    ‖o‖ * ‖v ^ ((3 / 2 : ℝ) : ℂ) - o ^ ((3 / 2 : ℝ) : ℂ)‖ ≤ 3 / 2 * ‖o ^ ((3 / 2 : ℝ) : ℂ)‖ * ‖v - o‖ := by
  have ho0 := norm_pos_iff.2 ho
  have := K3 (r := ‖v‖ / ‖o‖) (by positivity) ((div_le_one ho0).2 h) harg
  rw [norm_cpow_sub (by norm_num) ho, norm_sub_eq_polar ho]
  have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg ho0.le (norm_nonneg (o ^ ((3 / 2 : ℝ) : ℂ))))
  linarith

theorem real_mul_cpow {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (z : ℂ) :
    ((δ : ℂ) * z) ^ (s : ℂ) = ((δ ^ s : ℝ) : ℂ) * z ^ (s : ℂ) := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases hz : z = 0
  · rw [hz, mul_zero, Complex.zero_cpow hsC, mul_zero]
  · have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hδC hz), Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hδ hz, add_mul,
      Complex.exp_add, Real.rpow_def_of_pos hδ]
    push_cast; rfl

/-! ### the corner -/

/-- **Cells near a corner**.  In the wedge `0 ≤ arg z ≤ 120°`, `|z| ≤ ρ`, let
`Φ z = p + Λ z^e (1 + E(z^(3/2)))` with `|E| ≤ 1/2` and `E` Lipschitz with the constant `K`.  If the vertices of the cell `T` are
`κ z^e` for the points `z` of the list `V` in the wedge, then the points `Φ(δ z)` are the vertices of a strictly convex polygon of ratio
less than `1.2886`, as soon as `6 K ρ^(3/2) ≤ e/1000`. -/
theorem corner_gadget {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) {Φ E : ℂ → ℂ} {p Λ : ℂ} (hΛ : Λ ≠ 0) {ρ K : ℝ} (hK0 : 0 ≤ K)
    (hΦ : ∀ z : ℂ, 0 ≤ z.arg → z.arg ≤ 2 * Real.pi / 3 → ‖z‖ ≤ ρ →
      Φ z = p + Λ * z ^ (e : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ))))
    (hE : ∀ w : ℂ, ‖w‖ ≤ ρ ^ (3 / 2 : ℝ) → ‖E w‖ ≤ 1 / 2)
    (hK : ∀ w w' : ℂ, ‖w‖ ≤ ρ ^ (3 / 2 : ℝ) → ‖w'‖ ≤ ρ ^ (3 / 2 : ℝ) → ‖E w - E w'‖ ≤ K * ‖w - w'‖)
    (hKρ : 6 * K * ρ ^ (3 / 2 : ℝ) ≤ e / 1000)
    {V : List ℂ} {κ : ℂ} (hκ : κ ≠ 0) (hT : IsGadgetCell (V.map fun z => κ * z ^ (e : ℂ))) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z ∈ V, 0 ≤ z.arg ∧ z.arg ≤ 2 * Real.pi / 3) (hρ : ∀ z ∈ V, ‖(δ : ℂ) * z‖ ≤ ρ) :
    StrictCCW (V.map fun z => Φ (δ * z)) ∧ aspect (cell (V.map fun z => Φ (δ * z))) < 1.2886 := by
  set T := V.map fun z => κ * z ^ (e : ℂ) with hTdef
  have hs := (gadget_ratio hT).1
  have hVpos : 0 < V.length := by have := hs.pos; rwa [hTdef, List.length_map] at this
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  obtain ⟨k, hk⟩ := exists_farthest hVpos 0
  simp only [add_zero] at hk
  set y : ℕ → ℂ := fun i => (δ : ℂ) * poly V i with hy
  have hya : ∀ i, 0 ≤ (y i).arg ∧ (y i).arg ≤ 2 * Real.pi / 3 := by
    intro i
    simp only [hy, Complex.arg_ofReal_mul hδ]
    exact hV _ (poly_mem hVpos i)
  have hyρ : ∀ i, ‖y i‖ ≤ ρ := fun i => hρ _ (poly_mem hVpos i)
  have hyk : ∀ i, ‖y i‖ ≤ ‖y k‖ := by
    intro i
    simp only [hy, norm_mul]
    exact mul_le_mul_of_nonneg_left (hk i) (norm_nonneg _)
  have harg : ∀ i, |(y i).arg - (y k).arg| ≤ 2 * Real.pi / 3 := by
    intro i
    rw [abs_le]
    constructor <;> linarith [(hya i).1, (hya i).2, (hya k).1, (hya k).2]
  have hTi : ∀ i, poly T i = κ * poly V i ^ (e : ℂ) := fun i => poly_map hVpos _ i
  -- the farthest point is not zero
  have ho : y k ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hs.exists_ne
    have hz : ∀ i, poly V i = 0 := by
      intro i
      have h1 := hyk i
      rw [h0, norm_zero] at h1
      exact (mul_eq_zero.1 (norm_le_zero_iff.1 h1)).resolve_left hδC
    apply hij
    rw [hTi, hTi, hz, hz]
  have ho0 := norm_pos_iff.2 ho
  have hρ0 : 0 ≤ ρ := ho0.le.trans (hyρ k)
  -- the powers `y^(3/2)` are in the domain of `E`
  have hw : ∀ i, ‖y i ^ ((3 / 2 : ℝ) : ℂ)‖ ≤ ρ ^ (3 / 2 : ℝ) := by
    intro i
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (hyρ i) (by norm_num)
  set A := 1 + E (y k ^ ((3 / 2 : ℝ) : ℂ)) with hA
  have hA1 : 1 / 2 ≤ ‖A‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-E (y k ^ ((3 / 2 : ℝ) : ℂ)))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h1
    linarith [hE _ (hw k)]
  have hA0 : A ≠ 0 := norm_pos_iff.1 (by linarith)
  set d : ℝ := δ ^ e with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hδ e
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set α := Λ * A * d / κ with hα
  have hα0 : α ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hΛ hA0) hdC) hκ
  have hye : ∀ i, y i ^ (e : ℂ) = d / κ * poly T i := by
    intro i
    rw [hTi]
    simp only [hy, real_mul_cpow hδ he0]
    rw [← hd]; field_simp
  refine gadget_margin_similar hT hα0 p (by rw [hTdef, List.length_map, List.length_map]) fun i => ?_
  have e1 : poly (V.map fun z => Φ (δ * z)) i - (α * poly T i + p)
      = Λ * (y i ^ (e : ℂ) * (E (y i ^ ((3 / 2 : ℝ) : ℂ)) - E (y k ^ ((3 / 2 : ℝ) : ℂ)))) := by
    rw [poly_map hVpos, hΦ _ (hya i).1 (hya i).2 (hyρ i)]
    have h1 : α * poly T i = Λ * A * y i ^ (e : ℂ) := by rw [hye, hα]; ring
    rw [h1, hA]; ring
  -- the image of the cell under `y ↦ y^e` is similar to `T`
  have hR := outRadius_nonneg (cell T)
  have hdiff : ‖y i ^ (e : ℂ) - y k ^ (e : ℂ)‖ ≤ d / ‖κ‖ * (2 * outRadius (cell T)) := by
    rw [hye, hye, ← mul_sub, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
    exact mul_le_mul_of_nonneg_left (poly_dist_le hs.pos i k) (by positivity)
  have hpow : ‖y i ^ (e : ℂ)‖ ≤ ‖y k ^ (e : ℂ)‖ := by
    rw [Complex.norm_cpow_real, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (hyk i) he0.le
  have c1 := cpow_sub_ge he0 he1 ho (hyk i) ((harg i).trans (by linarith [Real.pi_pos]))
  have c2 := cpow_sub_le ho (hyk i) (harg i)
  have c3 := hK _ _ (hw i) (hw k)
  -- `|y^e| |E - E'| ≤ (3/2) K ρ^(3/2) / e · |y^e - o^e|`
  have c4 : e * (‖y k ^ (e : ℂ)‖ * ‖y i ^ ((3 / 2 : ℝ) : ℂ) - y k ^ ((3 / 2 : ℝ) : ℂ)‖)
      ≤ 3 / 2 * ρ ^ (3 / 2 : ℝ) * ‖y i ^ (e : ℂ) - y k ^ (e : ℂ)‖ := by
    have h1 : ‖y k‖ * (e * (‖y k ^ (e : ℂ)‖ * ‖y i ^ ((3 / 2 : ℝ) : ℂ) - y k ^ ((3 / 2 : ℝ) : ℂ)‖))
        ≤ ‖y k‖ * (3 / 2 * ‖y k ^ ((3 / 2 : ℝ) : ℂ)‖ * ‖y i ^ (e : ℂ) - y k ^ (e : ℂ)‖) := by
      have h2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg he0.le (norm_nonneg (y k ^ (e : ℂ))))
      have h3 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (show (0:ℝ) ≤ 3 / 2 by norm_num) (norm_nonneg (y k ^ ((3 / 2 : ℝ) : ℂ))))
      linarith
    refine (le_of_mul_le_mul_left h1 ho0).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw k) (by norm_num)) (norm_nonneg _)
  have c5 : e * (‖y i ^ (e : ℂ)‖ * ‖E (y i ^ ((3 / 2 : ℝ) : ℂ)) - E (y k ^ ((3 / 2 : ℝ) : ℂ))‖)
      ≤ e / 1000 * (1 / 2 * (d / ‖κ‖ * outRadius (cell T))) := by
    have h1 := mul_le_mul hpow c3 (norm_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 he0.le
    have h3 := mul_le_mul_of_nonneg_left c4 hK0
    have h4 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 3 / 2 * K * ρ ^ (3 / 2 : ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right hKρ (show 0 ≤ 1 / 2 * (d / ‖κ‖ * outRadius (cell T)) by positivity)
    linarith
  have c6 : ‖y i ^ (e : ℂ)‖ * ‖E (y i ^ ((3 / 2 : ℝ) : ℂ)) - E (y k ^ ((3 / 2 : ℝ) : ℂ))‖
      ≤ 1 / 1000 * (1 / 2 * (d / ‖κ‖ * outRadius (cell T))) := by
    refine le_of_mul_le_mul_left (c5.trans (le_of_eq ?_)) he0
    ring
  have hαn : ‖α‖ = ‖Λ‖ * ‖A‖ * (d / ‖κ‖) := by
    rw [hα, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]; ring
  rw [e1, norm_mul, norm_mul, hαn]
  have h6 := mul_le_mul_of_nonneg_right hA1 (show 0 ≤ d / ‖κ‖ * outRadius (cell T) by positivity)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ ‖Λ‖ * (1 / 1000) by positivity)
  have h8 := mul_le_mul_of_nonneg_left c6 (norm_nonneg Λ)
  linarith

end RoundLean
