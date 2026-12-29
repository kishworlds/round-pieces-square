/-
Two consequences of the boundary reflection theorem: different boundary points have different images, and at a boundary point of angle
`π e` the map has the form `p + Λ x^e (1 + E x)`, which is the assumption of `bend_gadget_exists`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import RoundLean.ConformalMap.BoundaryReflection
import RoundLean.Gadgets.Bend

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

/-- the boundary reflection theorem gives all of this at 0 (`boundary_reflection`): `F = e^{iG}` in the upper half of a square -/
structure BoundaryChart (F G : ℂ → ℂ) (a : ℝ) : Prop where
  pos : 0 < a
  diff : DifferentiableOn ℂ G (box a)
  eq_exp : ∀ z ∈ box a, 0 < z.im → F z = Complex.exp (Complex.I * G z)
  upper : ∀ z ∈ box a, 0 < z.im → 0 < (G z).im
  symm : ∀ z ∈ box a, G (conj z) = conj (G z)
  deriv_pos : ∀ x : ℝ, |x| < a → 0 < (deriv G x).re

theorem exists_boundaryChart {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (halfDisk ρ))
    (hF1 : ∀ z ∈ halfDisk ρ, ‖F z‖ < 1)
    (hb : ∀ x : ℝ, |x| < ρ → Tendsto (fun z => ‖F z‖) (𝓝[halfDisk ρ] (x : ℂ)) (𝓝 1)) : ∃ a G, 4 * a ≤ ρ ∧ BoundaryChart F G a := by
  obtain ⟨a, ha, haρ, G, h1, h2, h3, h4⟩ := boundary_reflection hρ hF hF1 hb
  exact ⟨a, G, haρ, ha, h1, fun z hz h => (h2 z hz h).1, fun z hz h => (h2 z hz h).2, h3, fun x hx => (h4 x hx).2.2⟩

namespace BoundaryChart

variable {F G : ℂ → ℂ} {a : ℝ}

theorem zero_mem (h : BoundaryChart F G a) : (0 : ℂ) ∈ box a := ⟨by simpa using h.pos, by simpa using h.pos⟩

theorem im_zero (h : BoundaryChart F G a) : (G 0).im = 0 := by
  have := h.symm 0 h.zero_mem
  rw [map_zero] at this
  exact Complex.conj_eq_iff_im.1 this.symm

/-- a point of the square with an image above the axis lies above the axis -/
theorem im_pos_of (h : BoundaryChart F G a) {z : ℂ} (hz : z ∈ box a) (hG : 0 < (G z).im) : 0 < z.im := by
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
  · have h2 := h.upper (conj z) ⟨by simpa using hz.1, by simpa using hz.2⟩ (by rw [Complex.conj_im]; linarith)
    rw [h.symm z hz, Complex.conj_im] at h2
    linarith
  · have h2 := h.symm z hz
    rw [Complex.conj_eq_iff_im.2 h1] at h2
    have h3 := Complex.conj_eq_iff_im.1 h2.symm
    linarith

/-- all values `G 0 + i y` with small `y > 0` are taken above the axis, near 0 -/
theorem eventually_value (h : BoundaryChart F G a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∃ z : ℂ, ‖z‖ < ε ∧ z ∈ box a ∧ 0 < z.im ∧ G z = G 0 + y * Complex.I := by
  have hbox := (isOpen_box a).mem_nhds h.zero_mem
  have hd : deriv G 0 ≠ 0 := by
    intro h0
    have := h.deriv_pos 0 (by simpa using h.pos)
    rw [Complex.ofReal_zero, h0] at this
    simp at this
  have hmap := (h.diff.analyticAt hbox).hasStrictDerivAt.map_nhds_eq hd
  have hS : G '' (ball 0 ε ∩ box a) ∈ 𝓝 (G 0) := by
    rw [← hmap]; exact image_mem_map (inter_mem (ball_mem_nhds _ hε) hbox)
  have ht : Tendsto (fun y : ℝ => G 0 + y * Complex.I) (𝓝[>] 0) (𝓝 (G 0)) := by
    have hc : Continuous (fun y : ℝ => G 0 + y * Complex.I) := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hS, self_mem_nhdsWithin] with y h1 h2
  obtain ⟨z, ⟨h3, h4⟩, h5⟩ := h1
  refine ⟨z, by simpa using h3, h4, h.im_pos_of h4 ?_, h5⟩
  rw [h5, Complex.add_im, h.im_zero]
  simpa using h2

/-- **The boundary map is injective.**  If two boundary points have the same image `e^{iG₁(0)} = e^{iG₂(0)}`, then there are points
as near to them as one likes, in the interior, with the same value of the map.  (So the map is not injective if the points differ.) -/
theorem same_value {F₁ F₂ G₁ G₂ : ℂ → ℂ} {a₁ a₂ : ℝ} (h₁ : BoundaryChart F₁ G₁ a₁) (h₂ : BoundaryChart F₂ G₂ a₂)
    (he : Complex.exp (Complex.I * G₁ 0) = Complex.exp (Complex.I * G₂ 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ z₂ : ℂ, ‖z₁‖ < ε ∧ ‖z₂‖ < ε ∧ 0 < z₁.im ∧ 0 < z₂.im ∧ F₁ z₁ = F₂ z₂ := by
  obtain ⟨y, ⟨z₁, a1, a2, a3, a4⟩, ⟨z₂, b1, b2, b3, b4⟩⟩ := ((h₁.eventually_value hε).and (h₂.eventually_value hε)).exists
  refine ⟨z₁, z₂, a1, b1, a3, b3, ?_⟩
  rw [h₁.eq_exp z₁ a2 a3, h₂.eq_exp z₂ b2 b3, a4, b4, mul_add, mul_add, Complex.exp_add, Complex.exp_add, he]

end BoundaryChart

/-! ### powers of a local coordinate -/

/-- the power of a product `x k`, where `k` is near the positive axis and `x` and `x k` are in the closed upper half plane: there is no
jump of the argument -/
theorem mul_cpow_upper {x k : ℂ} (hx : 0 ≤ x.im) (hk : 0 < k.re) (hxk : 0 ≤ (x * k).im) {e : ℝ} (he : 0 < e) :
    (x * k) ^ (e : ℂ) = x ^ (e : ℂ) * k ^ (e : ℂ) := by
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul, Complex.zero_cpow heC, zero_mul]
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have a1 := Complex.arg_nonneg_iff.2 hx
  have a2 := Complex.arg_le_pi x
  have a3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hk))
  have hpi := Real.pi_pos
  have hsum : x.arg + k.arg ∈ Ioc (-Real.pi) Real.pi := by
    refine ⟨by linarith [a3.1], ?_⟩
    by_contra hcon
    have h1 : 0 < Real.sin (x.arg + k.arg - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [not_le.1 hcon]) (by linarith [a3.2])
    rw [Real.sin_sub_pi, Real.sin_add] at h1
    have e1 : (x * k).im = ‖x‖ * ‖k‖ * (Real.sin x.arg * Real.cos k.arg + Real.cos x.arg * Real.sin k.arg) := by
      rw [Complex.mul_im, ← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x, ← Complex.norm_mul_cos_arg k,
        ← Complex.norm_mul_sin_arg k]
      ring
    rw [e1] at hxk
    have h2 := nonneg_of_mul_nonneg_right hxk (mul_pos (norm_pos_iff.2 hx0) (norm_pos_iff.2 hk0))
    linarith
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hk0), Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hk0,
    Complex.log_mul hx0 hk0 hsum, add_mul, Complex.exp_add]

/-- **The form of the map at a boundary point of angle `π e`**.  If
`Φ = p + λ ζ^e` in the coordinate `ζ`, and `ζ = x k(x)` for a coordinate `x`, with `k` holomorphic at 0 and `k(0) > 0`, and the
closed upper half plane goes to itself, then `Φ = p + Λ x^e (1 + E x)` near 0 with `E` holomorphic, `E 0 = 0`, and `Λ/λ > 0`. -/
theorem power_form {e : ℝ} (he : 0 < e) {Φ k : ℂ → ℂ} {p l : ℂ} (hk : AnalyticAt ℂ k 0) (hk0 : (k 0).im = 0) (hk1 : 0 < (k 0).re)
    (hup : ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, 0 ≤ (x * k x).im)
    (hΦ : ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, Φ x = p + l * (x * k x) ^ (e : ℂ)) :
    ∃ (r : ℝ) (E : ℂ → ℂ), 0 < r ∧ AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
      ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, Φ x = p + (l * r) * x ^ (e : ℂ) * (1 + E x) := by
  have hkr : k 0 = ((k 0).re : ℂ) := Complex.ext (by simp) (by simpa using hk0)
  set r : ℝ := (k 0).re ^ e with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hk1 e
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hpow : k 0 ^ (e : ℂ) = (r : ℂ) := by
    conv_lhs => rw [hkr]
    rw [hr, Complex.ofReal_cpow hk1.le]
  refine ⟨r, fun x => k x ^ (e : ℂ) / r - 1, hr0, ?_, ?_, ?_⟩
  · exact ((hk.cpow analyticAt_const (Or.inl hk1)).div_const).sub analyticAt_const
  · show k 0 ^ (e : ℂ) / r - 1 = 0
    rw [hpow, div_self hrC, sub_self]
  · have hre : ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] (0 : ℂ), 0 < (k x).re :=
      ((Complex.continuous_re.tendsto _).comp (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).eventually (lt_mem_nhds hk1)
    filter_upwards [hup, hΦ, hre, self_mem_nhdsWithin] with x h1 h2 h3 h4
    rw [h2, mul_cpow_upper h4 h3 h1 he]
    field_simp
    ring

/-- the two results together: a bend of the boundary with a small angle, given in any such coordinate, keeps the cells -/
theorem bend_gadget_coordinate {b : ℝ} (hb : Real.pi * |b| ≤ 1 / 2000) {Φ k : ℂ → ℂ} {p l : ℂ} (hl : l ≠ 0) (hk : AnalyticAt ℂ k 0)
    (hk0 : (k 0).im = 0) (hk1 : 0 < (k 0).re) (hup : ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, 0 ≤ (x * k x).im)
    (hΦ : ∀ᶠ x in 𝓝[{x : ℂ | 0 ≤ x.im}] 0, Φ x = p + l * (x * k x) ^ ((1 + b : ℝ) : ℂ)) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → (∀ z ∈ T, 0 ≤ z.im) → ∀ δ s : ℝ, 0 < δ → (∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ) →
      StrictCCW (bendImage Φ δ s T) ∧ aspect (cell (bendImage Φ δ s T)) < 1.2886 := by
  have he : 0 < 1 + b := by
    have h1 := neg_abs_le b
    have h2 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg b)
    linarith
  obtain ⟨r, E, hr, hE, hE0, h⟩ := power_form he hk hk0 hk1 hup hΦ
  exact bend_gadget_exists hb (mul_ne_zero hl (by exact_mod_cast hr.ne')) hE hE0 h

end RoundLean
