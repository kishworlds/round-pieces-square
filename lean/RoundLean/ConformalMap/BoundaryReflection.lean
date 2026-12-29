/-
The boundary reflection theorem: a holomorphic function on a half disk with `|F| < 1` and `|F| → 1` at the diameter is `e^{iG}` near the
midpoint, with `G` holomorphic across the diameter, real on it, and `G' > 0` there.  No continuity of `F` at the diameter is assumed.
-/
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Sqrt
import RoundLean.ConformalMap.BoundaryApproach
import RoundLean.ConformalMap.Reflection

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

/-- the open upper half disk with the radius `ρ` around 0 -/
def halfDisk (ρ : ℝ) : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}

/-- the open square with the sides `2a` around 0 -/
def box (a : ℝ) : Set ℂ := {z | |z.re| < a ∧ |z.im| < a}

theorem isOpen_halfDisk (ρ : ℝ) : IsOpen (halfDisk ρ) := by
  have h1 : IsOpen {z : ℂ | ‖z‖ < ρ} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact h1.inter h2

theorem convex_halfDisk (ρ : ℝ) : Convex ℝ (halfDisk ρ) := by
  have h := (convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)
  have e : halfDisk ρ = ball (0 : ℂ) ρ ∩ {z | 0 < z.im} := by ext z; simp [halfDisk]
  rw [e]; exact h

theorem isOpen_box (a : ℝ) : IsOpen (box a) := by
  have h1 : IsOpen {z : ℂ | |z.re| < a} := isOpen_lt Complex.continuous_re.abs continuous_const
  have h2 : IsOpen {z : ℂ | |z.im| < a} := isOpen_lt Complex.continuous_im.abs continuous_const
  exact h1.inter h2

/-! ### two general tools -/

/-- a function grows at most as much as a function with a larger derivative -/
theorem growth {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t) (hle : ∀ t ∈ Icc a b, ‖f' t‖ ≤ B' t) : ‖f b - f a‖ ≤ B b - B a :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => f t - f a) (f' := f') (B := fun t => B t - B a) (B' := B')
    (fun t ht => ((hf t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((hf t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt) (by simp)
    (fun t ht => ((hB t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((hB t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt)
    (fun t ht => hle t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hab)

/-- a logarithm on a convex open set -/
theorem exists_log {D : Set ℂ} (hD : IsOpen D) (hc : Convex ℝ D) {z₁ : ℂ} (hz₁ : z₁ ∈ D) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F D)
    (h0 : ∀ z ∈ D, F z ≠ 0) : ∃ h : ℂ → ℂ, ∀ z ∈ D, HasDerivAt h (deriv F z / F z) z ∧ Complex.exp (h z) = F z := by
  obtain ⟨g, hg⟩ := hc.exists_forall_hasDerivWithinAt ((hF.deriv hD).fun_div hF h0)
  have hg' : ∀ z ∈ D, HasDerivAt g (deriv F z / F z) z := fun z hz => (hg z hz).hasDerivAt (hD.mem_nhds hz)
  have hF' : ∀ z ∈ D, HasDerivAt F (deriv F z) z := fun z hz => (hF.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have hP : ∀ z ∈ D, HasDerivAt (fun z => F z * Complex.exp (-g z)) 0 z := by
    intro z hz
    have h1 := (hF' z hz).mul (hg' z hz).neg.cexp
    convert h1 using 1
    have := h0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ D, F z * Complex.exp (-g z) = F z₁ * Complex.exp (-g z₁) := fun z hz =>
    hD.is_const_of_deriv_eq_zero hc.isPreconnected (fun w hw => (hP w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hP w hw).deriv) hz hz₁
  set c := F z₁ * Complex.exp (-g z₁) with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (h0 _ hz₁) (Complex.exp_ne_zero _)
  refine ⟨fun z => g z + Complex.log c, fun z hz => ⟨(hg' z hz).add_const _, ?_⟩⟩
  rw [Complex.exp_add, Complex.exp_log hc0, ← hconst z hz, Complex.exp_neg]
  have := Complex.exp_ne_zero (g z)
  field_simp

/-! ### points in coordinates -/

theorem mem_halfDisk {a x y : ℝ} (hx : |x| ≤ a) (hy : 0 < y) (hya : y ≤ a) : (x + y * Complex.I : ℂ) ∈ halfDisk (4 * a) := by
  refine ⟨?_, by simpa using hy⟩
  have h1 := Complex.norm_le_abs_re_add_abs_im (x + y * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at h1
  rw [abs_of_pos hy] at h1
  linarith

theorem hasDerivAt_vertical {f : ℂ → ℂ} {f' : ℂ} {x t : ℝ} (h : HasDerivAt f f' (x + t * Complex.I)) :
    HasDerivAt (fun s : ℝ => f (x + s * Complex.I)) (f' * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x + s * Complex.I : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  exact h.comp_of_eq t h1 rfl

theorem hasDerivAt_horizontal {f : ℂ → ℂ} {f' : ℂ} {y t : ℝ} (h : HasDerivAt f f' (t + y * Complex.I)) :
    HasDerivAt (fun s : ℝ => f (s + y * Complex.I)) f' t := by
  have h1 : HasDerivAt (fun s : ℝ => (s + y * Complex.I : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp.add_const (y * Complex.I : ℂ)
  have h2 := h.comp_of_eq t h1 rfl
  rw [mul_one] at h2
  exact h2

/-! ### steps 1 and 2: growth of the logarithm, and its primitive up to the axis -/

/-- **Step 1**: `|h(x + iy)| ≤ C / √y` for a logarithm `h` of `F` -/
theorem log_growth {a : ℝ} (ha : 0 < a) {F h : ℂ → ℂ} (hF : DifferentiableOn ℂ F (halfDisk (4 * a)))
    (hF1 : ∀ z ∈ halfDisk (4 * a), ‖F z‖ < 1) (hF2 : ∀ z ∈ halfDisk (4 * a), 1 / 2 < ‖F z‖)
    (hh : ∀ z ∈ halfDisk (4 * a), HasDerivAt h (deriv F z / F z) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |x| ≤ a → 0 < y → y ≤ a → ‖h (x + y * Complex.I)‖ ≤ C / √y := by
  -- the derivative of `h`
  have hd : ∀ x y : ℝ, |x| ≤ a → 0 < y → y ≤ a →
      ‖deriv F (x + y * Complex.I) / F (x + y * Complex.I)‖ ≤ 4 * y⁻¹ := by
    intro x y hx hy hya
    have hz := mem_halfDisk hx hy hya
    set z : ℂ := x + y * Complex.I with hzdef
    have hzim : z.im = y := by simp [hzdef]
    have hzn : ‖z‖ ≤ 2 * a := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : z.re = x := by simp [hzdef]
      rw [h2, hzim, abs_of_pos hy] at h1
      linarith
    have hsub : closedBall z (y / 2) ⊆ halfDisk (4 * a) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      constructor
      · have h1 := norm_le_norm_add_norm_sub' w z
        linarith
      · have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)).1
        rw [Complex.sub_im, hzim] at h1
        linarith
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hy) (hF.diffContOnCl_ball hsub) (C := 1)
      (fun w hw => (hF1 w (hsub (sphere_subset_closedBall hw))).le)
    have h2 := hF2 z hz
    rw [norm_div, div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have h3 : 0 < y⁻¹ := inv_pos.2 hy
    have e : 1 / (y / 2) = 2 * y⁻¹ := by field_simp
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 4 * y⁻¹ by positivity)
    linarith
  -- a bound at the height `a`
  have hcont : ContinuousOn (fun x : ℝ => h (x + a * Complex.I)) (Icc (-a) a) := fun x hx =>
    (hasDerivAt_horizontal (hh _ (mem_halfDisk (abs_le.2 hx) ha le_rfl))).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, ha.le⟩)
  refine ⟨(M + 8) * √a, by positivity, fun x y hx hy hya => ?_⟩
  have h1 := growth (f := fun t : ℝ => h (x + t * Complex.I)) (B := fun t => 4 * Real.log t) (B' := fun t => 4 * t⁻¹) hya
    (fun t ht => hasDerivAt_vertical (hh _ (mem_halfDisk hx (hy.trans_le ht.1) ht.2)))
    (fun t ht => (Real.hasDerivAt_log (hy.trans_le ht.1).ne').const_mul 4)
    (fun t ht => by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hd x t hx (hy.trans_le ht.1) ht.2)
  have h2 := hM x (abs_le.1 hx)
  have h3 : 1 ≤ √(a / y) := Real.one_le_sqrt.2 ((one_le_div hy).2 hya)
  have h4 : Real.log a - Real.log y ≤ 2 * √(a / y) := by
    have h5 := Real.log_le_sub_one_of_pos (show 0 < √(a / y) by linarith)
    rw [Real.log_sqrt (by positivity), Real.log_div ha.ne' hy.ne'] at h5
    linarith
  have h6 : ‖h (x + y * Complex.I)‖ ≤ ‖h (x + a * Complex.I)‖ + ‖h (x + a * Complex.I) - h (x + y * Complex.I)‖ := by
    have := norm_sub_norm_le (h (x + y * Complex.I)) (h (x + a * Complex.I))
    rw [norm_sub_rev] at this
    linarith
  have e : (M + 8) * √a / √y = (M + 8) * √(a / y) := by rw [Real.sqrt_div ha.le]; ring
  rw [e]
  have h7 := mul_le_mul_of_nonneg_left h3 hM0
  linarith

/-- **Step 2**: the oscillation of a primitive `A` of `h` near the axis -/
theorem primitive_osc {a C : ℝ} (hC : 0 ≤ C) {h A : ℂ → ℂ}
    (hh : ∀ x y : ℝ, |x| ≤ a → 0 < y → y ≤ a → ‖h (x + y * Complex.I)‖ ≤ C / √y)
    (hA : ∀ z ∈ halfDisk (4 * a), HasDerivAt A (h z) z) {δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a) {x x' y y' : ℝ} (hx : |x| ≤ a) (hx' : |x'| ≤ a)
    (hy : 0 < y) (hyδ : y ≤ δ) (hy' : 0 < y') (hyδ' : y' ≤ δ) (hxx : |x - x'| ≤ 2 * δ) :
    ‖A (x + y * Complex.I) - A (x' + y' * Complex.I)‖ ≤ 6 * C * √δ := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  -- up to the height `δ`
  have up : ∀ x y : ℝ, |x| ≤ a → 0 < y → y ≤ δ → ‖A (x + δ * Complex.I) - A (x + y * Complex.I)‖ ≤ 2 * C * √δ := by
    intro x y hx hy hyδ
    have h1 := growth (f := fun t : ℝ => A (x + t * Complex.I)) (B := fun t => 2 * C * √t) (B' := fun t => 2 * C * (1 / (2 * √t))) hyδ
      (fun t ht => hasDerivAt_vertical (hA _ (mem_halfDisk hx (hy.trans_le ht.1) (ht.2.trans hδa))))
      (fun t ht => (Real.hasDerivAt_sqrt (hy.trans_le ht.1).ne').const_mul _)
      (fun t ht => by
        rw [norm_mul, Complex.norm_I, mul_one]
        refine (hh x t hx (hy.trans_le ht.1) (ht.2.trans hδa)).trans (le_of_eq ?_)
        have := Real.sqrt_pos.2 (hy.trans_le ht.1)
        field_simp)
    have h2 : 0 ≤ 2 * C * √y := by positivity
    linarith
  -- at the height `δ`
  have hor : ‖A (x + δ * Complex.I) - A (x' + δ * Complex.I)‖ ≤ C / √δ * |x - x'| :=
    (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => A (t + δ * Complex.I))
      (fun t ht => (hasDerivAt_horizontal (hA _ (mem_halfDisk (abs_le.2 ht) hδ hδa))).hasDerivWithinAt)
      (fun t ht => hh t δ (abs_le.2 ht) hδ hδa) (abs_le.1 hx') (abs_le.1 hx)
  have hor' : C / √δ * |x - x'| ≤ 2 * C * √δ := by
    refine (mul_le_mul_of_nonneg_left hxx (by positivity)).trans (le_of_eq ?_)
    have := Real.mul_self_sqrt hδ.le
    field_simp
    nlinarith
  have u1 := up x y hx hy hyδ
  have u2 := up x' y' hx' hy' hyδ'
  have e : A (x + y * Complex.I) - A (x' + y' * Complex.I)
      = -(A (x + δ * Complex.I) - A (x + y * Complex.I)) + (A (x + δ * Complex.I) - A (x' + δ * Complex.I))
        + (A (x' + δ * Complex.I) - A (x' + y' * Complex.I)) := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

/-- the open upper half of the box -/
def upBox (a : ℝ) : Set ℂ := {z | |z.re| < a ∧ 0 < z.im ∧ z.im < a}

theorem isOpen_upBox (a : ℝ) : IsOpen (upBox a) := by
  have h1 : IsOpen {z : ℂ | |z.re| < a} := isOpen_lt Complex.continuous_re.abs continuous_const
  have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3 : IsOpen {z : ℂ | z.im < a} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter h3)

theorem upBox_subset (a : ℝ) : upBox a ⊆ halfDisk (4 * a) := by
  rintro z ⟨h1, h2, h3⟩
  have := mem_halfDisk h1.le h2 h3.le
  rwa [Complex.re_add_im] at this

/-- the vertical way to a point of the axis -/
theorem tendsto_down {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : |x| < a) :
    Tendsto (fun t : ℝ => (x + t * Complex.I : ℂ)) (𝓝[>] 0) (𝓝[upBox a] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => (x + t * Complex.I : ℂ)) := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with t h1 h2
    refine ⟨by simpa using hx, by simpa using h1, by simpa using h2⟩

theorem mem_closure_upBox {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : |x| < a) : (x : ℂ) ∈ closure (upBox a) := by
  have h := tendsto_down ha hx
  exact mem_closure_of_tendsto (h.mono_right nhdsWithin_le_nhds) (tendsto_nhdsWithin_iff.1 h).2

/-- the primitive has a limit at each point of the axis -/
theorem primitive_limit {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {h A : ℂ → ℂ}
    (hh : ∀ x y : ℝ, |x| ≤ a → 0 < y → y ≤ a → ‖h (x + y * Complex.I)‖ ≤ C / √y)
    (hA : ∀ z ∈ halfDisk (4 * a), HasDerivAt A (h z) z) {x : ℝ} (hx : |x| < a) : ∃ l, Tendsto A (𝓝[upBox a] (x : ℂ)) (𝓝 l) := by
  have hne : (𝓝[upBox a] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_upBox ha hx)
  apply cauchy_iff_exists_le_nhds.1
  rw [Metric.cauchy_iff]
  refine ⟨hne.map A, fun ε hε => ?_⟩
  set δ := min a ((ε / (6 * C + 1)) ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min ha (by positivity)
  have hδs : 6 * C * √δ < ε := by
    have h1 : √δ ≤ ε / (6 * C + 1) := by
      rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * C by positivity)
    have h3 : 6 * C * (ε / (6 * C + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨A '' (ball (x : ℂ) δ ∩ upBox a), image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ0))
    self_mem_nhdsWithin), ?_⟩
  have hball : ∀ z ∈ ball (x : ℂ) δ ∩ upBox a, |z.re - x| ≤ δ ∧ z.im ≤ δ := by
    rintro z ⟨h1, h2⟩
    rw [mem_ball, dist_eq_norm] at h1
    have h3 := Complex.abs_re_le_norm (z - x)
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - x))
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h3 h4
    exact ⟨by linarith, by linarith⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨z1, z2⟩ := hball z hz
  obtain ⟨w1, w2⟩ := hball w hw
  have := primitive_osc hC hh hA hδ0 (min_le_left _ _) hz.2.1.le hw.2.1.le hz.2.2.1 z2 hw.2.2.1 w2 (by
    have := abs_sub_le z.re x w.re
    rw [abs_sub_comm x] at this
    linarith)
  rw [Complex.re_add_im, Complex.re_add_im] at this
  rw [dist_eq_norm]
  linarith

/-! ### steps 3 and 4 -/

/-- **Boundary reflection**, for a half disk on which already `|F| > 1/2` -/
theorem boundary_reflection_aux {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (halfDisk (4 * a)))
    (hF1 : ∀ z ∈ halfDisk (4 * a), ‖F z‖ < 1) (hF2 : ∀ z ∈ halfDisk (4 * a), 1 / 2 < ‖F z‖)
    (hb : ∀ x : ℝ, |x| < a → Tendsto (fun z => ‖F z‖) (𝓝[halfDisk (4 * a)] (x : ℂ)) (𝓝 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (box a) ∧
      (∀ z ∈ box a, 0 < z.im → F z = Complex.exp (Complex.I * G z) ∧ 0 < (G z).im) ∧
      (∀ z ∈ box a, G (conj z) = conj (G z)) ∧
      ∀ x : ℝ, |x| < a → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re := by
  have hDo := isOpen_halfDisk (4 * a)
  have hDc := convex_halfDisk (4 * a)
  have hz₁ : ((0 : ℝ) + a * Complex.I : ℂ) ∈ halfDisk (4 * a) := mem_halfDisk (by simpa using ha.le) ha le_rfl
  have hF0 : ∀ z ∈ halfDisk (4 * a), F z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith [hF2 z hz])
  obtain ⟨h, hh⟩ := exists_log hDo hDc hz₁ hF hF0
  obtain ⟨C, hC, hhC⟩ := log_growth ha hF hF1 hF2 fun z hz => (hh z hz).1
  obtain ⟨A, hA'⟩ := hDc.exists_forall_hasDerivWithinAt (f := h) fun z hz => (hh z hz).1.differentiableAt.differentiableWithinAt
  have hA : ∀ z ∈ halfDisk (4 * a), HasDerivAt A (h z) z := fun z hz => (hA' z hz).hasDerivAt (hDo.mem_nhds hz)
  have hre : ∀ z ∈ halfDisk (4 * a), Real.exp (h z).re = ‖F z‖ := fun z hz => by rw [← (hh z hz).2, Complex.norm_exp]
  -- the continuous extension of `A`
  set A₁ := extendFrom (upBox a) A with hA₁
  have hlim := fun (x : ℝ) (hx : |x| < a) => primitive_limit ha hC hhC hA hx
  have hAc : ∀ z ∈ upBox a, Tendsto A (𝓝[upBox a] z) (𝓝 (A z)) := fun z hz =>
    (hA z (upBox_subset a hz)).continuousAt.continuousWithinAt
  have hA₁W : ∀ z ∈ upBox a, A₁ z = A z := fun z hz => extendFrom_eq (subset_closure hz) (hAc z hz)
  have hcase : ∀ z ∈ box a ∩ {z | 0 ≤ z.im}, z ∈ upBox a ∨ ∃ x : ℝ, |x| < a ∧ z = x := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    rcases (show 0 ≤ z.im from h3).lt_or_eq with h4 | h4
    · exact Or.inl ⟨h1, h4, (le_abs_self _).trans_lt h2⟩
    · exact Or.inr ⟨z.re, h1, Complex.ext (by simp) (by simpa using h4.symm)⟩
  have hA₁c : ContinuousOn A₁ (box a ∩ {z | 0 ≤ z.im}) := by
    apply continuousOn_extendFrom
    · intro z hz
      rcases hcase z hz with h1 | ⟨x, hx, rfl⟩
      · exact subset_closure h1
      · exact mem_closure_upBox ha hx
    · intro z hz
      rcases hcase z hz with h1 | ⟨x, hx, rfl⟩
      · exact ⟨_, hAc z h1⟩
      · exact hlim x hx
  have hA₁lim : ∀ x : ℝ, |x| < a → Tendsto A (𝓝[upBox a] (x : ℂ)) (𝓝 (A₁ x)) := fun x hx =>
    tendsto_extendFrom (hlim x hx)
  -- step 3: the real part of `A` is constant on the axis
  have hU : ∀ x₀ ∈ Ioo (-a) a, HasDerivAt (fun x : ℝ => (A₁ x).re) 0 x₀ := by
    intro x₀ hx₀
    have hx₀a : |x₀| < a := abs_lt.2 hx₀
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    -- near `x₀` the real part of `h` is small
    have ev : ∀ᶠ z in 𝓝[halfDisk (4 * a)] (x₀ : ℂ), |(h z).re| < ε := by
      have h1 : Tendsto (fun z => |Real.log ‖F z‖|) (𝓝[halfDisk (4 * a)] (x₀ : ℂ)) (𝓝 0) := by
        have := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hb x₀ hx₀a)).abs
        simpa using this
      filter_upwards [h1.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with z h2 h3
      rwa [← hre z h3, Real.log_exp] at h2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ev
    have near : ∀ x ∈ Ioo (-a) a ∩ ball x₀ (r / 2), |(A₁ x).re - (A₁ x₀).re| ≤ ε * |x - x₀| := by
      rintro x hx
      have hr2 : 0 < min (r / 2) a := lt_min (by linarith) ha
      -- at each small height
      have hyy : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), |(A (x + y * Complex.I)).re - (A (x₀ + y * Complex.I)).re| ≤ ε * |x - x₀| := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr2)] with y hy0 hy1
        have hy0 : 0 < y := hy0
        have hy1 : y < min (r / 2) a := hy1
        have hmem : ∀ t ∈ Ioo (-a) a ∩ ball x₀ (r / 2), (t + y * Complex.I : ℂ) ∈ halfDisk (4 * a) := fun t ht =>
          mem_halfDisk (abs_lt.2 ht.1).le hy0 (hy1.le.trans (min_le_right _ _))
        refine ((convex_Ioo (-a) a).inter (convex_ball x₀ (r / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t : ℝ => (A (t + y * Complex.I)).re) (f' := fun t : ℝ => (h (t + y * Complex.I)).re) (fun t ht => ?_)
          (fun t ht => ?_) ⟨hx₀, mem_ball_self (by linarith)⟩ hx
        · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_horizontal (hA _ (hmem t ht)))).hasDerivWithinAt
        · refine le_of_lt (hball ⟨?_, hmem t ht⟩)
          rw [mem_ball, dist_eq_norm]
          have h1 : (t + y * Complex.I - x₀ : ℂ) = ((t - x₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
          have h2 : |t - x₀| < r / 2 := by simpa [Real.dist_eq] using ht.2
          rw [h1]
          refine (norm_add_le _ _).trans_lt ?_
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hy0]
          linarith [min_le_left (r / 2) a]
      have l1 := (hA₁lim x (abs_lt.2 hx.1)).comp (tendsto_down ha (abs_lt.2 hx.1))
      have l2 := (hA₁lim x₀ hx₀a).comp (tendsto_down ha hx₀a)
      have l3 := (((Complex.continuous_re.tendsto _).comp l1).sub ((Complex.continuous_re.tendsto _).comp l2)).abs
      exact le_of_tendsto l3 hyy
    filter_upwards [(isOpen_Ioo.inter isOpen_ball).mem_nhds (⟨hx₀, mem_ball_self (by linarith)⟩ : x₀ ∈ Ioo (-a) a ∩ ball x₀ (r / 2))]
      with x hx
    simpa using near x hx
  have h0a : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  have hconst : ∀ x : ℝ, |x| < a → (A₁ x).re = (A₁ (0:ℝ)).re := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun t ht => (hU t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hU t ht).deriv) (abs_lt.1 hx) h0a
  -- step 4: reflection
  set c : ℂ := (((A₁ (0:ℝ)).re : ℝ) : ℂ) with hc
  set B : ℂ → ℂ := fun z => -Complex.I * (A₁ z - c) with hB
  have hBox : IsOpen (box a) := isOpen_box a
  have hsym : ∀ z ∈ box a, conj z ∈ box a := fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hBr : ∀ z ∈ box a, z.im = 0 → (B z).im = 0 := by
    intro z hz h0
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h0)
    have h1 := hconst z.re hz.1
    rw [← e] at h1
    simp only [hB, hc, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [h1]; ring
  have hBd : ∀ z ∈ upBox a, HasDerivAt B (-Complex.I * h z) z := by
    intro z hz
    have h1 := ((hA z (upBox_subset a hz)).sub_const c).const_mul (-Complex.I)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_upBox a).mem_nhds hz] with w hw
    simp only [hB, hA₁W w hw]
  have hup : ∀ z ∈ box a, 0 < z.im → z ∈ upBox a := fun z hz h1 => ⟨hz.1, h1, (le_abs_self _).trans_lt hz.2⟩
  have hR : DifferentiableOn ℂ (reflect B) (box a) :=
    reflect_differentiableOn hBox hsym ((hA₁c.sub continuousOn_const).const_smul (-Complex.I))
      (fun z hz => (hBd z (hup z hz.1 hz.2)).differentiableAt.differentiableWithinAt) hBr
  have hG : DifferentiableOn ℂ (deriv (reflect B)) (box a) := hR.deriv hBox
  have hGup : ∀ z ∈ upBox a, deriv (reflect B) z = -Complex.I * h z := by
    intro z hz
    refine ((hBd z hz).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(isOpen_upBox a).mem_nhds hz] with w hw
    exact reflect_of_nonneg B hw.2.1.le
  have hGexp : ∀ z ∈ box a, 0 < z.im → F z = Complex.exp (Complex.I * deriv (reflect B) z) ∧ 0 < (deriv (reflect B) z).im := by
    intro z hz h1
    have hzW := hup z hz h1
    have hzD := upBox_subset a hzW
    rw [hGup z hzW]
    constructor
    · rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, (hh z hzD).2]
    · have h2 := hF1 z hzD
      rw [← hre z hzD, Real.exp_lt_one_iff] at h2
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
      linarith
  have hGs : ∀ z ∈ box a, deriv (reflect B) (conj z) = conj (deriv (reflect B) z) := by
    intro z hz
    have h1 : (conj ∘ reflect B ∘ conj) =ᶠ[𝓝 z] reflect B := by
      filter_upwards [hBox.mem_nhds hz] with w hw
      show conj (reflect B (conj w)) = reflect B w
      rw [reflect_conj (hBr w hw), Complex.conj_conj]
    have h2 := h1.deriv_eq
    rw [deriv_conj_conj] at h2
    rw [← h2]
    exact (Complex.conj_conj _).symm
  refine ⟨deriv (reflect B), hG, hGexp, hGs, fun x hx => ?_⟩
  have hxb : (x : ℂ) ∈ box a := ⟨by simpa using hx, by simpa using ha⟩
  have h0 : (deriv (reflect B) (x : ℂ)).im = 0 := by
    have := hGs x hxb
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine ⟨h0, deriv_pos_of_upper (hG.analyticAt (hBox.mem_nhds hxb)) h0 ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hBox.mem_nhds hxb)] with z h1 h2
  exact (hGexp z h2 h1).2

/-- **The boundary reflection theorem.**  `F` is holomorphic on the upper half disk of radius `ρ`, `|F| < 1`, and `|F| → 1` at each point of the open
diameter.  Then there are `a > 0` and `G`, holomorphic in the square `|Re z|, |Im z| < a`, with `F = e^{iG}` and `Im G > 0` in its upper
half, `G(z̄) = conj G(z)`, and `G` real with `G' > 0` on the axis. -/
theorem boundary_reflection {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (halfDisk ρ))
    (hF1 : ∀ z ∈ halfDisk ρ, ‖F z‖ < 1)
    (hb : ∀ x : ℝ, |x| < ρ → Tendsto (fun z => ‖F z‖) (𝓝[halfDisk ρ] (x : ℂ)) (𝓝 1)) :
    ∃ a > 0, 4 * a ≤ ρ ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (box a) ∧
      (∀ z ∈ box a, 0 < z.im → F z = Complex.exp (Complex.I * G z) ∧ 0 < (G z).im) ∧
      (∀ z ∈ box a, G (conj z) = conj (G z)) ∧
      ∀ x : ℝ, |x| < a → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re := by
  have h0 := (hb 0 (by simpa using hρ)).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h0
  set a := min r ρ / 4 with ha
  have ha0 : 0 < a := by have := lt_min hr hρ; positivity
  have h4 : 4 * a = min r ρ := by rw [ha]; ring
  have haρ : 4 * a ≤ ρ := h4.le.trans (min_le_right _ _)
  have hsub : halfDisk (4 * a) ⊆ halfDisk ρ := fun z hz => ⟨hz.1.trans_le haρ, hz.2⟩
  refine ⟨a, ha0, haρ, boundary_reflection_aux ha0 (hF.mono hsub) (fun z hz => hF1 z (hsub hz)) (fun z hz => ?_) fun x hx => ?_⟩
  · refine hball ⟨?_, hsub hz⟩
    rw [Complex.ofReal_zero, mem_ball_zero_iff]
    exact hz.1.trans_le (h4.le.trans (min_le_left _ _))
  · exact (hb x (by linarith)).mono_left (nhdsWithin_mono _ hsub)

end RoundLean
