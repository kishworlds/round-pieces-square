/-
The functions `f_k`: continuity on the closed strip and derivative in the open strip, the comparison of `f_k` and `f_{k+1}` on the line
between two strips, and the direction of `f_0` on the real axis.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import RoundLean.FlatSurface.BranchFactors

open Set Filter Topology ComplexConjugate

namespace RoundLean.Surface

variable {m M : ℕ} {p : Param m M} {k : ℕ}

/-! ### continuity of the powers up to the real axis -/

theorem powUp_zero {α : ℝ} (hα : 0 < α) : powUp α 0 = 0 := by
  rw [powUp, Complex.zero_cpow (by exact_mod_cast hα.ne')]

theorem powUp_continuousWithinAt (α : ℝ) {z : ℂ} (h : z ≠ 0 ∨ 0 < α) (him : 0 ≤ z.im) :
    ContinuousWithinAt (powUp α) {z | 0 ≤ z.im} z := by
  by_cases h0 : z = 0
  · subst h0
    have hα := h.resolve_left (by simp)
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, powUp_zero hα, tendsto_zero_iff_norm_tendsto_zero]
    have : Continuous fun z : ℂ => ‖z‖ ^ α := continuous_norm.rpow_const fun _ => .inr hα.le
    have h1 := this.tendsto 0
    simp only [norm_zero, Real.zero_rpow hα.ne'] at h1
    refine h1.congr fun z => ?_
    rw [powUp, Complex.norm_cpow_real]
  · by_cases hs : z ∈ Complex.slitPlane
    · exact ((powUp_powFn α).smooth 0 z hs).continuousAt.continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      have hre : z.re < 0 := lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)
      have h1 := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre hs.2).mul_const (α : ℂ)
      refine (h1.cexp).congr_of_eventuallyEq ?_ (by rw [powUp, Complex.cpow_def_of_ne_zero h0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with w hw
      rw [powUp, Complex.cpow_def_of_ne_zero hw]

theorem powDn_continuousWithinAt (α : ℝ) {z : ℂ} (h : z ≠ 0 ∨ 0 < α) (him : z.im ≤ 0) :
    ContinuousWithinAt (powDn α) {z | z.im ≤ 0} z := by
  have h1 := powUp_continuousWithinAt α (z := conj z) (by simpa using h) (by simpa using him)
  have h2 : MapsTo (fun z : ℂ => conj z) {z | z.im ≤ 0} {z | 0 ≤ z.im} := fun z hz => by
    show 0 ≤ (conj z).im
    rw [Complex.conj_im]; exact neg_nonneg.2 hz
  have h3 := h1.comp (f := fun z : ℂ => conj z) Complex.continuous_conj.continuousWithinAt h2
  exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt h3

theorem fac_continuousWithinAt (hp : IsParam p) {z : ℂ} (hz : z ∈ stripT p k) (hx : ∀ j, z ≠ p.1 j) (i : Fin m ⊕ Fin M ⊕ Fin M) :
    ContinuousWithinAt (fun z => fac k i (z - node i p)) (stripT p k) z := by
  have hs : ContinuousWithinAt (fun z : ℂ => z - node i p) (stripT p k) z := (continuous_id.sub continuous_const).continuousWithinAt
  have up : ∀ α : ℝ, (z - node i p ≠ 0 ∨ 0 < α) → (∀ w ∈ stripT p k, 0 ≤ (w - node i p).im) →
      ContinuousWithinAt (fun z => powUp α (z - node i p)) (stripT p k) z := fun α h1 h2 =>
    ContinuousWithinAt.comp (g := powUp α) (f := fun z => z - node i p) (t := {z | 0 ≤ z.im}) (powUp_continuousWithinAt α h1 (h2 z hz)) hs
      fun w hw => h2 w hw
  have dn : ∀ α : ℝ, (z - node i p ≠ 0 ∨ 0 < α) → (∀ w ∈ stripT p k, (w - node i p).im ≤ 0) →
      ContinuousWithinAt (fun z => powDn α (z - node i p)) (stripT p k) z := fun α h1 h2 =>
    ContinuousWithinAt.comp (g := powDn α) (f := fun z => z - node i p) (t := {z | z.im ≤ 0}) (powDn_continuousWithinAt α h1 (h2 z hz)) hs
      fun w hw => h2 w hw
  rcases i with j | l | l
  · refine up _ (.inl (sub_ne_zero.2 (hx j))) fun w hw => ?_
    simpa [node] using hw.1
  · by_cases h : (l : ℕ) < k
    · simp only [fac, ite_eq_left h]
      refine up _ (.inr (by norm_num)) fun w hw => ?_
      simpa [node] using (hw.2 l).1 h
    · simp only [fac, ite_eq_right h]
      refine dn _ (.inr (by norm_num)) fun w hw => ?_
      simpa [node] using (hw.2 l).2 (not_lt.1 h)
  · refine up _ (.inr (by norm_num)) fun w hw => ?_
    have h1 := hp.pos l
    have h2 := hw.1
    simp only [node, Complex.sub_im, Complex.conj_im]
    linarith

/-- `f_k` is continuous on the closed strip, off the nodes -/
theorem fk_continuousWithinAt (hp : IsParam p) {z : ℂ} (hz : z ∈ stripT p k) (hx : ∀ j, z ≠ p.1 j) :
    ContinuousWithinAt (fk p k) (stripT p k) z := by
  have e : fk p k = fun z => p.2.2 * ∏ i, fac k i (z - node i p) := funext fun z => fk_eq p k z
  rw [e]
  exact continuousWithinAt_const.mul (tendsto_finsetProd _ fun i _ => fac_continuousWithinAt hp hz hx i)

/-! ### derivatives -/

/-- the derivative of a product of functions with known logarithmic derivatives -/
theorem prod_hasDerivAt {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (s : Finset ι) {g : ι → 𝕜 → ℂ} {l : ι → ℂ}
    {z : 𝕜} (h : ∀ i ∈ s, HasDerivAt (g i) (g i z * l i) z) :
    HasDerivAt (fun z => ∏ i ∈ s, g i z) ((∏ i ∈ s, g i z) * ∑ i ∈ s, l i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self _ _)).fun_mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    ring

theorem powUp_hasDerivAt (α : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) : HasDerivAt (powUp α) (powUp α z * (α / z)) z := by
  have h := (hasDerivAt_id z).cpow_const (c := (α : ℂ)) hz
  refine h.congr_deriv ?_
  have h0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  simp only [id, mul_one, powUp]
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  field_simp

theorem conj_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : conj z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simpa using hz

theorem powDn_hasDerivAt (α : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) : HasDerivAt (powDn α) (powDn α z * (α / z)) z := by
  have h := (powUp_hasDerivAt α (conj_mem_slitPlane hz)).conj_conj
  rw [Complex.conj_conj] at h
  refine h.congr_deriv ?_
  simp [powDn, powUp]

theorem fac_hasDerivAt (k : ℕ) (i : Fin m ⊕ Fin M ⊕ Fin M) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fac k i) (fac k i z * (expo i / z)) z := by
  rcases i with j | l | l
  · exact powUp_hasDerivAt _ hz
  · simp only [fac, expo]
    split_ifs
    · exact powUp_hasDerivAt _ hz
    · exact powDn_hasDerivAt _ hz
  · exact powUp_hasDerivAt _ hz

/-- the logarithmic derivative `L` of `f_k` (the same for all `k`) -/
noncomputable def logD (p : Param m M) (z : ℂ) : ℂ := ∑ i, (expo i : ℂ) / (z - node i p)

/-- `f_k` is holomorphic on the open strip -/
theorem fk_hasDerivAt (hp : IsParam p) {z : ℂ} (hz : z ∈ stripS p k) : HasDerivAt (fk p k) (fk p k z * logD p z) z := by
  have e : fk p k = fun z => p.2.2 * ∏ i, fac k i (z - node i p) := funext fun z => fk_eq p k z
  have h := (prod_hasDerivAt Finset.univ (g := fun i z => fac k i (z - node i p)) (l := fun i => (expo i : ℂ) / (z - node i p))
    (z := z) fun i _ => by
      have h1 : HasDerivAt (fun z => z - node i p) 1 z := (hasDerivAt_id z).sub_const _
      exact ((fac_hasDerivAt k i (mem_slit_of_im (strip_im_ne hp hz i))).comp z h1).congr_deriv (mul_one _)).const_mul
    (p.2.2 : ℂ)
  rw [e]
  refine h.congr_deriv ?_
  rw [logD]; ring

/-! ### absolute value -/

theorem norm_fk' (hp : IsParam p) (k : ℕ) (z : ℂ) : ‖fk p k z‖ = p.2.2 * ∏ i, ‖z - node i p‖ ^ expo i := by
  apply Complex.ofReal_injective
  rw [norm_fk hp.c]
  simp only [facAbs, powAbs]
  push_cast
  rfl

theorem fk_ne_zero (hp : IsParam p) {z : ℂ} (hz : ∀ i, z ≠ node i p) : fk p k z ≠ 0 := by
  rw [← norm_pos_iff, norm_fk' hp]
  exact mul_pos hp.c (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i))) _)

/-! ### the jump across a horizontal line -/

theorem powUp_ofReal_neg (α : ℝ) {r : ℝ} (hr : r < 0) : powUp α r = ((|r| ^ α : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * α) := by
  have h : (-(r : ℂ)) = ((|r| : ℝ) : ℂ) := by rw [abs_of_neg hr]; push_cast; rfl
  rw [powUp, Complex.ofReal_cpow_of_nonpos hr.le, h, ← Complex.ofReal_cpow (abs_nonneg r)]

theorem powUp_ofReal_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : powUp α r = ((|r| ^ α : ℝ) : ℂ) := by
  rw [powUp, ← Complex.ofReal_cpow hr, abs_of_nonneg hr]

theorem powDn_ofReal (α r : ℝ) : powDn α r = conj (powUp α r) := by rw [powDn, Complex.conj_ofReal, powUp]

theorem conj_exp_half : zeta * conj (Complex.exp (Real.pi * Complex.I * ((1 / 6 : ℝ) : ℂ))) =
    Complex.exp (Real.pi * Complex.I * ((1 / 6 : ℝ) : ℂ)) := by
  rw [zeta_exp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem sub_eq_ofReal {z a : ℂ} (h : z.im = a.im) : z - a = ((z.re - a.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [h]

/-- `f_k` and `f_{k+1}` agree on the line between the strips, to the right of `a_{l+1}` -/
theorem fk_line_right (l₀ : Fin M) {z : ℂ} (him : z.im = (p.2.1 l₀).im) (hre : (p.2.1 l₀).re ≤ z.re) :
    fk p (l₀ + 1) z = fk p l₀ z := by
  simp only [fk]
  congr 2
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases eq_or_ne l l₀ with h | h
  · subst h
    rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), sub_eq_ofReal him, powDn_ofReal,
      powUp_ofReal_nonneg _ (sub_nonneg.2 hre), Complex.conj_ofReal]
  · have h1 : (l : ℕ) ≠ l₀ := fun h' => h (Fin.ext h')
    by_cases h2 : (l : ℕ) < l₀
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- they differ by a factor `ζ` on the line between the strips, to the left of `a_{l+1}` -/
theorem fk_line_left (l₀ : Fin M) {z : ℂ} (him : z.im = (p.2.1 l₀).im) (hre : z.re < (p.2.1 l₀).re) :
    fk p (l₀ + 1) z = zeta * fk p l₀ z := by
  have h : (∏ l : Fin M, if (l : ℕ) < l₀ + 1 then powUp (1 / 6) (z - p.2.1 l) else powDn (1 / 6) (z - p.2.1 l)) =
      zeta * ∏ l : Fin M, if (l : ℕ) < l₀ then powUp (1 / 6) (z - p.2.1 l) else powDn (1 / 6) (z - p.2.1 l) := by
    have h1 : zeta = ∏ l : Fin M, if l = l₀ then zeta else 1 := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rcases eq_or_ne l l₀ with h | h
    · subst h
      rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), ite_eq_left rfl, sub_eq_ofReal him, powDn_ofReal,
        powUp_ofReal_neg _ (sub_neg.2 hre), map_mul, Complex.conj_ofReal, mul_left_comm, conj_exp_half]
    · have h1 : (l : ℕ) ≠ l₀ := fun h' => h (Fin.ext h')
      rw [ite_eq_right h, one_mul]
      by_cases h2 : (l : ℕ) < l₀
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  simp only [fk, h]
  ring

/-! ### the real axis -/

theorem zeta_ne : zeta ≠ 0 := by rw [zeta_exp]; exact Complex.exp_ne_zero _

theorem powUp_third_neg {r : ℝ} (hr : r < 0) : powUp (-(1 / 3)) r = zeta⁻¹ * ((|r| ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) := by
  rw [powUp_ofReal_neg _ hr, mul_comm, zeta_exp, ← Complex.exp_neg]
  congr 2
  push_cast; ring

/-- on the real axis `f_0` has the direction `ζ^{-n}`, where `n` is the number of the `x_j` to the right -/
theorem fk_real (p : Param m M) (hc : 0 < p.2.2) (r : ℝ) :
    fk p 0 r = zeta⁻¹ ^ (Finset.univ.filter fun j => r < p.1 j).card * ((‖fk p 0 r‖ : ℝ) : ℂ) := by
  have h1 : ∀ j, powUp (-(1 / 3)) ((r : ℂ) - p.1 j) =
      (if r < p.1 j then zeta⁻¹ else 1) * ((‖powUp (-(1 / 3)) ((r : ℂ) - p.1 j)‖ : ℝ) : ℂ) := by
    intro j
    have e : (r : ℂ) - p.1 j = ((r - p.1 j : ℝ) : ℂ) := by push_cast; rfl
    rw [e, norm_powUp, powAbs, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · exact powUp_third_neg (sub_neg.2 h)
    · rw [one_mul]; exact powUp_ofReal_nonneg _ (sub_nonneg.2 (not_lt.1 h))
  have h2 : ∀ l, powDn (1 / 6) ((r : ℂ) - p.2.1 l) * powUp (1 / 6) ((r : ℂ) - conj (p.2.1 l)) =
      ((‖powDn (1 / 6) ((r : ℂ) - p.2.1 l)‖ * ‖powUp (1 / 6) ((r : ℂ) - conj (p.2.1 l))‖ : ℝ) : ℂ) := by
    intro l
    have e : powDn (1 / 6) ((r : ℂ) - p.2.1 l) = conj (powUp (1 / 6) ((r : ℂ) - conj (p.2.1 l))) := by
      rw [powDn, powUp, map_sub, Complex.conj_ofReal]
    rw [e, RCLike.norm_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, pow_two]
  have e : ∀ z : ℂ, fk p 0 z = p.2.2 * (∏ j, powUp (-(1 / 3)) (z - p.1 j)) *
      ∏ l, (powDn (1 / 6) (z - p.2.1 l) * powUp (1 / 6) (z - conj (p.2.1 l))) := by
    intro z
    simp only [fk, Nat.not_lt_zero, ite_false, Finset.prod_mul_distrib, mul_assoc]
  have h3 : ‖fk p 0 r‖ = p.2.2 * (∏ j, ‖powUp (-(1 / 3)) ((r : ℂ) - p.1 j)‖) *
      ∏ l, (‖powDn (1 / 6) ((r : ℂ) - p.2.1 l)‖ * ‖powUp (1 / 6) ((r : ℂ) - conj (p.2.1 l))‖) := by
    rw [e]
    simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg hc.le]
  rw [h3, e, Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_congr rfl fun l _ => h2 l, Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  push_cast
  ring

end RoundLean.Surface
