/-
Integrals of `f` along an edge depend smoothly on the parameters, although the integrand is singular at the ends of the edge.
The edge is straightened to [0,1]; the factors `t^α (1-t)^β` do not depend on the parameters and go into the measure.
`stepJ0` is the integral `J_0` (exponents -1/3 and 1/6), `stepJ` the integrals `J_1, …, J_{M-1}` (1/6 and 1/6), `wallLen` the lengths
`ℓ_2, …, ℓ_m` of the bounded walls (-1/3 and -1/3).
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory Set Filter Topology

namespace RoundLean.Surface

/-! ### the weight -/

/-- the weight `t^α (1-t)^β` -/
noncomputable def wt (α β t : ℝ) : ℝ := t ^ α * (1 - t) ^ β

theorem wt_nonneg {α β t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ wt α β t :=
  mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (sub_nonneg.2 h1) _)

theorem wt_measurable (α β : ℝ) : Measurable (wt α β) := by unfold wt; fun_prop

theorem wt_intervalIntegrable {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : IntervalIntegrable (wt α β) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := ((α + 1 : ℝ) : ℂ)) (v := ((β + 1 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)).norm
  refine h.congr ?_
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have e1 : ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) := by push_cast; ring
  have e2 : ((β + 1 : ℝ) : ℂ) - 1 = (β : ℂ) := by push_cast; ring
  have e3 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  simp only [e1, e2, e3, norm_mul, Complex.norm_cpow_real, Complex.norm_real]
  rw [Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (sub_nonneg.2 ht.2), wt]

/-- the weight as a measure -/
noncomputable def wtMeas (α β : ℝ) : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (wt α β t)

theorem wtMeas_ne_top {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : wtMeas α β (Ioc 0 1) ≠ ⊤ := by
  rw [wtMeas, withDensity_apply _ measurableSet_Ioc]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (wt_intervalIntegrable hα hβ)).lintegral_lt_top.ne

theorem integral_wtMeas {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α β : ℝ) (g : ℝ → F) :
    ∫ t in Ioc 0 1, g t ∂wtMeas α β = ∫ t in (0 : ℝ)..1, wt α β t • g t := by
  rw [wtMeas, setIntegral_withDensity_eq_setIntegral_toReal_smul (wt_measurable α β).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [ENNReal.toReal_ofReal (wt_nonneg ht.1.le ht.2)]

section weighted

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- an integral over [0,1] with the weight `t^α (1-t)^β` is as smooth in the parameters as the rest of the integrand -/
theorem weighted_contDiffOn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ∞} {u : Set E} (hu : IsOpen u) {H : E → ℝ → F}
    (hH : ContDiffOn ℝ n H.uncurry (u ×ˢ Icc 0 1)) : ContDiffOn ℝ n (fun p => ∫ t in (0 : ℝ)..1, wt α β t • H p t) u := by
  simp only [← integral_wtMeas]
  exact hH.parametric_integral hu isCompact_Icc Ioc_subset_Icc_self (wtMeas_ne_top hα hβ)

/-- and its derivative is the integral of the derivative -/
theorem weighted_hasFDerivAt {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {u : Set E} {H : E → ℝ → F} {p₀ : E} (hu : u ∈ 𝓝 p₀)
    (hH : ContDiffOn ℝ 1 H.uncurry (u ×ˢ Icc 0 1)) :
    HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, wt α β t • H p t)
      (∫ t in (0 : ℝ)..1, wt α β t • fderiv ℝ (fun p => H p t) p₀) p₀ := by
  simp only [← integral_wtMeas]
  exact hasFDerivAt_integral_of_contDiffOn hu isCompact_Icc (wtMeas_ne_top hα hβ) Ioc_subset_Icc_self hH

theorem weighted_integrable {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {g : ℝ → F} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t => wt α β t • g t) volume 0 1 :=
  (wt_intervalIntegrable hα hβ).smul_continuousOn (by rwa [uIcc_of_le zero_le_one])

end weighted

/-! ### the powers -/

/-- `φ` behaves like the power `α`: homogeneous for nonnegative factors, smooth on `G` -/
structure PowFn (φ : ℂ → ℂ) (α : ℝ) (G : Set ℂ) : Prop where
  hom : ∀ t : ℝ, 0 ≤ t → ∀ z, φ (t * z) = ((t ^ α : ℝ) : ℂ) * φ z
  smooth : ∀ n : ℕ∞, ∀ z ∈ G, ContDiffAt ℝ n φ z

/-- the power on the closed upper half plane (`arg` in [0,π]) -/
noncomputable def powUp (α : ℝ) (z : ℂ) : ℂ := z ^ (α : ℂ)

/-- the power on the closed lower half plane (`arg` in [-π,0]) -/
noncomputable def powDn (α : ℝ) (z : ℂ) : ℂ := (starRingEnd ℂ) ((starRingEnd ℂ) z ^ (α : ℂ))

/-- the absolute value of the power -/
noncomputable def powAbs (α : ℝ) (z : ℂ) : ℂ := ((‖z‖ ^ α : ℝ) : ℂ)

theorem powUp_powFn (α : ℝ) : PowFn (powUp α) α Complex.slitPlane where
  hom t ht z := by rw [powUp, Complex.ofReal_mul_cpow ht, ← Complex.ofReal_cpow ht, powUp]
  smooth n z hz := (analyticAt_id.cpow analyticAt_const hz).contDiffAt.restrict_scalars ℝ

theorem powDn_powFn (α : ℝ) : PowFn (powDn α) α Complex.slitPlane where
  hom t ht z := by
    rw [powDn, map_mul, Complex.conj_ofReal, Complex.ofReal_mul_cpow ht, ← Complex.ofReal_cpow ht, map_mul, Complex.conj_ofReal, powDn]
  smooth n z hz := by
    have hz' : (starRingEnd ℂ) z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hz ⊢
      simpa using hz
    exact Complex.conjCLE.contDiff.contDiffAt.comp z
      (((powUp_powFn α).smooth n _ hz').comp z Complex.conjCLE.contDiff.contDiffAt)

theorem powAbs_powFn (α : ℝ) : PowFn (powAbs α) α {0}ᶜ where
  hom t ht z := by
    rw [powAbs, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Real.mul_rpow ht (norm_nonneg z), Complex.ofReal_mul, powAbs]
  smooth n z hz := by
    have hz' : z ≠ 0 := hz
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_norm ℝ hz').rpow_const_of_ne (norm_ne_zero_iff.2 hz'))

/-! ### one edge -/

section edge

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- the data of an edge from `s` to `s'`: the factors `φ i (z - ν i)`, where the nodes `i₀`, `i₁` are the ends of the edge and the other
factors stay in the set where the power is smooth -/
structure Edge (u : Set E) (φ : ι → ℂ → ℂ) (α : ι → ℝ) (G : ι → Set ℂ) (ν : ι → E → ℂ) (s s' C : E → ℂ) (i₀ i₁ : ι) : Prop where
  pow : ∀ i, PowFn (φ i) (α i) (G i)
  ne : i₀ ≠ i₁
  exp₀ : -1 < α i₀
  exp₁ : -1 < α i₁
  smoothν : ∀ i, ContDiff ℝ ⊤ (ν i)
  smoothC : ContDiff ℝ ⊤ C
  start : ∀ p, ν i₀ p = s p
  stop : ∀ p, ν i₁ p = s' p
  dir₀ : ∀ p ∈ u, s' p - s p ∈ G i₀
  dir₁ : ∀ p ∈ u, s p - s' p ∈ G i₁
  other : ∀ i, i ≠ i₀ → i ≠ i₁ → ∀ p ∈ u, ∀ t ∈ Icc (0 : ℝ) 1, s p + t * (s' p - s p) - ν i p ∈ G i

variable {u : Set E} {φ : ι → ℂ → ℂ} {α : ι → ℝ} {G : ι → Set ℂ} {ν : ι → E → ℂ} {s s' C : E → ℂ} {i₀ i₁ : ι}

/-- the integrand -/
noncomputable def integrand (φ : ι → ℂ → ℂ) (ν : ι → E → ℂ) (s s' C : E → ℂ) (p : E) (t : ℝ) : ℂ :=
  C p * (∏ i, φ i (s p + t * (s' p - s p) - ν i p)) * (s' p - s p)

/-- the integrand without `t^α (1-t)^β` -/
noncomputable def core (φ : ι → ℂ → ℂ) (ν : ι → E → ℂ) (s s' C : E → ℂ) (i₀ i₁ : ι) (p : E) (t : ℝ) : ℂ :=
  C p * (∏ i, if i = i₀ then φ i (s' p - s p) else if i = i₁ then φ i (s p - s' p) else φ i (s p + t * (s' p - s p) - ν i p)) *
    (s' p - s p)

theorem Edge.factor (h : Edge u φ α G ν s s' C i₀ i₁) (p : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    integrand φ ν s s' C p t = wt (α i₀) (α i₁) t • core φ ν s s' C i₀ i₁ p t := by
  have key : ∀ i, φ i (s p + t * (s' p - s p) - ν i p) =
      ((if i = i₀ then ((t ^ α i₀ : ℝ) : ℂ) else 1) * (if i = i₁ then (((1 - t) ^ α i₁ : ℝ) : ℂ) else 1)) *
      (if i = i₀ then φ i (s' p - s p) else if i = i₁ then φ i (s p - s' p) else φ i (s p + t * (s' p - s p) - ν i p)) := by
    intro i
    by_cases h0 : i = i₀
    · subst h0
      simp only [ite_true, ite_eq_right h.ne, mul_one]
      rw [← (h.pow i).hom t ht.1, h.start]
      congr 1; ring
    · by_cases h1 : i = i₁
      · subst h1
        simp only [ite_true, ite_eq_right h0, one_mul]
        rw [← (h.pow i).hom (1 - t) (sub_nonneg.2 ht.2), h.stop]
        congr 1; push_cast; ring
      · simp [h0, h1]
  rw [integrand, Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), core, wt, Complex.real_smul]
  push_cast
  ring

theorem Edge.core_contDiffOn (h : Edge u φ α G ν s s' C i₀ i₁) (n : ℕ∞) :
    ContDiffOn ℝ n (core φ ν s s' C i₀ i₁).uncurry (u ×ˢ Icc 0 1) := by
  have hn : (n : WithTop ℕ∞) ≤ ⊤ := le_top
  have hs : ContDiff ℝ n s := by
    have : s = ν i₀ := funext fun p => (h.start p).symm
    rw [this]; exact (h.smoothν _).of_le hn
  have hs' : ContDiff ℝ n s' := by
    have : s' = ν i₁ := funext fun p => (h.stop p).symm
    rw [this]; exact (h.smoothν _).of_le hn
  have a1 : ContDiff ℝ n fun q : E × ℝ => s q.1 := hs.comp contDiff_fst
  have a2 : ContDiff ℝ n fun q : E × ℝ => s' q.1 := hs'.comp contDiff_fst
  have a3 : ContDiff ℝ n fun q : E × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have a4 : ContDiff ℝ n fun q : E × ℝ => C q.1 := (h.smoothC.of_le hn).comp contDiff_fst
  refine ((a4.contDiffOn).mul (contDiffOn_prod fun i _ => ?_)).mul (a2.sub a1).contDiffOn
  rintro ⟨p, t⟩ ⟨hp, ht⟩
  by_cases h0 : i = i₀
  · subst h0
    simp only [ite_true]
    exact ((((h.pow i).smooth n _ (h.dir₀ p hp)).comp (p, t) (a2.sub a1).contDiffAt)).contDiffWithinAt
  · by_cases h1 : i = i₁
    · subst h1
      simp only [ite_true, ite_eq_right h0]
      exact ((((h.pow i).smooth n _ (h.dir₁ p hp)).comp (p, t) (a1.sub a2).contDiffAt)).contDiffWithinAt
    · simp only [ite_eq_right h0, ite_eq_right h1]
      have a5 : ContDiff ℝ n fun q : E × ℝ => ν i q.1 := ((h.smoothν i).of_le hn).comp contDiff_fst
      exact ((((h.pow i).smooth n _ (h.other i h0 h1 p hp t ht)).comp (p, t)
        ((a1.add (a3.mul (a2.sub a1))).sub a5).contDiffAt)).contDiffWithinAt

/-- the integral along an edge is smooth in the parameters -/
theorem Edge.contDiffOn (h : Edge u φ α G ν s s' C i₀ i₁) (hu : IsOpen u) (n : ℕ∞) :
    ContDiffOn ℝ n (fun p => ∫ t in (0 : ℝ)..1, integrand φ ν s s' C p t) u := by
  refine (weighted_contDiffOn h.exp₀ h.exp₁ hu (h.core_contDiffOn n)).congr fun p _ => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact h.factor p ht

/-- the integral along an edge converges (so the last statement is not about the default value 0) -/
theorem Edge.integrable (h : Edge u φ α G ν s s' C i₀ i₁) {p : E} (hp : p ∈ u) :
    IntervalIntegrable (integrand φ ν s s' C p) volume 0 1 := by
  have hc : ContinuousOn (core φ ν s s' C i₀ i₁ p) (Icc 0 1) :=
    (h.core_contDiffOn 0).continuousOn.comp (f := fun t : ℝ => (p, t)) (by fun_prop) fun t ht => ⟨hp, ht⟩
  refine (weighted_integrable h.exp₀ h.exp₁ hc).congr fun t ht => ?_
  rw [uIoc_of_le zero_le_one] at ht
  exact (h.factor p (Ioc_subset_Icc_self ht)).symm

end edge

/-! ### the parameters and the functions `f_k` -/

/-- the parameters `(x, a, c)` -/
abbrev Param (m M : ℕ) : Type := (Fin m → ℝ) × (Fin M → ℂ) × ℝ

/-- `x_1 < … < x_m`, `0 < Im a_1 < … < Im a_M`, `0 < c` -/
structure IsParam {m M : ℕ} (p : Param m M) : Prop where
  x : StrictMono p.1
  a : StrictMono fun l => (p.2.1 l).im
  pos : ∀ l, 0 < (p.2.1 l).im
  c : 0 < p.2.2

/-- the function `f_k` on the strip number `k` (the cone points are `a 0, …, a (M-1)`) -/
noncomputable def fk {m M : ℕ} (p : Param m M) (k : ℕ) (z : ℂ) : ℂ :=
  p.2.2 * (∏ j, powUp (-(1 / 3)) (z - p.1 j)) *
    (∏ l : Fin M, if (l : ℕ) < k then powUp (1 / 6) (z - p.2.1 l) else powDn (1 / 6) (z - p.2.1 l)) *
    ∏ l, powUp (1 / 6) (z - (starRingEnd ℂ) (p.2.1 l))

/-- J_0: from `x_m` to `a_1` -/
noncomputable def stepJ0 {m M : ℕ} (p : Param (m + 1) (M + 1)) : ℂ :=
  ∫ t in (0 : ℝ)..1, fk p 0 (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) * (p.2.1 0 - p.1 (Fin.last m))

/-- J_1, …, J_{M-1}: from `a_k` to `a_{k+1}` -/
noncomputable def stepJ {m M : ℕ} (k : Fin M) (p : Param m (M + 1)) : ℂ :=
  ∫ t in (0 : ℝ)..1, fk p (k + 1) (p.2.1 k.castSucc + t * (p.2.1 k.succ - p.2.1 k.castSucc)) * (p.2.1 k.succ - p.2.1 k.castSucc)

/-- the length of a bounded wall, from `x_j` to `x_{j+1}` -/
noncomputable def wallLen {m M : ℕ} (j : Fin m) (p : Param (m + 1) M) : ℝ :=
  ∫ r in (p.1 j.castSucc)..(p.1 j.succ), ‖fk p 0 r‖

theorem isOpen_isParam (m M : ℕ) : IsOpen {p : Param m M | IsParam p} := by
  have e : {p : Param m M | IsParam p} = (⋂ i, ⋂ j, ⋂ _ : i < j, {p : Param m M | p.1 i < p.1 j}) ∩
      (⋂ i, ⋂ j, ⋂ _ : i < j, {p : Param m M | (p.2.1 i).im < (p.2.1 j).im}) ∩ (⋂ l, {p : Param m M | 0 < (p.2.1 l).im}) ∩
      {p | 0 < p.2.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨fun i j hij => h.x hij, fun i j hij => h.a hij⟩, h.pos⟩, h.c⟩,
      fun h => ⟨fun i j hij => h.1.1.1 i j hij, fun i j hij => h.1.1.2 i j hij, h.1.2, h.2⟩⟩
  rw [e]
  refine (((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_)).inter
    (isOpen_iInter_of_finite fun l => ?_)).inter ?_
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt (Complex.continuous_im.comp (by fun_prop)) (Complex.continuous_im.comp (by fun_prop))
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp (by fun_prop))
  · exact isOpen_lt continuous_const (by fun_prop)

/-- the nodes: `x_j`, `a_l`, `ā_l` -/
noncomputable def node {m M : ℕ} : Fin m ⊕ Fin M ⊕ Fin M → Param m M → ℂ
  | .inl j, p => p.1 j
  | .inr (.inl l), p => p.2.1 l
  | .inr (.inr l), p => (starRingEnd ℂ) (p.2.1 l)

noncomputable def expo {m M : ℕ} : Fin m ⊕ Fin M ⊕ Fin M → ℝ
  | .inl _ => -(1 / 3)
  | .inr _ => 1 / 6

noncomputable def fac {m M : ℕ} (k : ℕ) : Fin m ⊕ Fin M ⊕ Fin M → ℂ → ℂ
  | .inl _ => powUp (-(1 / 3))
  | .inr (.inl l) => if (l : ℕ) < k then powUp (1 / 6) else powDn (1 / 6)
  | .inr (.inr _) => powUp (1 / 6)

theorem fk_eq {m M : ℕ} (p : Param m M) (k : ℕ) (z : ℂ) : fk p k z = p.2.2 * ∏ i, fac k i (z - node i p) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, fk]
  simp only [fac, node, mul_assoc]
  congr 3
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> rfl

theorem fac_powFn {m M : ℕ} (k : ℕ) (i : Fin m ⊕ Fin M ⊕ Fin M) : PowFn (fac k i) (expo i) Complex.slitPlane := by
  rcases i with j | l | l
  · exact powUp_powFn _
  · simp only [fac, expo]
    split_ifs
    · exact powUp_powFn _
    · exact powDn_powFn _
  · exact powUp_powFn _

theorem node_contDiff {m M : ℕ} (i : Fin m ⊕ Fin M ⊕ Fin M) : ContDiff ℝ ⊤ (node (m := m) (M := M) i) := by
  have ha : ∀ l, ContDiff ℝ ⊤ fun p : Param m M => p.2.1 l := fun l => by fun_prop
  rcases i with j | l | l
  · exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ fun p : Param m M => p.1 j)
  · exact ha l
  · exact Complex.conjCLE.contDiff.comp (ha l)

theorem scale_contDiff {m M : ℕ} : ContDiff ℝ ⊤ fun p : Param m M => (p.2.2 : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ fun p : Param m M => p.2.2)

theorem mem_slit_of_im {z : ℂ} (h : z.im ≠ 0) : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inr h)

theorem seg_im (s s' : ℂ) (t : ℝ) : (s + t * (s' - s)).im = s.im + t * (s'.im - s.im) := by simp

/-! ### J_0 -/

theorem edgeJ0 (m M : ℕ) : Edge {p : Param (m + 1) (M + 1) | IsParam p} (fac 0) expo (fun _ => Complex.slitPlane) node
    (fun p => p.1 (Fin.last m)) (fun p => p.2.1 0) (fun p => p.2.2) (.inl (Fin.last m)) (.inr (.inl 0)) where
  pow := fac_powFn 0
  ne := by simp
  exp₀ := by norm_num [expo]
  exp₁ := by norm_num [expo]
  smoothν := node_contDiff
  smoothC := scale_contDiff
  start _ := rfl
  stop _ := rfl
  dir₀ p hp := mem_slit_of_im (by simpa using (hp.pos 0).ne')
  dir₁ p hp := mem_slit_of_im (by simpa using (hp.pos 0).ne')
  other := by
    intro i h0 h1 p hp t ht
    have ha := hp.pos 0
    rcases i with j | l | l
    · have hj : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) fun h => h0 (by rw [h])
      have hx := hp.x hj
      rcases ht.1.eq_or_lt with h | h
      · subst h
        refine Complex.mem_slitPlane_iff.2 (.inl ?_)
        simpa [node] using hx
      · refine mem_slit_of_im ?_
        rw [Complex.sub_im, seg_im]
        simp only [node, Complex.ofReal_im]
        nlinarith [mul_pos h ha]
    · have hl : (0 : Fin (M + 1)) < l := Fin.pos_of_ne_zero fun h => h1 (by rw [h])
      have hlt : (p.2.1 0).im < (p.2.1 l).im := hp.a hl
      refine mem_slit_of_im ?_
      rw [Complex.sub_im, seg_im]
      simp only [node, Complex.ofReal_im]
      nlinarith [ht.1, ht.2]
    · have hl := hp.pos l
      refine mem_slit_of_im ?_
      rw [Complex.sub_im, seg_im]
      simp only [node, Complex.ofReal_im, Complex.conj_im]
      nlinarith [mul_nonneg ht.1 ha.le]

theorem stepJ0_eq {m M : ℕ} (p : Param (m + 1) (M + 1)) : stepJ0 p =
    ∫ t in (0 : ℝ)..1, integrand (fac 0) node (fun p => (p.1 (Fin.last m) : ℂ)) (fun p => p.2.1 0) (fun p => (p.2.2 : ℂ)) p t := by
  simp only [stepJ0, integrand, fk_eq]

/-- `J_0` is smooth in the parameters (`n = 1`: it is C^1) -/
theorem stepJ0_contDiffOn (m M : ℕ) (n : ℕ∞) : ContDiffOn ℝ n (stepJ0 (m := m) (M := M)) {p | IsParam p} :=
  ((edgeJ0 m M).contDiffOn (isOpen_isParam _ _) n).congr fun p _ => stepJ0_eq p

/-- the integral J_0 converges -/
theorem stepJ0_integrable {m M : ℕ} {p : Param (m + 1) (M + 1)} (hp : IsParam p) : IntervalIntegrable
    (fun t : ℝ => fk p 0 (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) * (p.2.1 0 - p.1 (Fin.last m))) volume 0 1 := by
  simp only [fk_eq]
  exact (edgeJ0 m M).integrable (p := p) hp

/-! ### J_1, …, J_{M-1} -/

theorem edgeJ (m M : ℕ) (k : Fin M) : Edge {p : Param m (M + 1) | IsParam p} (fac (k + 1)) expo (fun _ => Complex.slitPlane) node
    (fun p => p.2.1 k.castSucc) (fun p => p.2.1 k.succ) (fun p => p.2.2) (.inr (.inl k.castSucc)) (.inr (.inl k.succ)) where
  pow := fac_powFn _
  ne := by simpa using (Fin.castSucc_lt_succ (i := k)).ne
  exp₀ := by norm_num [expo]
  exp₁ := by norm_num [expo]
  smoothν := node_contDiff
  smoothC := scale_contDiff
  start _ := rfl
  stop _ := rfl
  dir₀ p hp := mem_slit_of_im (by
    have : (p.2.1 k.castSucc).im < (p.2.1 k.succ).im := hp.a Fin.castSucc_lt_succ
    rw [Complex.sub_im]; linarith)
  dir₁ p hp := mem_slit_of_im (by
    have : (p.2.1 k.castSucc).im < (p.2.1 k.succ).im := hp.a Fin.castSucc_lt_succ
    rw [Complex.sub_im]; linarith)
  other := by
    intro i h0 h1 p hp t ht
    have ha : 0 < (p.2.1 k.castSucc).im := hp.pos _
    have hk : (p.2.1 k.castSucc).im < (p.2.1 k.succ).im := hp.a Fin.castSucc_lt_succ
    have b1 := mul_nonneg ht.1 (sub_pos.2 hk).le
    have b2 := mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hk).le
    refine mem_slit_of_im ?_
    rw [Complex.sub_im, seg_im]
    rcases i with j | l | l
    · simp only [node, Complex.ofReal_im]
      linarith
    · simp only [node]
      have c1 : l ≠ k.castSucc := fun h => h0 (by rw [h])
      have c2 : l ≠ k.succ := fun h => h1 (by rw [h])
      rcases lt_or_gt_of_ne c1 with c | c
      · have : (p.2.1 l).im < (p.2.1 k.castSucc).im := hp.a c
        linarith
      · have c3 : k.succ < l := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 c) c2.symm
        have : (p.2.1 k.succ).im < (p.2.1 l).im := hp.a c3
        linarith
    · simp only [node, Complex.conj_im]
      linarith [hp.pos l]

theorem stepJ_eq {m M : ℕ} (k : Fin M) (p : Param m (M + 1)) : stepJ k p = ∫ t in (0 : ℝ)..1,
    integrand (fac (k + 1)) node (fun p => p.2.1 k.castSucc) (fun p => p.2.1 k.succ) (fun p => (p.2.2 : ℂ)) p t := by
  simp only [stepJ, integrand, fk_eq]

/-- J_1, …, J_{M-1} are smooth in the parameters -/
theorem stepJ_contDiffOn (m M : ℕ) (k : Fin M) (n : ℕ∞) : ContDiffOn ℝ n (stepJ (m := m) k) {p | IsParam p} :=
  ((edgeJ m M k).contDiffOn (isOpen_isParam _ _) n).congr fun p _ => stepJ_eq k p

/-! ### the bounded walls -/

noncomputable def facAbs {m M : ℕ} (i : Fin m ⊕ Fin M ⊕ Fin M) : ℂ → ℂ := powAbs (expo i)

theorem norm_powUp (α : ℝ) (z : ℂ) : ((‖powUp α z‖ : ℝ) : ℂ) = powAbs α z := by rw [powUp, Complex.norm_cpow_real, powAbs]

theorem norm_powDn (α : ℝ) (z : ℂ) : ((‖powDn α z‖ : ℝ) : ℂ) = powAbs α z := by
  rw [powDn, RCLike.norm_conj, Complex.norm_cpow_real, RCLike.norm_conj, powAbs]

theorem norm_fk {m M : ℕ} {p : Param m M} (hc : 0 < p.2.2) (k : ℕ) (z : ℂ) :
    ((‖fk p k z‖ : ℝ) : ℂ) = p.2.2 * ∏ i, facAbs i (z - node i p) := by
  rw [fk_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_prod, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases i with j | l | l
  · exact norm_powUp _ _
  · simp only [fac, facAbs, expo]
    split_ifs
    · exact norm_powUp _ _
    · exact norm_powDn _ _
  · exact norm_powUp _ _

theorem edgeWall (m M : ℕ) (j : Fin m) : Edge {p : Param (m + 1) M | IsParam p} facAbs expo (fun _ => {0}ᶜ) node
    (fun p => p.1 j.castSucc) (fun p => p.1 j.succ) (fun p => p.2.2) (.inl j.castSucc) (.inl j.succ) where
  pow _ := powAbs_powFn _
  ne := by simpa using (Fin.castSucc_lt_succ (i := j)).ne
  exp₀ := by norm_num [expo]
  exp₁ := by norm_num [expo]
  smoothν := node_contDiff
  smoothC := scale_contDiff
  start _ := rfl
  stop _ := rfl
  dir₀ p hp := by
    have := hp.x (Fin.castSucc_lt_succ (i := j))
    exact sub_ne_zero.2 (by exact_mod_cast this.ne')
  dir₁ p hp := by
    have := hp.x (Fin.castSucc_lt_succ (i := j))
    exact sub_ne_zero.2 (by exact_mod_cast this.ne)
  other := by
    intro i h0 h1 p hp t ht h
    have hj := hp.x (Fin.castSucc_lt_succ (i := j))
    have b1 := mul_nonneg ht.1 (sub_pos.2 hj).le
    have b2 := mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hj).le
    rcases i with l | l | l
    · have h2 := congrArg Complex.re (mem_singleton_iff.1 h)
      simp [node] at h2
      have c1 : l ≠ j.castSucc := fun h => h0 (by rw [h])
      have c2 : l ≠ j.succ := fun h => h1 (by rw [h])
      rcases lt_or_gt_of_ne c1 with c | c
      · linarith [hp.x c]
      · linarith [hp.x (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 c) c2.symm)]
    · have h2 := congrArg Complex.im (mem_singleton_iff.1 h)
      simp [node] at h2
      exact (hp.pos l).ne' h2
    · have h2 := congrArg Complex.im (mem_singleton_iff.1 h)
      simp [node] at h2
      exact (hp.pos l).ne' h2

theorem wallLen_eq {m M : ℕ} (j : Fin m) {p : Param (m + 1) M} (hp : IsParam p) : ((wallLen j p : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1,
    integrand facAbs node (fun p => (p.1 j.castSucc : ℂ)) (fun p => (p.1 j.succ : ℂ)) (fun p => (p.2.2 : ℂ)) p t := by
  have e : wallLen j p = (p.1 j.succ - p.1 j.castSucc) *
      ∫ t in (0 : ℝ)..1, ‖fk p 0 ((p.1 j.castSucc + (p.1 j.succ - p.1 j.castSucc) * t : ℝ) : ℂ)‖ := by
    have h := intervalIntegral.mul_integral_comp_add_mul (f := fun r : ℝ => ‖fk p 0 (r : ℂ)‖) (a := 0) (b := 1)
      (p.1 j.succ - p.1 j.castSucc) (p.1 j.castSucc)
    rw [h, wallLen]
    congr 1 <;> ring
  rw [e, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [norm_fk hp.c, integrand]
  push_cast
  rw [mul_comm]
  congr 3
  ext i
  congr 2
  ring

/-- the lengths ℓ_2, …, ℓ_m are smooth in the parameters -/
theorem wallLen_contDiffOn (m M : ℕ) (j : Fin m) (n : ℕ∞) : ContDiffOn ℝ n (wallLen (M := M) j) {p | IsParam p} := by
  have h := Complex.reCLM.contDiff.comp_contDiffOn ((edgeWall m M j).contDiffOn (isOpen_isParam _ _) n)
  refine h.congr fun p hp => ?_
  rw [Function.comp_apply, ← wallLen_eq j hp]
  simp

end RoundLean.Surface
