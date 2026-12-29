/-
The interpolation polynomial `w` and the function `h̃` of the derivative formula, and removal of finitely many singularities.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Polynomial.FieldDivision
import RoundLean.FlatSurface.EdgeDerivative

open Set Filter Topology ComplexConjugate Polynomial

namespace RoundLean.Surface

/-! ### removable singularities -/

/-- a function that is holomorphic off a finite set and satisfies `(z - s) f(z) → 0` at its points extends to an entire function -/
theorem exists_entire (S : Finset ℂ) : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ →
    (∀ s ∈ S, Tendsto (fun z => (z - s) * f z) (𝓝[≠] s) (𝓝 0)) → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∉ S, g z = f z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun f hd _ => ⟨f, differentiableOn_univ.1 (by simpa using hd), fun _ _ => rfl⟩
  | insert a S ha ih =>
    intro f hd hs
    have hopen : (↑S : Set ℂ)ᶜ ∈ 𝓝 a := S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using ha)
    have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO (f := f) (c := a) hopen (hd.mono fun z hz => by
        simp only [Set.mem_sdiff, mem_compl_iff, Finset.mem_coe, mem_singleton_iff, Finset.coe_insert, mem_insert_iff, not_or] at hz ⊢
        exact ⟨hz.2, hz.1⟩) (by
      have hne : ∀ᶠ z in 𝓝[≠] a, (z - a)⁻¹ = 0 → f z - f a = 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hz h
        exact absurd h (inv_ne_zero (sub_ne_zero.2 hz))
      rw [Asymptotics.isLittleO_iff_tendsto' hne]
      have h2 := hs a (Finset.mem_insert_self _ _)
      have h3 : Tendsto (fun z => (z - a) * f a) (𝓝[≠] a) (𝓝 0) := by
        have : Continuous fun z => (z - a) * f a := by fun_prop
        have := this.tendsto a
        rw [sub_self, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h4 := h2.sub h3
      rw [sub_zero] at h4
      refine h4.congr fun z => ?_
      rw [div_inv_eq_mul]; ring)
    obtain ⟨g, hg, hgf⟩ := ih _ h1 (by
      intro s hsS
      have hsa : s ≠ a := fun h => ha (h ▸ hsS)
      refine (hs s (Finset.mem_insert_of_mem hsS)).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hsa)] with z hz
      rw [Function.update_of_ne hz])
    refine ⟨g, hg, fun z hz => ?_⟩
    rw [Finset.mem_insert, not_or] at hz
    rw [hgf z hz.2, Function.update_of_ne hz.1]

/-! ### the polynomial `w` -/

section interp

variable {m M : ℕ}

/-- the index of the conjugate node -/
def swp : Fin m ⊕ Fin M ⊕ Fin M → Fin m ⊕ Fin M ⊕ Fin M
  | .inl j => .inl j
  | .inr (.inl l) => .inr (.inr l)
  | .inr (.inr l) => .inr (.inl l)

theorem swp_swp : Function.Involutive (swp (m := m) (M := M)) := by rintro (j | l | l) <;> rfl

theorem expo_swp (i : Fin m ⊕ Fin M ⊕ Fin M) : expo (swp i) = expo i := by rcases i with j | l | l <;> rfl

theorem conj_node (i : Fin m ⊕ Fin M ⊕ Fin M) (p : Param m M) : conj (node i p) = node (swp i) p := by
  rcases i with j | l | l <;> simp [node, swp]

theorem conj_eval (P : ℂ[X]) (z : ℂ) : conj (P.eval z) = (P.map (starRingEnd ℂ)).eval (conj z) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- there is a polynomial with real coefficients that takes the value `-ν̇` at each node -/
theorem exists_interp {p : Param m M} (hp : IsParam p) (v : Param m M) :
    ∃ W : ℂ[X], W.map (starRingEnd ℂ) = W ∧ ∀ i, W.eval (node i p) = -node i v := by
  classical
  set W₀ : ℂ[X] := Lagrange.interpolate Finset.univ (fun i => node i p) (fun i => -node i v)
  have h0 : ∀ i, W₀.eval (node i p) = -node i v := fun i =>
    Lagrange.eval_interpolate_at_node (r := fun i => -node i v) (node_inj hp).injOn (Finset.mem_univ i)
  refine ⟨C (1 / 2) * (W₀ + W₀.map (starRingEnd ℂ)), ?_, fun i => ?_⟩
  · have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_map, this, Polynomial.map_id, Polynomial.map_C, add_comm (W₀.map (starRingEnd ℂ))]
    congr 2
    rw [map_div₀, map_one, map_ofNat]
  · have h1 : (W₀.map (starRingEnd ℂ)).eval (node i p) = -node i v := by
      have h2 := conj_eval W₀ (node (swp i) p)
      rw [h0, conj_node, show swp (swp i) = i by rcases i with j | l | l <;> rfl, map_neg, conj_node,
        show swp (swp i) = i by rcases i with j | l | l <;> rfl] at h2
      exact h2.symm
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, h0, h1]
    ring

/-- the quotient `(w - w(s)) / (z - s)` -/
noncomputable def quo (W : ℂ[X]) (s : ℂ) : ℂ[X] := W /ₘ (Polynomial.X - C s)

theorem quo_spec (W : ℂ[X]) (s z : ℂ) : W.eval z - W.eval s = (z - s) * (quo W s).eval z := by
  have h := congrArg (Polynomial.eval z) (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic W s)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  exact h.symm

theorem conj_quo {W : ℂ[X]} (hW : W.map (starRingEnd ℂ) = W) (s z : ℂ) :
    conj ((quo W s).eval z) = (quo W (conj s)).eval (conj z) := by
  rw [conj_eval, quo, Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C s), hW, quo]
  simp

/-- `h̃` of the direction `v`, as a function -/
noncomputable def ht (p v : Param m M) (W : ℂ[X]) (z : ℂ) : ℂ :=
  hTilde (expo (m := m) (M := M)) (fun p => (p.2.2 : ℂ)) p v (fun z => W.eval z) (fun i z => (quo W (node i p)).eval z) z

theorem ht_eq (p v : Param m M) (W : ℂ[X]) (z : ℂ) : ht p v W z =
    (v.2.2 : ℂ) / p.2.2 - ∑ i, (expo i : ℂ) * (quo W (node i p)).eval z - W.derivative.eval z := by
  rw [ht, hTilde, Polynomial.deriv]

theorem ht_differentiable (p v : Param m M) (W : ℂ[X]) : Differentiable ℂ (ht p v W) := by
  have e : ht p v W = fun z => (v.2.2 : ℂ) / p.2.2 - ∑ i, (expo i : ℂ) * (quo W (node i p)).eval z - W.derivative.eval z :=
    funext (ht_eq p v W)
  rw [e]
  refine ((differentiable_const _).sub ?_).sub W.derivative.differentiable
  exact Differentiable.fun_sum fun i _ => (quo W (node i p)).differentiable.const_mul _

/-- `h̃` is real on the real axis -/
theorem ht_real (p v : Param m M) {W : ℂ[X]} (hW : W.map (starRingEnd ℂ) = W) (r : ℝ) : (ht p v W r).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ht_eq]
  have h1 : conj (W.derivative.eval (r : ℂ)) = W.derivative.eval (r : ℂ) := by
    rw [conj_eval, ← Polynomial.derivative_map, hW, Complex.conj_ofReal]
  have h2 : ∀ i, conj ((quo W (node i p)).eval (r : ℂ)) = (quo W (node (swp i) p)).eval (r : ℂ) := by
    intro i; rw [conj_quo hW, conj_node, Complex.conj_ofReal]
  simp only [map_sub, map_div₀, map_sum, map_mul, Complex.conj_ofReal, h1, h2]
  have h3 : ∑ i, (expo i : ℂ) * (quo W (node (swp i) p)).eval (r : ℂ) = ∑ i, (expo i : ℂ) * (quo W (node i p)).eval (r : ℂ) := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm swp swp_swp) fun i => (expo i : ℂ) * (quo W (node i p)).eval (r : ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.Involutive.coe_toPerm, expo_swp]
  rw [h3]

end interp

end RoundLean.Surface
