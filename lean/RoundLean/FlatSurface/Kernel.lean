/-
If the derivatives of all steps `J_k` and of the bounded walls vanish in a direction that fixes the first three corners, then the
direction is 0.
-/
import RoundLean.FlatSurface.Rigidity
import RoundLean.FlatSurface.ClosingRelation

open Set Filter Topology ComplexConjugate MeasureTheory Polynomial

namespace RoundLean.Surface

/-! ### the walls, with factors that are holomorphic near the wall -/

section wall

variable {n M : ℕ}

/-- for the wall `j`: the corners to the right are seen from the left -/
noncomputable def facW (j : Fin n) : Fin (n + 1) ⊕ Fin M ⊕ Fin M → ℂ → ℂ
  | .inl i => if i ≤ j.castSucc then powUp (-(1 / 3)) else fun z => powUp (-(1 / 3)) (-z)
  | .inr (.inl _) => powDn (1 / 6)
  | .inr (.inr _) => powUp (1 / 6)

def setW (j : Fin n) : Fin (n + 1) ⊕ Fin M ⊕ Fin M → Set ℂ
  | .inl i => if i ≤ j.castSucc then Complex.slitPlane else {z | -z ∈ Complex.slitPlane}
  | .inr _ => Complex.slitPlane

theorem powNeg_powFn (α : ℝ) : PowFn (fun z => powUp α (-z)) α {z | -z ∈ Complex.slitPlane} where
  hom t ht z := by
    show powUp α (-(t * z)) = _
    rw [← mul_neg, (powUp_powFn α).hom t ht]
  smooth n z hz := ((powUp_powFn α).smooth n _ hz).comp z contDiff_neg.contDiffAt

theorem facW_powFn (j : Fin n) (i : Fin (n + 1) ⊕ Fin M ⊕ Fin M) : PowFn (facW j i) (expo i) (setW j i) := by
  rcases i with i | l | l
  · simp only [facW, setW, expo]
    split_ifs
    · exact powUp_powFn _
    · exact powNeg_powFn _
  · exact powDn_powFn _
  · exact powUp_powFn _

theorem facW_log (j : Fin n) (i : Fin (n + 1) ⊕ Fin M ⊕ Fin M) {z : ℂ} (hz : z ∈ setW j i) :
    HasDerivAt (facW j i) (facW j i z * (expo i / z)) z := by
  rcases i with i | l | l
  · simp only [facW, setW, expo] at hz ⊢
    split_ifs with h
    · rw [ite_eq_left h] at hz; exact powUp_hasDerivAt _ hz
    · rw [ite_eq_right h] at hz
      refine ((powUp_hasDerivAt (-(1 / 3)) hz).comp z (hasDerivAt_neg z)).congr_deriv ?_
      rw [div_neg]; ring
  · exact powDn_hasDerivAt _ hz
  · exact powUp_hasDerivAt _ hz

theorem slit_cone {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ Complex.slitPlane) : (t : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases hz with h | h
  · exact .inl (mul_pos ht h)
  · exact .inr (mul_ne_zero ht.ne' h)

theorem slit_zero : (0 : ℂ) ∉ Complex.slitPlane := fun h => Complex.slitPlane_ne_zero h rfl

theorem pos_mem_slit {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl (by simpa using hr))

theorem edgeW (n M : ℕ) (j : Fin n) : Edge {p : Param (n + 1) M | IsParam p} (facW j) expo (setW j) node
    (fun p => p.1 j.castSucc) (fun p => p.1 j.succ) (fun p => p.2.2) (.inl j.castSucc) (.inl j.succ) where
  pow := facW_powFn j
  ne := by simpa using (Fin.castSucc_lt_succ (i := j)).ne
  exp₀ := by norm_num [expo]
  exp₁ := by norm_num [expo]
  smoothν := node_contDiff
  smoothC := scale_contDiff
  start _ := rfl
  stop _ := rfl
  dir₀ p hp := by
    have h := sub_pos.2 (hp.x (Fin.castSucc_lt_succ (i := j)))
    simp only [setW, le_refl, ite_true]
    exact_mod_cast pos_mem_slit h
  dir₁ p hp := by
    have h := sub_pos.2 (hp.x (Fin.castSucc_lt_succ (i := j)))
    simp only [setW, ite_eq_right (not_le.2 (Fin.castSucc_lt_succ (i := j)))]
    show -((p.1 j.castSucc : ℂ) - p.1 j.succ) ∈ Complex.slitPlane
    rw [neg_sub]
    exact_mod_cast pos_mem_slit h
  other := by
    intro i h0 h1 p hp t ht
    have hj := hp.x (Fin.castSucc_lt_succ (i := j))
    have b1 := mul_nonneg ht.1 (sub_pos.2 hj).le
    have b2 := mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hj).le
    rcases i with i | l | l
    · have c1 : i ≠ j.castSucc := fun h => h0 (by rw [h])
      have c2 : i ≠ j.succ := fun h => h1 (by rw [h])
      simp only [setW, node]
      split_ifs with hi
      · have c := hp.x (lt_of_le_of_ne hi c1)
        have := pos_mem_slit (r := p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc) - p.1 i) (by linarith)
        exact_mod_cast this
      · have c := hp.x (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hi)) c2.symm)
        have := pos_mem_slit (r := -(p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc) - p.1 i)) (by linarith)
        show -((p.1 j.castSucc : ℂ) + t * (p.1 j.succ - p.1 j.castSucc) - p.1 i) ∈ Complex.slitPlane
        exact_mod_cast this
    · refine mem_slit_of_im ?_
      rw [Complex.sub_im, seg_im]
      simpa [node] using (hp.pos l).ne'
    · refine mem_slit_of_im ?_
      rw [Complex.sub_im, seg_im]
      simpa [node] using (hp.pos l).ne'

theorem pair_abs (r : ℝ) (a : ℂ) : powDn (1 / 6) ((r : ℂ) - a) * powUp (1 / 6) ((r : ℂ) - conj a) =
    powAbs (1 / 6) ((r : ℂ) - a) * powAbs (1 / 6) ((r : ℂ) - conj a) := by
  have e : powDn (1 / 6) ((r : ℂ) - a) = conj (powUp (1 / 6) ((r : ℂ) - conj a)) := by
    rw [powDn, powUp, map_sub, Complex.conj_ofReal]
  rw [← norm_powDn, ← norm_powUp, e, RCLike.norm_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, pow_two,
    Complex.ofReal_mul]

/-- on the wall `j` the product of the new factors is the absolute value -/
theorem facW_prod {p : Param (n + 1) M} (hp : IsParam p) (j : Fin n) {r : ℝ} (hr : r ∈ Icc (p.1 j.castSucc) (p.1 j.succ)) :
    ∏ i, facW j i ((r : ℂ) - node i p) = ∏ i, facAbs i ((r : ℂ) - node i p) := by
  simp only [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have e : (r : ℂ) - node (M := M) (.inl i) p = ((r - p.1 i : ℝ) : ℂ) := by simp [node]
    rw [e]
    simp only [facW, facAbs, expo, powAbs, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hi
    · exact powUp_ofReal_nonneg _ (sub_nonneg.2 ((hp.x.monotone hi).trans hr.1))
    · have h1 : p.1 j.succ ≤ p.1 i := hp.x.monotone (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hi))
      show powUp (-(1 / 3)) (-((r - p.1 i : ℝ) : ℂ)) = _
      rw [← Complex.ofReal_neg, powUp_ofReal_nonneg _ (by linarith [hr.2]), abs_neg]
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => pair_abs r (p.2.1 l)

theorem wallLen_eqW (j : Fin n) {p : Param (n + 1) M} (hp : IsParam p) : ((wallLen j p : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1,
    integrand (facW j) node (fun p => (p.1 j.castSucc : ℂ)) (fun p => (p.1 j.succ : ℂ)) (fun p => (p.2.2 : ℂ)) p t := by
  rw [wallLen_eq j hp]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hj := (sub_pos.2 (hp.x (Fin.castSucc_lt_succ (i := j)))).le
  have e : (p.1 j.castSucc : ℂ) + t * (p.1 j.succ - p.1 j.castSucc) = ((p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc) : ℝ) : ℂ) := by
    push_cast; ring
  simp only [integrand]
  rw [e, facW_prod hp j ⟨by linarith [mul_nonneg ht.1 hj], by linarith [mul_nonneg (sub_nonneg.2 ht.2) hj]⟩]

end wall

/-! ### the derivatives of all edges -/

section dir

variable {m M : ℕ}

theorem node_lin (i : Fin m ⊕ Fin M ⊕ Fin M) (p v : Param m M) (ε : ℝ) : node i (p + ε • v) = node i p + ε * node i v := by
  rcases i with j | l | l <;> simp [node]

theorem edgeDir_fac (k : ℕ) {p : Param m M} (hp : IsParam p) (v : Param m M) :
    EdgeDir (fac k) expo (fun _ => Complex.slitPlane) node (fun p => (p.2.2 : ℂ)) p v where
  log i _ hz := fac_hasDerivAt k i hz
  cone _ _ ht _ hz := slit_cone ht hz
  zero _ := slit_zero
  linν i ε := node_lin i p v ε
  linC ε := by simp
  scale := by exact_mod_cast hp.c.ne'

theorem edgeDir_facW (j : Fin m) {p : Param (m + 1) M} (hp : IsParam p) (v : Param (m + 1) M) :
    EdgeDir (facW j) expo (setW j) node (fun p => (p.2.2 : ℂ)) p v where
  log i _ hz := facW_log j i hz
  cone i t ht z hz := by
    rcases i with i | l
    · simp only [setW] at hz ⊢
      split_ifs with h
      · rw [ite_eq_left h] at hz; exact slit_cone ht hz
      · rw [ite_eq_right h] at hz
        show -((t : ℂ) * z) ∈ Complex.slitPlane
        rw [← mul_neg]; exact slit_cone ht hz
    · exact slit_cone ht hz
  zero i := by
    rcases i with i | l
    · simp only [setW]
      split_ifs with h
      · exact slit_zero
      · show ¬ -(0 : ℂ) ∈ Complex.slitPlane
        rw [neg_zero]; exact slit_zero
    · exact slit_zero
  linν i ε := node_lin i p v ε
  linC ε := by simp
  scale := by exact_mod_cast hp.c.ne'

variable {W : ℂ[X]} {p v : Param m M}

theorem quo_eq (hW : ∀ i, W.eval (node i p) = -node i v) (i : Fin m ⊕ Fin M ⊕ Fin M) (z : ℂ) :
    W.eval z + node i v = (z - node i p) * (quo W (node i p)).eval z := by
  rw [← quo_spec, hW, sub_neg_eq_add]

end dir

/-- the derivative of `J_0` -/
theorem stepJ0_deriv {m M : ℕ} {W : ℂ[X]} {p v : Param (m + 1) (M + 1)} (hp : IsParam p) (hW : ∀ i, W.eval (node i p) = -node i v) :
    HasDerivAt (fun ε : ℝ => stepJ0 (p + ε • v)) (∫ t in (0 : ℝ)..1, fk p 0 (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) *
      ht p v W (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) * (p.2.1 0 - p.1 (Fin.last m))) 0 := by
  have h := (edgeJ0 m M).hasDerivAt (isOpen_isParam _ _) (p := p) (v := v) hp (edgeDir_fac 0 hp v) (w := fun z => W.eval z)
    (q := fun i z => (quo W (node i p)).eval z) W.differentiable (fun i => (quo W (node i p)).differentiable.continuous) (quo_eq hW)
  simp only [stepJ0_eq]
  refine h.congr_deriv (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [integrand, ← fk_eq, ht]
  ring

theorem stepJ_deriv {m M : ℕ} {W : ℂ[X]} {p v : Param m (M + 1)} (hp : IsParam p) (hW : ∀ i, W.eval (node i p) = -node i v) (l : Fin M) :
    HasDerivAt (fun ε : ℝ => stepJ l (p + ε • v))
      (∫ t in (0 : ℝ)..1, fk p (l + 1) (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) *
        ht p v W (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) * (p.2.1 l.succ - p.2.1 l.castSucc)) 0 := by
  have h := (edgeJ m M l).hasDerivAt (isOpen_isParam _ _) (p := p) (v := v) hp (edgeDir_fac (l + 1) hp v) (w := fun z => W.eval z)
    (q := fun i z => (quo W (node i p)).eval z) W.differentiable (fun i => (quo W (node i p)).differentiable.continuous) (quo_eq hW)
  simp only [stepJ_eq]
  refine h.congr_deriv (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [integrand, ← fk_eq, ht]
  ring

theorem line_isParam {m M : ℕ} {p : Param m M} (hp : IsParam p) (v : Param m M) : ∀ᶠ ε : ℝ in 𝓝 0, IsParam (p + ε • v) := by
  have hc : Continuous fun ε : ℝ => p + ε • v := by fun_prop
  exact hc.continuousAt.eventually_mem ((isOpen_isParam m M).mem_nhds (by simpa using hp))

/-- the derivative for a wall: the derivative of the length is the increment of a primitive of `f_0 h̃`, up to a sixth root of 1 -/
theorem wallLen_deriv {n M : ℕ} {W : ℂ[X]} {p v : Param (n + 1) M} (hp : IsParam p) (hW : ∀ i, W.eval (node i p) = -node i v) (j : Fin n)
    {G : ℂ → ℂ} (hG : Prim p 0 (fun z => fk p 0 z * ht p v W z) G) :
    HasDerivAt (fun ε : ℝ => ((wallLen j (p + ε • v) : ℝ) : ℂ)) (zeta ^ (n - (j : ℕ)) * (G (p.1 j.succ) - G (p.1 j.castSucc))) 0 := by
  have h := (edgeW n M j).hasDerivAt (isOpen_isParam _ _) (p := p) (v := v) hp (edgeDir_facW j hp v) (w := fun z => W.eval z)
    (q := fun i z => (quo W (node i p)).eval z) W.differentiable (fun i => (quo W (node i p)).differentiable.continuous) (quo_eq hW)
  have h1 : (fun ε : ℝ => ((wallLen j (p + ε • v) : ℝ) : ℂ)) =ᶠ[𝓝 0] fun ε : ℝ => ∫ t in (0 : ℝ)..1,
      integrand (facW j) node (fun p => (p.1 j.castSucc : ℂ)) (fun p => (p.1 j.succ : ℂ)) (fun p => (p.2.2 : ℂ)) (p + ε • v) t := by
    filter_upwards [line_isParam hp v] with ε hε using wallLen_eqW j hε
  refine (h.congr_of_eventuallyEq h1).congr_deriv ?_
  have hj := sub_pos.2 (hp.x (Fin.castSucc_lt_succ (i := j)))
  have hae : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have hreal : ∀ t : ℝ, (p.1 j.castSucc : ℂ) + t * (p.1 j.succ - p.1 j.castSucc) =
      ((p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc) : ℝ) : ℂ) := fun t => by push_cast; ring
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc) ∈ Ioo (p.1 j.castSucc) (p.1 j.succ) := fun t ht =>
    ⟨by linarith [mul_pos ht.1 hj], by linarith [mul_pos (sub_pos.2 ht.2) hj]⟩
  have hz : zeta ^ (n - (j : ℕ)) ≠ 0 := pow_ne_zero _ zeta_ne
  -- the integrand is `ζ^(n-j) f_0`
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, integrand (facW j) node (fun p => (p.1 j.castSucc : ℂ)) (fun p => (p.1 j.succ : ℂ))
      (fun p => (p.2.2 : ℂ)) p t = zeta ^ (n - (j : ℕ)) *
        (fk p 0 (p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc)) * (p.1 j.succ - p.1 j.castSucc)) := by
    intro t ht
    simp only [integrand]
    rw [hreal, facW_prod hp j (Ioo_subset_Icc_self (hin t ht)), ← norm_fk hp.c 0]
    have h5 := fk_real p hp.c (p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc))
    rw [card_wall hp.x j (hin t ht), inv_pow] at h5
    have h6 := (eq_inv_mul_iff_mul_eq₀ hz).1 h5
    rw [← h6]
    ring
  have hint := ((edgeW n M j).integrable (p := p) hp).mul_continuousOn
    (g := fun t : ℝ => ht p v W (p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc)))
    ((ht_differentiable p v W).continuous.comp (by fun_prop)).continuousOn
  have hint2 : IntervalIntegrable (fun t : ℝ => fk p 0 (p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc)) *
      ht p v W (p.1 j.castSucc + t * (p.1 j.succ - p.1 j.castSucc)) * (p.1 j.succ - p.1 j.castSucc)) volume 0 1 := by
    refine (hint.const_mul (zeta ^ (n - (j : ℕ)))⁻¹).congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [hae] with t ht1 ht
    rw [key t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]
    field_simp
  have hseg := hG.segment (real_mem hp (p.1 j.castSucc)) (real_mem hp (p.1 j.succ)) (fun t ht i hi => by
    rw [hreal] at hi
    exact wall_no_corner hp.x j (hin t ht) i (Complex.ofReal_injective hi)) hint2
  rw [← hseg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [key t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]
  simp only [Surface.ht]
  ring

/-! ### the kernel -/

/-- **the kernel is 0**: the first three corners, the steps and the bounded walls determine the direction -/
theorem kernel {K : ℕ} {p v : Param (K + 6 + 1) (K + 1)} (hp : IsParam p)
    (hJ : ∀ k ≤ K, HasDerivAt (fun ε : ℝ => stepN (p + ε • v) k) 0 0)
    (hℓ : ∀ j : Fin (K + 6), HasDerivAt (fun ε : ℝ => wallLen j (p + ε • v)) 0 0)
    (h3 : ∀ j : Fin (K + 6 + 1), (j : ℕ) < 3 → v.1 j = 0) : v = 0 := by
  obtain ⟨W, hWc, hW⟩ := exists_interp hp v
  choose G₀ hG₀ using fun k => exists_prim hp k (ht_differentiable p v W)
  set G : ℕ → ℂ → ℂ := fun k z => G₀ k z - G₀ k (vert p k) with hG
  have hGp : ∀ k, Prim p k (fun z => fk p k z * ht p v W z) (G k) := fun k =>
    ⟨(hG₀ k).cont.sub continuousOn_const, fun z hz hx => ((hG₀ k).deriv z hz hx).sub_const _⟩
  have hbase : ∀ k, G k (vert p k) = 0 := fun k => sub_self _
  have hcg := (ht_differentiable p v W).continuous
  have hnext : ∀ k ≤ K, G k (vert p (k + 1)) = 0 := by
    intro k hk
    have h1 := hbase k
    rcases k with _ | k
    · have h2 := (stepJ0_deriv hp hW).unique (hJ 0 hk)
      rw [stepJ0_prim hp hcg (hGp 0)] at h2
      have e1 : vert p 1 = p.2.1 0 := by simp only [vert, Nat.zero_lt_succ, dite_true]; rfl
      have e0 : vert p 0 = p.1 (Fin.last (K + 6)) := rfl
      rw [e0] at h1
      rw [e1]; rw [h1, sub_zero] at h2; exact h2
    · have a1 : k < K := by omega
      have a2 : k < K + 1 := by omega
      have a3 : k + 1 < K + 1 := by omega
      have h2 := hJ (k + 1) hk
      simp only [stepN, dite_eq_left a1] at h2
      have h4 := (stepJ_deriv hp hW ⟨k, a1⟩).unique h2
      rw [stepJ_prim hp ⟨k, a1⟩ hcg (hGp (k + 1))] at h4
      simp only [vert, dite_eq_left a2] at h1
      simp only [vert, dite_eq_left a3]
      have e1 : (⟨k, a1⟩ : Fin K).succ = ⟨k + 1, a3⟩ := rfl
      have e2 : (⟨k, a1⟩ : Fin K).castSucc = ⟨k, a2⟩ := rfl
      rw [e1, e2, h1, sub_zero] at h4
      exact h4
  have hwall : ∀ j : Fin (K + 6), G 0 (p.1 j.succ) = G 0 (p.1 j.castSucc) := by
    intro j
    have h1 := (wallLen_deriv hp hW j (hGp 0)).unique (hℓ j).ofReal_comp
    rw [Complex.ofReal_zero] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ zeta_ne))
  have hcor : ∀ j, G 0 (p.1 j) = 0 := by
    intro j
    have h0 : ∀ j, G 0 (p.1 j) = G 0 (p.1 0) := fun j => by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => rw [hwall, ih]
    have h1 : G 0 (p.1 (Fin.last (K + 6))) = 0 := hbase 0
    rw [h0, ← h0 (Fin.last (K + 6)), h1]
  have hv : ∀ l : Fin (K + 1), vert p (l + 1) = p.2.1 l := fun l => by simp only [vert, dite_eq_left l.2]
  have glue : Glue (M := K + 1) p (ht p v W) G :=
    { par := hp
      prim := fun k _ => hGp k
      real := ht_real p v hWc
      low := fun l => by rw [← hv]; exact hnext l (Nat.lt_succ_iff.1 l.2)
      high := fun l => by rw [← hv]; exact hbase _
      corner := hcor
      nonempty := Nat.succ_pos _ }
  exact Glue.rigid (M := K + 1) glue hWc hW h3

end RoundLean.Surface
