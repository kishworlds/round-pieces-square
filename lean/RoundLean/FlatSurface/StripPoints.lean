/-
Use of the primitives of `FlatSurface/StripPrimitive.lean`: the two sides of a horizontal line, the steps `J_k`, the real axis.
-/
import RoundLean.FlatSurface.StripPrimitive

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Surface

section points

variable {m M : ℕ} {p : Param m M} {k : ℕ}

theorem mem_strip_of_im {z w : ℂ} (hz : z ∈ stripT p k) (h : w.im = z.im) : w ∈ stripT p k := by
  simpa only [stripT, mem_ofPred_eq, h] using hz

theorem a_mem (hp : IsParam p) (l : Fin M) (h : k = l ∨ k = l + 1) : p.2.1 l ∈ stripT p k := by
  refine ⟨(hp.pos l).le, fun l' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · exact hp.a.monotone (show l' ≤ l from Fin.le_def.2 (by omega))
  · exact hp.a.monotone (show l ≤ l' from Fin.le_def.2 (by omega))

theorem real_mem (hp : IsParam p) (r : ℝ) : (r : ℂ) ∈ stripT p 0 :=
  ⟨by simp, fun l => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => by simpa using (hp.pos l).le⟩⟩

theorem ne_corner_of_im {z : ℂ} (h : z.im ≠ 0) (j : Fin m) : z ≠ p.1 j := fun h' => h (by rw [h', Complex.ofReal_im])

/-- the primitives with the factor `g` from the two sides of the line through `a_{l+1}` have the same increments to the right -/
theorem line_right (hp : IsParam p) (l : Fin M) {g Φ Φ' : ℂ → ℂ} (h : Prim p l (fun z => fk p l z * g z) Φ)
    (h' : Prim p (l + 1) (fun z => fk p (l + 1) z * g z) Φ') {s : ℝ} (hs : 0 ≤ s) :
    Φ' (p.2.1 l + s) - Φ' (p.2.1 l) = Φ (p.2.1 l + s) - Φ (p.2.1 l) := by
  have m1 := a_mem hp l (k := l) (.inl rfl)
  have m2 := a_mem hp l (k := l + 1) (.inr rfl)
  have him : (p.2.1 l + s).im = (p.2.1 l).im := by simp
  have := h.segment_eq h' m1 (mem_strip_of_im m1 him) m2 (mem_strip_of_im m2 him) (fun t _ j => ne_corner_of_im (by
      simpa using (hp.pos l).ne') j) 1 fun t ht => by
    rw [fk_line_right l (by simp) (by simpa using mul_nonneg ht.1.le hs), one_mul]
  simpa using this

theorem line_left (hp : IsParam p) (l : Fin M) {g Φ Φ' : ℂ → ℂ} (h : Prim p l (fun z => fk p l z * g z) Φ)
    (h' : Prim p (l + 1) (fun z => fk p (l + 1) z * g z) Φ') {s : ℝ} (hs : 0 < s) :
    Φ' (p.2.1 l - s) - Φ' (p.2.1 l) = zeta * (Φ (p.2.1 l - s) - Φ (p.2.1 l)) := by
  have m1 := a_mem hp l (k := l) (.inl rfl)
  have m2 := a_mem hp l (k := l + 1) (.inr rfl)
  have him : (p.2.1 l - s).im = (p.2.1 l).im := by simp
  refine h.segment_eq h' m1 (mem_strip_of_im m1 him) m2 (mem_strip_of_im m2 him) (fun t _ j => ne_corner_of_im (by
      simpa using (hp.pos l).ne') j) zeta fun t ht => ?_
  rw [fk_line_left l (by simp) (by simpa using mul_pos ht.1 hs), mul_assoc]

/-- `J_1, …` as increments of a primitive, with a factor `g` -/
theorem stepJ_prim {p : Param m (M + 1)} (hp : IsParam p) (l : Fin M) {g Φ : ℂ → ℂ} (hg : Continuous g)
    (h : Prim p (l + 1) (fun z => fk p (l + 1) z * g z) Φ) :
    ∫ t in (0 : ℝ)..1, fk p (l + 1) (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) *
      g (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) * (p.2.1 l.succ - p.2.1 l.castSucc) =
      Φ (p.2.1 l.succ) - Φ (p.2.1 l.castSucc) := by
  have hi : IntervalIntegrable (fun t : ℝ => fk p (l + 1) (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) *
      g (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)) * (p.2.1 l.succ - p.2.1 l.castSucc)) volume 0 1 := by
    have h1 := (edgeJ m M l).integrable (p := p) hp
    have h2 := h1.mul_continuousOn (g := fun t : ℝ => g (p.2.1 l.castSucc + t * (p.2.1 l.succ - p.2.1 l.castSucc)))
      (hg.comp (by fun_prop)).continuousOn
    refine h2.congr fun t _ => ?_
    simp only [integrand, ← fk_eq]
    ring
  have ha : (p.2.1 l.castSucc).im < (p.2.1 l.succ).im := hp.a Fin.castSucc_lt_succ
  refine h.segment (a_mem hp _ (.inr (by simp))) (a_mem hp _ (.inl (by simp))) (fun t ht j => ne_corner_of_im ?_ j) hi
  rw [seg_im]
  have := mul_nonneg ht.1.le (sub_pos.2 ha).le
  linarith [hp.pos l.castSucc]

theorem stepJ0_prim {p : Param (m + 1) (M + 1)} (hp : IsParam p) {g Φ : ℂ → ℂ} (hg : Continuous g)
    (h : Prim p 0 (fun z => fk p 0 z * g z) Φ) :
    ∫ t in (0 : ℝ)..1, fk p 0 (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) *
      g (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) * (p.2.1 0 - p.1 (Fin.last m)) =
      Φ (p.2.1 0) - Φ (p.1 (Fin.last m)) := by
  have hi : IntervalIntegrable (fun t : ℝ => fk p 0 (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) *
      g (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))) * (p.2.1 0 - p.1 (Fin.last m))) volume 0 1 := by
    have h2 := (stepJ0_integrable hp).mul_continuousOn (g := fun t : ℝ => g (p.1 (Fin.last m) + t * (p.2.1 0 - p.1 (Fin.last m))))
      (hg.comp (by fun_prop)).continuousOn
    refine h2.congr fun t _ => ?_
    ring
  refine h.segment (real_mem hp _) (a_mem hp _ (.inl (by simp))) (fun t ht j => ne_corner_of_im ?_ j) hi
  rw [seg_im]
  have := mul_pos ht.1 (hp.pos 0)
  simp only [Complex.ofReal_im, zero_add, sub_zero]
  exact this.ne'

end points

/-! ### the real axis -/

section axis

variable {m M : ℕ} {p : Param m M}

/-- along an interval of the real axis without corners -/
theorem real_increment (hp : IsParam p) {Φ : ℂ → ℂ} (h : Prim p 0 (fun z => fk p 0 z * 1) Φ) {r s : ℝ} (hrs : r ≤ s)
    (hx : ∀ t ∈ Ioo r s, ∀ j, t ≠ p.1 j) (n : ℕ) (hn : ∀ t ∈ Ioo r s, (Finset.univ.filter fun j => t < p.1 j).card = n) :
    IntegrableOn (fun t : ℝ => ‖fk p 0 t‖) (Ioc r s) ∧ Φ s - Φ r = zeta⁻¹ ^ n * ((∫ t in r..s, ‖fk p 0 t‖ : ℝ) : ℂ) := by
  have hz : zeta⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero zeta_ne)
  have hc : ContinuousOn (fun t : ℝ => (zeta⁻¹ ^ n)⁻¹ * Φ t) (Icc r s) :=
    continuousOn_const.mul (h.cont.comp Complex.continuous_ofReal.continuousOn fun t _ => real_mem hp t)
  have hd : ∀ t ∈ Ioo r s, HasDerivAt (fun t : ℝ => (zeta⁻¹ ^ n)⁻¹ * Φ t) ((‖fk p 0 t‖ : ℝ) : ℂ) t := by
    intro t ht
    have h1 := (h.deriv t (real_mem hp t) fun j h => hx t ht j (Complex.ofReal_injective h)).comp_hasDerivAt t
      (Complex.ofRealCLM.hasDerivAt (x := t)) (.of_forall fun x => real_mem hp x)
    refine (h1.const_mul (zeta⁻¹ ^ n)⁻¹).congr_deriv ?_
    have h2 := fk_real p hp.c t
    rw [hn t ht] at h2
    have h4 : (zeta⁻¹ ^ n)⁻¹ * fk p 0 t = ((‖fk p 0 t‖ : ℝ) : ℂ) := (inv_mul_eq_iff_eq_mul₀ hz).2 h2
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    exact h4
  have hdr : ∀ t ∈ Ioo r s, HasDerivAt (fun t : ℝ => ((zeta⁻¹ ^ n)⁻¹ * Φ t).re) ‖fk p 0 t‖ t := fun t ht =>
    HasDerivAt.congr_deriv (f := fun t : ℝ => ((zeta⁻¹ ^ n)⁻¹ * Φ t).re)
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)) (by simp)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg (Complex.continuous_re.comp_continuousOn hc) hdr fun t _ => norm_nonneg _
  refine ⟨hi, ?_⟩
  have hi' : IntervalIntegrable (fun t : ℝ => ((‖fk p 0 t‖ : ℝ) : ℂ)) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).2 hi.ofReal
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs hc hd hi'
  rw [intervalIntegral.integral_ofReal] at h3
  rw [h3, ← mul_sub, mul_inv_cancel_left₀ hz]

theorem card_wall {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (j : Fin n) {t : ℝ} (ht : t ∈ Ioo (x j.castSucc) (x j.succ)) :
    (Finset.univ.filter fun i => t < x i).card = n - j := by
  have e : (Finset.univ.filter fun i => t < x i) = Finset.Ioi j.castSucc := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · intro h
      exact hx.lt_iff_lt.1 (ht.1.trans h)
    · intro h
      exact ht.2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.1 h))
  rw [e, Fin.card_Ioi]
  simp

theorem wall_no_corner {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (j : Fin n) {t : ℝ} (ht : t ∈ Ioo (x j.castSucc) (x j.succ))
    (i : Fin (n + 1)) : t ≠ x i := by
  rintro rfl
  exact absurd (Fin.castSucc_lt_iff_succ_le.1 (hx.lt_iff_lt.1 ht.1)) (not_le.2 (hx.lt_iff_lt.1 ht.2))

end axis

/-- two primitives of the same function differ by a constant -/
theorem Prim.unique {m M : ℕ} {p : Param m M} {k : ℕ} (hp : IsParam p) {φ G G' : ℂ → ℂ} (h : Prim p k φ G) (h' : Prim p k φ G')
    {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripT p k) : G z - G w = G' z - G' w := by
  have hS : ∃ c, ∀ z ∈ stripS p k, G z - G' z = c := by
    obtain ⟨w, hw⟩ := stripS_nonempty hp k
    refine ⟨G w - G' w, fun z hz => ?_⟩
    have h1 := (stripS_convex p k).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => G z - G' z) (f' := fun _ => 0) (C := 0)
      (fun y hy => by
        have h2 := (h.interior hy).sub (h'.interior hy)
        rw [sub_self] at h2
        exact h2.hasDerivWithinAt) (fun y _ => by simp) hw hz
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  obtain ⟨c, hc⟩ := hS
  have hT : ∀ z ∈ stripT p k, G z - G' z = c := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => G z - G' z) (stripS p k) z := ((h.cont z hz).sub (h'.cont z hz)).mono stripS_subset
    have : (𝓝[stripS p k] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (stripT_subset_closure hp k hz)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hc y hy).symm
  linear_combination hT z hz - hT w hw

end RoundLean.Surface
