/-
The length along the walls: `lenA p x` is the length of the real axis up to `x`, and `OnWall` in terms of it.
-/
import RoundLean.FlatSurface.Atlas
import RoundLean.FlatSurface.Development

open Metric Set Filter Topology MeasureTheory

namespace RoundLean.Assembly

variable {K : ℕ}

/-! ### the length along the axis -/

/-- the length element on the axis -/
noncomputable def len (p : Par K) (r : ℝ) : ℝ := ‖Surface.fk p 0 (r : ℂ)‖
/-- the length from `-∞` to `x` -/
noncomputable def lenA (p : Par K) (x : ℝ) : ℝ := ∫ r in Iic x, len p r
/-- the length of the whole axis -/
noncomputable def lenT (p : Par K) : ℝ := ∫ r, len p r

section len
variable {p : Par K}

theorem len_integrable (hp : Surface.IsParam p) : Integrable (len p) := (Surface.fk_real_integrable hp).norm

theorem len_six (p : Par K) (r : ℝ) : len p r ^ 6 = ‖sextic p r‖ := by
  rw [len, ← norm_pow, Surface.fk_six]; rfl

theorem len_continuousAt {x : ℝ} (hx : ∀ j, x ≠ p.1 j) : ContinuousAt (len p) x := by
  have h1 : len p = fun r : ℝ => ‖sextic p r‖ ^ (((6 : ℕ) : ℝ)⁻¹) := by
    funext r
    rw [← len_six]
    exact (Real.pow_rpow_inv_natCast (x := len p r) (n := 6) (norm_nonneg _) (by norm_num)).symm
  have h2 : ContinuousAt (fun t : ℂ => sexticOn p Finset.univ (x + t)) 0 :=
    (sexticOn_analytic p fun j _ h => hx j (by exact_mod_cast h)).continuousAt
  have h3 : ContinuousAt (fun r : ℝ => ((r - x : ℝ) : ℂ)) x := (Complex.continuous_ofReal.comp (continuous_sub_right x)).continuousAt
  have h4 : ContinuousAt (fun r : ℝ => sextic p r) x := by
    have h5 : ContinuousAt (fun r : ℝ => sexticOn p Finset.univ (x + ((r - x : ℝ) : ℂ))) x :=
      ContinuousAt.comp (g := fun t : ℂ => sexticOn p Finset.univ (x + t)) (f := fun r : ℝ => ((r - x : ℝ) : ℂ)) (by simpa using h2) h3
    refine h5.congr (Eventually.of_forall fun r => ?_)
    simp only [sextic_eq]; congr 1; push_cast; ring
  rw [h1]
  exact h4.norm.rpow_const (Or.inr (by positivity))

theorem lenA_sub (hp : Surface.IsParam p) (a b : ℝ) : ∫ r in a..b, len p r = lenA p b - lenA p a :=
  (intervalIntegral.integral_Iic_sub_Iic (len_integrable hp).integrableOn (len_integrable hp).integrableOn).symm

theorem lenA_Ioi (hp : Surface.IsParam p) (a : ℝ) : ∫ r in Ioi a, len p r = lenT p - lenA p a := by
  have := intervalIntegral.integral_Iic_add_Ioi (b := a) (len_integrable hp).integrableOn (len_integrable hp).integrableOn
  unfold lenT lenA; linarith

theorem lenA_wallInf (hp : Surface.IsParam p) : wallInf p = lenT p - lenA p (p.1 (Fin.last (K + 6))) + lenA p (p.1 0) := by
  have h1 := lenA_Ioi hp (p.1 (Fin.last (K + 6)))
  have h2 : ∫ r in Iio (p.1 0), len p r = lenA p (p.1 0) := (integral_Iic_eq_integral_Iio (f := len p)).symm
  rw [← h1, ← h2]; rfl

theorem lenA_continuous (hp : Surface.IsParam p) : Continuous (lenA p) := by
  have h1 : Continuous fun b => ∫ r in (0 : ℝ)..b, len p r :=
    intervalIntegral.continuous_primitive (fun a b => (len_integrable hp).intervalIntegrable) 0
  have h2 : lenA p = fun b => lenA p 0 + ∫ r in (0 : ℝ)..b, len p r := by funext b; rw [lenA_sub hp]; ring
  rw [h2]; exact continuous_const.add h1

theorem lenA_hasDerivAt (hp : Surface.IsParam p) {x : ℝ} (hx : ∀ j, x ≠ p.1 j) : HasDerivAt (lenA p) (len p x) x := by
  have h1 : HasDerivAt (fun b => ∫ r in (0 : ℝ)..b, len p r) (len p x) x :=
    intervalIntegral.integral_hasDerivAt_right (len_integrable hp).intervalIntegrable
      (len_integrable hp).aestronglyMeasurable.stronglyMeasurableAtFilter (len_continuousAt hx)
  have h2 : lenA p = fun b => lenA p 0 + ∫ r in (0 : ℝ)..b, len p r := by funext b; rw [lenA_sub hp]; ring
  rw [h2]; exact h1.const_add _

theorem lenA_atBot (hp : Surface.IsParam p) {l : Filter ℝ} [l.IsCountablyGenerated] {Y : ℝ → ℝ} (h : Tendsto Y l atBot) :
    Tendsto (fun t => lenA p (Y t)) l (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Iic 0 (len_integrable hp).integrableOn h
  have h2 := (tendsto_const_nhds (x := lenA p 0)).sub h1
  have e : lenA p 0 - ∫ x in Iic (0 : ℝ), len p x = 0 := sub_self _
  rw [e] at h2
  refine h2.congr fun t => ?_
  rw [lenA_sub hp]; ring

theorem lenA_atTop (hp : Surface.IsParam p) {l : Filter ℝ} [l.IsCountablyGenerated] {Y : ℝ → ℝ} (h : Tendsto Y l atTop) :
    Tendsto (fun t => lenA p (Y t)) l (𝓝 (lenT p)) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (len_integrable hp).integrableOn h
  have h2 := (tendsto_const_nhds (x := lenA p 0)).add h1
  rw [lenA_Ioi hp, add_sub_cancel] at h2
  refine h2.congr fun t => ?_
  rw [lenA_sub hp]; ring

/-- a point that moves with the speed `1 / len` moves by the time in the length -/
theorem lenA_curve (hp : Surface.IsParam p) {a b : ℝ} {Y Y' : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t ∧ (∀ j, Y t ≠ p.1 j) ∧
    Y' t * len p (Y t) = 1) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : lenA p (Y t) - lenA p (Y s) = t - s := by
  have hd : ∀ τ ∈ Ioo a b, HasDerivAt (fun τ => lenA p (Y τ) - τ) 0 τ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := h τ hτ
    have h4 := ((lenA_hasDerivAt hp h2).comp τ h1).sub (hasDerivAt_id τ)
    refine h4.congr_deriv ?_
    linarith
  have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => (hd τ hτ).deriv) hs ht
  linarith

end len

/-! ### positions on the walls -/

section pos
variable {p : Par K}

/-- `OnWall` in terms of `lenA` -/
theorem onWall_iff (hp : Surface.IsParam p) (j : ℕ) (w : ℂ) (s : ℝ) : OnWall p j w s ↔
    (∃ (h : j < K + 6) (x : ℝ), p.1 (Fin.castSucc ⟨j, h⟩) < x ∧ x < p.1 (Fin.succ ⟨j, h⟩) ∧ w = cay x ∧
      s = lenA p x - lenA p (p.1 (Fin.castSucc ⟨j, h⟩))) ∨
    j = K + 6 ∧
      ((∃ x : ℝ, p.1 (Fin.last (K + 6)) < x ∧ w = cay x ∧ s = lenA p x - lenA p (p.1 (Fin.last (K + 6)))) ∨
        (w = 1 ∧ s = lenT p - lenA p (p.1 (Fin.last (K + 6)))) ∨
        ∃ x : ℝ, x < p.1 0 ∧ w = cay x ∧ s = lenT p - lenA p (p.1 (Fin.last (K + 6))) + lenA p x) := by
  have e1 : ∀ a b : ℝ, ∫ r in a..b, ‖Surface.fk p 0 (r : ℂ)‖ = lenA p b - lenA p a := lenA_sub hp
  have e2 : ∀ a : ℝ, ∫ r in Ioi a, ‖Surface.fk p 0 (r : ℂ)‖ = lenT p - lenA p a := lenA_Ioi hp
  unfold OnWall
  simp only [e1, e2, lenA_wallInf hp]
  have e3 : ∀ x : ℝ, lenT p - lenA p (p.1 (Fin.last (K + 6))) + lenA p (p.1 0) - (lenA p (p.1 0) - lenA p x) =
      lenT p - lenA p (p.1 (Fin.last (K + 6))) + lenA p x := fun x => by ring
  simp only [e3]

theorem cay_real_inj {x y : ℝ} (h : cay x = cay y) : x = y := by
  exact_mod_cast cay_inj (add_I_ne (by simp)) (add_I_ne (by simp)) h

/-- a point is on one wall, at one place -/
theorem onWall_unique (hp : Surface.IsParam p) {j j' : ℕ} {w : ℂ} {s s' : ℝ} (h : OnWall p j w s) (h' : OnWall p j' w s') : j = j' ∧ s = s' := by
  rw [onWall_iff hp] at h h'
  have hmono := hp.x.monotone
  have h0 : p.1 0 ≤ p.1 (Fin.last (K + 6)) := hmono (Fin.zero_le _)
  have lo : ∀ (i : ℕ) (hi : i < K + 6), p.1 0 ≤ p.1 (Fin.castSucc ⟨i, hi⟩) := fun i hi => hmono (Fin.zero_le _)
  have up : ∀ (i : ℕ) (hi : i < K + 6), p.1 (Fin.succ ⟨i, hi⟩) ≤ p.1 (Fin.last (K + 6)) := fun i hi => hmono (Fin.le_last _)
  rcases h with ⟨hj, x, h1, h2, h3, h4⟩ | ⟨hj, h⟩
  · rcases h' with ⟨hj', x', h1', h2', h3', h4'⟩ | ⟨hj', h'⟩
    · have e := cay_real_inj (h3.symm.trans h3')
      subst e
      have e : j = j' := by
        rcases lt_trichotomy j j' with hlt | heq | hlt
        · have : p.1 (Fin.succ ⟨j, hj⟩) ≤ p.1 (Fin.castSucc ⟨j', hj'⟩) := hmono (by rw [Fin.le_def]; simp; omega)
          linarith
        · exact heq
        · have : p.1 (Fin.succ ⟨j', hj'⟩) ≤ p.1 (Fin.castSucc ⟨j, hj⟩) := hmono (by rw [Fin.le_def]; simp; omega)
          linarith
      subst e
      exact ⟨rfl, h4.trans h4'.symm⟩
    · have a1 := lo j hj
      have a2 := up j hj
      rcases h' with ⟨x', h1', h3', -⟩ | ⟨h3', -⟩ | ⟨x', h1', h3', -⟩
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
      · exact absurd (h3.symm.trans h3') (cay_ne_one _)
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
  · rcases h' with ⟨hj', x', h1', h2', h3', h4'⟩ | ⟨hj', h'⟩
    · have a1 := lo j' hj'
      have a2 := up j' hj'
      rcases h with ⟨x, h1, h3, -⟩ | ⟨h3, -⟩ | ⟨x, h1, h3, -⟩
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
      · exact absurd (h3'.symm.trans h3) (cay_ne_one _)
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
    · refine ⟨hj.trans hj'.symm, ?_⟩
      rcases h with ⟨x, h1, h3, h4⟩ | ⟨h3, h4⟩ | ⟨x, h1, h3, h4⟩ <;> rcases h' with ⟨x', h1', h3', h4'⟩ | ⟨h3', h4'⟩ | ⟨x', h1', h3', h4'⟩
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; exact h4.trans h4'.symm
      · exact absurd (h3.symm.trans h3') (cay_ne_one _)
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
      · exact absurd (h3'.symm.trans h3) (cay_ne_one _)
      · exact h4.trans h4'.symm
      · exact absurd (h3'.symm.trans h3) (cay_ne_one _)
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; linarith
      · exact absurd (h3.symm.trans h3') (cay_ne_one _)
      · have e := cay_real_inj (h3.symm.trans h3'); subst e; exact h4.trans h4'.symm

/-- every point of the circle that is not a corner is on a wall -/
theorem onWall_exists (hp : Surface.IsParam p) {x : ℝ} (hx : ∀ j, x ≠ p.1 j) : ∃ j < K + 7, ∃ s, OnWall p j (cay x) s := by
  by_cases h0 : x < p.1 0
  · exact ⟨K + 6, by omega, _, (onWall_iff hp _ _ _).2 (Or.inr ⟨rfl, Or.inr (Or.inr ⟨x, h0, rfl, rfl⟩)⟩)⟩
  have h0' : p.1 0 < x := lt_of_le_of_ne (not_lt.1 h0) (hx 0).symm
  have key : ∀ n (hn : n < K + 7), (∃ (i : ℕ) (hi : i < K + 6), p.1 (Fin.castSucc ⟨i, hi⟩) < x ∧ x < p.1 (Fin.succ ⟨i, hi⟩)) ∨ p.1 ⟨n, hn⟩ < x := by
    intro n
    induction n with
    | zero => intro hn; exact Or.inr h0'
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne (hx ⟨n + 1, hn⟩) with h1 | h1
        · exact Or.inl ⟨n, by omega, h, h1⟩
        · exact Or.inr h1
  rcases key (K + 6) (by omega) with ⟨i, hi, h1, h2⟩ | h
  · exact ⟨i, by omega, _, (onWall_iff hp _ _ _).2 (Or.inl ⟨hi, x, h1, h2, rfl, rfl⟩)⟩
  · exact ⟨K + 6, by omega, _, (onWall_iff hp _ _ _).2 (Or.inr ⟨rfl, Or.inl ⟨x, h, rfl, rfl⟩⟩)⟩

theorem onWall_one (hp : Surface.IsParam p) : ∃ j < K + 7, ∃ s, OnWall p j 1 s :=
  ⟨K + 6, by omega, _, (onWall_iff hp _ _ _).2 (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩

end pos

end RoundLean.Assembly
