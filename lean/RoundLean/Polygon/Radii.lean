/-
The two radii of a convex piece are attained, and the inscribed disk of a polygon never touches the enclosing circle.
-/
import RoundLean.Polygon.Aspect
import RoundLean.LowerBound.Constant

open Metric Set

namespace RoundLean

theorem closedBall_subset_iff {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {P : Set ℂ} :
    closedBall c r ⊆ P ↔ ∀ u ∈ closedBall (0:ℂ) 1, c + (r:ℂ) * u ∈ P := by
  constructor
  · intro h u hu
    apply h
    rw [mem_closedBall, dist_eq_norm] at *
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    rw [sub_zero] at hu
    nlinarith [norm_nonneg u]
  · intro h x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0] at hx
      have h1 : x = c := sub_eq_zero.1 (norm_le_zero_iff.1 hx)
      have h2 := h 0 (by simp)
      rw [mul_zero, add_zero] at h2
      rwa [h1]
    · have := h ((x - c) / r) (by
        rw [mem_closedBall, dist_eq_norm, sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h0, div_le_one h0]
        exact hx)
      have hne : (r:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      rwa [mul_div_cancel₀ _ hne, add_sub_cancel] at this

theorem IsConvexPiece.isCompact {P : Set ℂ} (h : IsConvexPiece P) : IsCompact P := by
  obtain ⟨⟨s, rfl⟩, _⟩ := h
  exact (s.finite_toSet).isCompact_convexHull ℝ

theorem IsConvexPiece.convex {P : Set ℂ} (h : IsConvexPiece P) : Convex ℝ P := by
  obtain ⟨⟨s, rfl⟩, _⟩ := h
  exact convex_convexHull ℝ _

/-- the inner radius is attained -/
theorem IsConvexPiece.exists_inner {P : Set ℂ} (h : IsConvexPiece P) :
    ∃ c, closedBall c (inRadius P) ⊆ P := by
  obtain ⟨c₀, o, r₀, R, hr₀, h1, h2⟩ := h.disks
  have hPc := h.isCompact
  set K : Set (ℂ × ℝ) := {q | q.1 ∈ P ∧ 0 ≤ q.2 ∧ q.2 ≤ R ∧ ∀ u ∈ closedBall (0:ℂ) 1, q.1 + (q.2:ℂ) * u ∈ P}
    with hK
  have hKcl : IsClosed K := by
    have e : K = (Prod.fst ⁻¹' P) ∩ ((Prod.snd ⁻¹' Icc 0 R) ∩
        ⋂ u ∈ closedBall (0:ℂ) 1, (fun q : ℂ × ℝ => q.1 + (q.2:ℂ) * u) ⁻¹' P) := by
      ext q
      simp only [hK, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_iInter]
      tauto
    rw [e]
    refine (hPc.isClosed.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter ?_)
    refine isClosed_biInter fun u _ => hPc.isClosed.preimage ?_
    fun_prop
  have hKc : IsCompact K := by
    apply (hPc.prod (isCompact_Icc (a := (0:ℝ)) (b := R))).of_isClosed_subset hKcl
    rintro q ⟨a1, a2, a3, _⟩
    exact ⟨a1, a2, a3⟩
  have mem : ∀ {c : ℂ} {r : ℝ}, 0 ≤ r → closedBall c r ⊆ P → (c, r) ∈ K := by
    intro c r hr hc
    exact ⟨hc (mem_closedBall_self hr), hr, radius_le hr (hc.trans h2), (closedBall_subset_iff hr).1 hc⟩
  obtain ⟨⟨c, r⟩, ⟨_, b2, _, b4⟩, hmax⟩ := hKc.exists_isMaxOn ⟨_, mem hr₀.le h1⟩ continuous_snd.continuousOn
  have hcr : closedBall c r ⊆ P := (closedBall_subset_iff b2).2 b4
  refine ⟨c, (closedBall_subset_closedBall ?_).trans hcr⟩
  unfold inRadius
  refine csSup_le ⟨r, b2, c, hcr⟩ ?_
  rintro r' ⟨hr', c', hc'⟩
  exact hmax (mem hr' hc')

/-- the outer radius is attained -/
theorem IsConvexPiece.exists_outer {P : Set ℂ} (h : IsConvexPiece P) :
    ∃ o, P ⊆ closedBall o (outRadius P) := by
  obtain ⟨c₀, o, r₀, R, hr₀, h1, h2⟩ := h.disks
  have hc₀ : c₀ ∈ P := h1 (mem_closedBall_self hr₀.le)
  have hR : 0 ≤ R := hr₀.le.trans (radius_le hr₀.le (h1.trans h2))
  set K : Set (ℂ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ R ∧ ∀ p ∈ P, dist p q.1 ≤ q.2} with hK
  have hKcl : IsClosed K := by
    have e : K = (Prod.snd ⁻¹' Icc 0 R) ∩ ⋂ p ∈ P, {q : ℂ × ℝ | dist p q.1 ≤ q.2} := by
      ext q
      simp only [hK, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_iInter]
      tauto
    rw [e]
    refine (isClosed_Icc.preimage continuous_snd).inter ?_
    refine isClosed_biInter fun p _ => isClosed_le ?_ ?_ <;> fun_prop
  have hKc : IsCompact K := by
    apply ((isCompact_closedBall c₀ R).prod (isCompact_Icc (a := (0:ℝ)) (b := R))).of_isClosed_subset hKcl
    rintro q ⟨a1, a2, a3⟩
    refine ⟨?_, a1, a2⟩
    rw [mem_closedBall, dist_comm]
    exact (a3 c₀ hc₀).trans a2
  obtain ⟨⟨o', R'⟩, ⟨b1, b2, b3⟩, hmin⟩ := hKc.exists_isMinOn ⟨(o, R), hR, le_rfl, fun p hp => h2 hp⟩
    continuous_snd.continuousOn
  refine ⟨o', fun p hp => ?_⟩
  rw [mem_closedBall]
  refine (b3 p hp).trans ?_
  unfold outRadius
  refine le_csInf ⟨R, hR, o, h2⟩ ?_
  rintro R'' ⟨hR'', o'', ho''⟩
  rcases le_total R'' R with h3 | h3
  · exact hmin (show (o'', R'') ∈ K from ⟨hR'', h3, fun p hp => ho'' hp⟩)
  · exact b2.trans h3

/-- a finite family of positive slacks dominates a multiple of the distances -/
theorem exists_slope (s : Finset ℂ) (f g : ℂ → ℝ) (hf : ∀ v ∈ s, 0 ≤ f v) (hg : ∀ v ∈ s, 0 ≤ g v)
    (h : ∀ v ∈ s, g v = 0 → f v = 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ s, δ * f v ≤ g v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, h1⟩ := ih (fun v hv => hf v (by simp [hv])) (fun v hv => hg v (by simp [hv]))
      (fun v hv => h v (by simp [hv]))
    have ha := hf a (by simp)
    have ha' := hg a (by simp)
    obtain ⟨δ', hδ', h2⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' * f a ≤ g a := by
      rcases ha'.eq_or_lt with h0 | h0
      · exact ⟨1, one_pos, by rw [h a (by simp) h0.symm, ← h0]; simp⟩
      · refine ⟨g a / (f a + 1), by positivity, ?_⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    refine ⟨min δ δ', lt_min hδ hδ', fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha).trans h2
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf v hv)).trans (h1 v hv')

theorem cs_aux {a b x y R : ℝ} (h : x ^ 2 + y ^ 2 ≤ R ^ 2) (hab : a ^ 2 + b ^ 2 = 1) (hR : 0 ≤ R) :
    x * a + y * b ≤ R := by
  apply le_of_sq _ hR
  have : (x * a + y * b) ^ 2 + (x * b - y * a) ^ 2 = (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) := by ring
  rw [hab, mul_one] at this
  nlinarith [sq_nonneg (x * b - y * a)]

theorem norm_sq_sub (p q : ℂ) : ‖p - q‖ ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

/-- A disk inside a convex polygon does not touch a circle around the polygon. -/
theorem no_touch {s : Finset ℂ} {c o : ℂ} {r R : ℝ} (hr : 0 < r)
    (h1 : closedBall c r ⊆ convexHull ℝ (s : Set ℂ)) (h2 : convexHull ℝ (s : Set ℂ) ⊆ closedBall o R) :
    dist c o + r < R := by
  -- the unit vector `(a, b)` from `o` to `c`
  obtain ⟨a, b, hab, hre, him⟩ : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ c.re - o.re = dist c o * a ∧
      c.im - o.im = dist c o * b := by
    rcases eq_or_ne c o with rfl | hne
    · exact ⟨1, 0, by norm_num, by simp, by simp⟩
    · have hd : dist c o ≠ 0 := dist_ne_zero.2 hne
      have e : dist c o ^ 2 = (c.re - o.re) ^ 2 + (c.im - o.im) ^ 2 := by
        rw [dist_eq_norm, norm_sq_sub]
      refine ⟨(c.re - o.re) / dist c o, (c.im - o.im) / dist c o, ?_, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, ← e, div_self (pow_ne_zero 2 hd)]
      · rw [mul_div_cancel₀ _ hd]
      · rw [mul_div_cancel₀ _ hd]
  obtain ⟨d, hd⟩ : ∃ d, d = dist c o := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; exact dist_nonneg
  rw [← hd] at hre him ⊢
  -- points of the disk
  have hball : ∀ p q : ℝ, p ^ 2 + q ^ 2 ≤ r ^ 2 → (⟨c.re + p, c.im + q⟩ : ℂ) ∈ convexHull ℝ (s : Set ℂ) := by
    intro p q hpq
    apply h1
    rw [mem_closedBall, dist_eq_norm]
    apply le_of_sq _ hr.le
    rw [norm_sq_sub]
    simp only
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hpq
  have hsq : ∀ p ∈ convexHull ℝ (s : Set ℂ), 0 ≤ R ∧ (p.re - o.re) ^ 2 + (p.im - o.im) ^ 2 ≤ R ^ 2 := by
    intro p hp
    have h3 := h2 hp
    rw [mem_closedBall, dist_eq_norm] at h3
    refine ⟨(norm_nonneg _).trans h3, ?_⟩
    rw [← norm_sq_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hz := hball (r * a) (r * b) (by
    have : (r * a) ^ 2 + (r * b) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [this, hab, mul_one])
  obtain ⟨hR0, hz2⟩ := hsq _ hz
  have hle : d + r ≤ R := by
    apply le_of_sq _ hR0
    refine le_trans (le_of_eq ?_) hz2
    simp only
    rw [show c.re + r * a - o.re = (d + r) * a by linear_combination hre,
      show c.im + r * b - o.im = (d + r) * b by linear_combination him]
    linear_combination -(d + r) ^ 2 * hab
  rcases hle.lt_or_eq with h | heq
  · exact h
  exfalso
  obtain ⟨z, hzr, hzi⟩ : ∃ z : ℂ, z.re - o.re = R * a ∧ z.im - o.im = R * b :=
    ⟨⟨o.re + R * a, o.im + R * b⟩, by simp, by simp⟩
  -- the slack vanishes at the touching point only
  obtain ⟨δ, hδ, hs⟩ := exists_slope s (fun v => ‖v - z‖)
    (fun v => R - ((v.re - o.re) * a + (v.im - o.im) * b)) (fun v _ => norm_nonneg _)
    (fun v hv => by
      have h3 := (hsq v (subset_convexHull ℝ _ hv)).2
      have := cs_aux h3 hab hR0
      linarith)
    (fun v hv h0 => by
      have h3 := (hsq v (subset_convexHull ℝ _ hv)).2
      have h4 : ‖v - z‖ ^ 2 ≤ 0 := by
        rw [norm_sq_sub]
        have e : (v.re - z.re) ^ 2 + (v.im - z.im) ^ 2 = ((v.re - o.re) ^ 2 + (v.im - o.im) ^ 2)
            - 2 * R * ((v.re - o.re) * a + (v.im - o.im) * b) + R ^ 2 := by
          rw [show v.re - z.re = (v.re - o.re) - R * a by linear_combination -hzr,
            show v.im - z.im = (v.im - o.im) - R * b by linear_combination -hzi]
          linear_combination R ^ 2 * hab
        have h0' : (v.re - o.re) * a + (v.im - o.im) * b = R := by linarith
        rw [e, h0']
        nlinarith
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (by positivity)))
  have hconv : Convex ℝ {p : ℂ | δ * ‖p - z‖ + ((p.re - o.re) * a + (p.im - o.im) * b) ≤ R} := by
    intro p hp q hq α β hα hβ hαβ
    simp only [mem_ofPred_eq] at *
    obtain rfl : β = 1 - α := by linarith
    have e1 : α • p + (1 - α) • q - z = α • (p - z) + (1 - α) • (q - z) := by module
    have e2 : ‖α • (p - z) + (1 - α) • (q - z)‖ ≤ α * ‖p - z‖ + (1 - α) * ‖q - z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ]
    have e3 : (α • p + (1 - α) • q).re = α * p.re + (1 - α) * q.re := by simp
    have e4 : (α • p + (1 - α) • q).im = α * p.im + (1 - α) * q.im := by simp
    rw [e1, e3, e4]
    have := mul_le_mul_of_nonneg_left e2 hδ.le
    linarith [mul_le_mul_of_nonneg_left hp hα, mul_le_mul_of_nonneg_left hq hβ]
  have hall : convexHull ℝ (s : Set ℂ) ⊆
      {p : ℂ | δ * ‖p - z‖ + ((p.re - o.re) * a + (p.im - o.im) * b) ≤ R} :=
    convexHull_min (fun v hv => by have := hs v hv; simp only [mem_ofPred_eq] at *; linarith) hconv
  -- a point of the small circle close to the touching point
  obtain ⟨u, hu⟩ : ∃ u, u = δ / 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨C, D, hCD, hD0, hCD2⟩ : ∃ C D : ℝ, C ^ 2 + D ^ 2 = 1 ∧ 0 < D ∧ 1 - C = u * D := by
    refine ⟨(1 - u ^ 2) / (1 + u ^ 2), 2 * u / (1 + u ^ 2), ?_, by positivity, ?_⟩
    · field_simp; ring
    · field_simp; ring
  have hp := hall (hball (r * (C * a - D * b)) (r * (C * b + D * a)) (by
    have : (r * (C * a - D * b)) ^ 2 + (r * (C * b + D * a)) ^ 2 = r ^ 2 * ((C ^ 2 + D ^ 2) * (a ^ 2 + b ^ 2)) := by
      ring
    rw [this, hCD, hab]; linarith))
  simp only [mem_ofPred_eq] at hp
  have hdist : r * D ≤ ‖(⟨c.re + r * (C * a - D * b), c.im + r * (C * b + D * a)⟩ : ℂ) - z‖ := by
    apply le_of_sq _ (norm_nonneg _)
    rw [norm_sq_sub]
    simp only
    rw [show c.re + r * (C * a - D * b) - z.re = r * ((C - 1) * a - D * b) by
        rw [← heq] at hzr; linear_combination hre - hzr,
      show c.im + r * (C * b + D * a) - z.im = r * ((C - 1) * b + D * a) by
        rw [← heq] at hzi; linear_combination him - hzi]
    have : (r * ((C - 1) * a - D * b)) ^ 2 + (r * ((C - 1) * b + D * a)) ^ 2
        = r ^ 2 * (((C - 1) ^ 2 + D ^ 2) * (a ^ 2 + b ^ 2)) := by ring
    rw [this, hab]
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (C - 1))]
  have hval : (c.re + r * (C * a - D * b) - o.re) * a + (c.im + r * (C * b + D * a) - o.im) * b = d + r * C := by
    linear_combination a * hre + b * him + (d + r * C) * hab
  rw [hval] at hp
  have h7 := mul_le_mul_of_nonneg_left hdist hδ.le
  have h8 : δ * (r * D) ≤ u * (r * D) := by
    have : u * (r * D) = r * (1 - C) := by rw [hCD2]; ring
    rw [this]; linarith
  have h9 : 0 < r * D := by positivity
  have := le_of_mul_le_mul_right h8 h9
  linarith

end RoundLean
