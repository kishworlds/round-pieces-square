/-
The distortion lemma (first half of Lemma "distortion" of the paper): `z ↦ z^e / e` is, up to a similarity, close to the identity on a disk that
is far from the origin.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

open Metric Set

namespace RoundLean

theorem norm_ge_of_ball {o z : ℂ} {R : ℝ} (hz : ‖z - o‖ ≤ R) : ‖o‖ - R ≤ ‖z‖ := by
  have := norm_sub_norm_le o z
  rw [norm_sub_rev] at this
  linarith

/-- first derivative of `z^e/e` : a Lipschitz bound on the disk -/
theorem cpow_deriv_lipschitz {e R : ℝ} (he1 : e < 1) {o v : ℂ} (hR : R < ‖o‖) (hv : ‖v - o‖ ≤ R)
    (hslit : closedBall o R ⊆ Complex.slitPlane) :
    ‖v ^ ((e : ℂ) - 1) - o ^ ((e : ℂ) - 1)‖ ≤ (1 - e) * (‖o‖ - R) ^ (e - 2) * ‖v - o‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hv
  refine (convex_closedBall o R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => z ^ ((e : ℂ) - 1)) (f' := fun z => ((e : ℂ) - 1) * z ^ ((e : ℂ) - 1 - 1)) ?_ ?_
    (mem_closedBall_self hR0) (by rwa [mem_closedBall, dist_eq_norm])
  · intro z hz
    exact (Complex.hasStrictDerivAt_cpow_const (hslit hz)).hasDerivAt.hasDerivWithinAt
  · intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_ge_of_ball hz
    have h2 : (e : ℂ) - 1 - 1 = ((e - 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (e : ℂ) - 1 = ((e - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, h2, Complex.norm_cpow_real, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)) (by linarith)

/-- **Distortion lemma** (first half of Lemma "distortion" of the paper). -/
theorem distortion {e ρ R : ℝ} (he0 : 0 < e) (he1 : e < 1) {o v : ℂ} (hρ : ‖o‖ = ρ) (hR : R < ρ)
    (hv : ‖v - o‖ ≤ R) (hslit : closedBall o R ⊆ Complex.slitPlane) :
    ‖(v ^ (e : ℂ) / e - o ^ (e : ℂ) / e) / o ^ ((e : ℂ) - 1) - (v - o)‖
      ≤ (1 - e) / 2 * R ^ 2 * ρ ^ (1 - e) * (ρ - R) ^ (e - 2) := by
  subst hρ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hv
  have ho : 0 < ‖o‖ := hR0.trans_lt hR
  have ho' : o ≠ 0 := norm_pos_iff.1 ho
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  set M := (1 - e) * (‖o‖ - R) ^ (e - 2) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  set F : ℂ → ℂ := fun z => z ^ (e : ℂ) / e - o ^ ((e : ℂ) - 1) * z with hF
  have hFd : ∀ z ∈ closedBall o R, HasDerivAt F (z ^ ((e : ℂ) - 1) - o ^ ((e : ℂ) - 1)) z := by
    intro z hz
    have h1 := ((Complex.hasStrictDerivAt_cpow_const (c := (e : ℂ)) (hslit hz)).hasDerivAt.div_const (e : ℂ)).sub
      ((hasDerivAt_id z).const_mul (o ^ ((e : ℂ) - 1)))
    convert h1 using 1
    · rfl
    · rw [mul_one]; field_simp
  set γ : ℝ → ℂ := fun t => o + (t : ℂ) * (v - o) with hγ
  have hγb : ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - o‖ = t * ‖v - o‖ ∧ γ t ∈ closedBall o R := by
    intro t ht
    have h1 : ‖γ t - o‖ = t * ‖v - o‖ := by
      rw [hγ]; simp only [add_sub_cancel_left]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    refine ⟨h1, ?_⟩
    rw [mem_closedBall, dist_eq_norm, h1]
    nlinarith [norm_nonneg (v - o), ht.2, ht.1]
  have hγd : ∀ t : ℝ, HasDerivAt γ (v - o) t := by
    intro t
    have h1 := ((hasDerivAt_id t).ofReal_comp.mul_const (v - o)).const_add o
    simpa [hγ] using h1
  have hcd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => F (γ s) - F o)
      ((γ t ^ ((e : ℂ) - 1) - o ^ ((e : ℂ) - 1)) * (v - o)) t := by
    intro t ht
    exact ((hFd _ (hγb t ht).2).comp_of_eq t (hγd t) rfl).sub_const _
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun s => F (γ s) - F o) (f' := fun t => (γ t ^ ((e : ℂ) - 1) - o ^ ((e : ℂ) - 1)) * (v - o))
    (B := fun t => M * ‖v - o‖ ^ 2 * (t ^ 2 / 2)) (B' := fun t => M * ‖v - o‖ ^ 2 * t)
    (fun t ht => (hcd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hcd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [hγ])
    (fun t => by
      have h1 := ((hasDerivAt_pow 2 t).div_const 2).const_mul (M * ‖v - o‖ ^ 2)
      convert h1 using 1
      norm_num)
    (fun t ht => by
      have h1 := hγb t ⟨ht.1, ht.2.le⟩
      have h2 := cpow_deriv_lipschitz he1 hR (mem_closedBall_iff_norm.1 h1.2) hslit
      rw [norm_mul]
      calc ‖γ t ^ ((e : ℂ) - 1) - o ^ ((e : ℂ) - 1)‖ * ‖v - o‖ ≤ (M * ‖γ t - o‖) * ‖v - o‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = M * ‖v - o‖ ^ 2 * t := by rw [h1.1]; ring)
    (right_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 = v := by rw [hγ]; simp
  simp only [hγ1] at key
  have hD : o ^ ((e : ℂ) - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => ho' h.1
  have hnD : ‖o ^ ((e : ℂ) - 1)‖ = ‖o‖ ^ (e - 1) := by
    rw [show (e : ℂ) - 1 = ((e - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hid : (v ^ (e : ℂ) / e - o ^ (e : ℂ) / e) / o ^ ((e : ℂ) - 1) - (v - o) = (F v - F o) / o ^ ((e : ℂ) - 1) := by
    rw [hF]; field_simp; ring
  rw [hid, norm_div, hnD, div_eq_mul_inv, ← Real.rpow_neg ho.le, neg_sub]
  have h3 : M * ‖v - o‖ ^ 2 * (1 ^ 2 / 2) ≤ M * R ^ 2 * (1 / 2) := by
    have : ‖v - o‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    nlinarith
  calc ‖F v - F o‖ * ‖o‖ ^ (1 - e) ≤ (M * R ^ 2 * (1 / 2)) * ‖o‖ ^ (1 - e) :=
        mul_le_mul_of_nonneg_right (key.trans h3) (Real.rpow_nonneg ho.le _)
    _ = (1 - e) / 2 * R ^ 2 * ‖o‖ ^ (1 - e) * (‖o‖ - R) ^ (e - 2) := by rw [hM]; ring

/-- the bound of the distortion lemma decreases with the distance `ρ`, and `κ` bounds the power from above -/
theorem distortion_bound {e R ρ ρ₀ κ : ℝ} {q : ℕ} (hq : 0 < q) (hqe : 1 - e = 1 / q) (hR0 : 0 ≤ R) (hR : R < ρ₀)
    (hρ : ρ₀ ≤ ρ) (hκ0 : 0 ≤ κ) (hκ : ρ₀ ≤ κ ^ q * (ρ₀ - R)) :
    (1 - e) / 2 * R ^ 2 * ρ ^ (1 - e) * (ρ - R) ^ (e - 2) ≤ (1 - e) / 2 * R ^ 2 * κ / (ρ₀ - R) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : 0 < 1 - e := by rw [hqe]; positivity
  have h1 : 0 < ρ - R := by linarith
  have h2 : 0 < ρ₀ - R := by linarith
  have h3 : ρ ^ (1 - e) * (ρ - R) ^ (e - 2) = (ρ / (ρ - R)) ^ (1 - e) / (ρ - R) := by
    rw [Real.div_rpow (by linarith) h1.le, show e - 2 = -(1 - e) - 1 by ring, Real.rpow_sub_one h1.ne',
      Real.rpow_neg h1.le]
    field_simp
  have h4 : ρ / (ρ - R) ≤ κ ^ q := by
    rw [div_le_iff₀ h1]
    have h5 : 1 ≤ κ ^ q := by
      by_contra hc
      nlinarith
    nlinarith
  have h5 : (ρ / (ρ - R)) ^ (1 - e) ≤ κ := by
    calc (ρ / (ρ - R)) ^ (1 - e) ≤ (κ ^ q) ^ (1 - e) :=
          Real.rpow_le_rpow (div_nonneg (by linarith) h1.le) h4 he.le
      _ = κ := by rw [hqe, one_div]; exact Real.pow_rpow_inv_natCast hκ0 hq.ne'
  have h6 : (ρ / (ρ - R)) ^ (1 - e) / (ρ - R) ≤ κ / (ρ₀ - R) :=
    div_le_div₀ hκ0 h5 h2 (by linarith)
  calc (1 - e) / 2 * R ^ 2 * ρ ^ (1 - e) * (ρ - R) ^ (e - 2)
      = (1 - e) / 2 * R ^ 2 * (ρ ^ (1 - e) * (ρ - R) ^ (e - 2)) := by ring
    _ ≤ (1 - e) / 2 * R ^ 2 * (κ / (ρ₀ - R)) := by
        rw [h3]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

end RoundLean
