/-
Near every parameter there are, for all small mesh sizes `δ`, parameters whose steps `J_k` lie in the lattice
`δ ℤ[ζ]` and whose walls are odd multiples of `δ` (the theorem on lattice points of the parameters in Section 5 of the paper; by the inverse function theorem).
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import RoundLean.FlatSurface.Kernel
import RoundLean.FlatSurface.FlatCharts

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Surface

variable {K : ℕ}

/-- the target of the measuring map: the first three corners, `ℓ_1`, `ℓ_2, …, ℓ_m`, `J_0, …, J_{M-2}` -/
abbrev Tgt (K : ℕ) : Type := (Fin 3 → ℝ) × ℝ × (Fin (K + 6) → ℝ) × (Fin K → ℂ)

noncomputable def meas (p : Param (K + 6 + 1) (K + 1)) : Tgt K :=
  (fun j => p.1 ⟨j, by omega⟩, wallInf p, fun j => wallLen j p, fun k => stepN p k)

theorem meas_contDiffOn (K : ℕ) : ContDiffOn ℝ 1 (meas (K := K)) {p | IsParam p} := by
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk (wallInf_contDiffOn K 1) (ContDiffOn.prodMk ?_ ?_))
  · exact contDiffOn_pi.2 fun j => ContDiff.contDiffOn (by fun_prop)
  · exact contDiffOn_pi.2 fun j => wallLen_contDiffOn _ _ j 1
  · exact contDiffOn_pi.2 fun k => stepN_contDiffOn _ _ k 1

theorem zeta_one_sub : zeta * (1 - zeta) = 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta] <;> nlinarith

/-- the last step in terms of the others -/
theorem last_step {p : Param (K + 6 + 1) (K + 1)} (hp : IsParam p) : stepN p K =
    zeta * ((wallInf p : ℂ) + ∑ j : Fin (K + 6), zeta ^ ((j : ℕ) + 1) * wallLen j p -
      ∑ k : Fin K, (1 - zeta ^ (K + 1 - (k : ℕ))) * stepN p k) := by
  have h := (closing hp).2.2
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun k => (1 - zeta ^ (K + 1 - k)) * stepN p k) K, Nat.add_sub_cancel_left,
    pow_one] at h
  rw [h, add_sub_cancel_left, ← mul_assoc, zeta_one_sub, one_mul]

/-- the derivative of the measuring map is injective -/
theorem meas_injective {p : Param (K + 6 + 1) (K + 1)} (hp : IsParam p) {L : Param (K + 6 + 1) (K + 1) →L[ℝ] Tgt K}
    (hL : HasFDerivAt meas L p) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hline : HasDerivAt (fun ε : ℝ => p + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h0 : HasDerivAt (fun ε : ℝ => meas (p + ε • v)) 0 0 := by
    have hL' : HasFDerivAt meas L (p + (0 : ℝ) • v) := by simpa using hL
    have := hL'.comp_hasDerivAt (0 : ℝ) hline
    rwa [hv] at this
  have h1 : HasDerivAt (fun ε : ℝ => fun j : Fin 3 => (p + ε • v).1 ⟨j, by omega⟩) 0 0 :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (ℝ × (Fin (K + 6) → ℝ) × (Fin K → ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have h2 : HasDerivAt (fun ε : ℝ => (meas (p + ε • v)).2) 0 0 :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × (Fin (K + 6) → ℝ) × (Fin K → ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have h3 : HasDerivAt (fun ε : ℝ => wallInf (p + ε • v)) 0 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin (K + 6) → ℝ) × (Fin K → ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 : HasDerivAt (fun ε : ℝ => (meas (p + ε • v)).2.2) 0 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ((Fin (K + 6) → ℝ) × (Fin K → ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h5 : HasDerivAt (fun ε : ℝ => fun j : Fin (K + 6) => wallLen j (p + ε • v)) 0 0 :=
    (ContinuousLinearMap.fst ℝ (Fin (K + 6) → ℝ) (Fin K → ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have h6 : HasDerivAt (fun ε : ℝ => fun k : Fin K => stepN (p + ε • v) k) 0 0 :=
    (ContinuousLinearMap.snd ℝ (Fin (K + 6) → ℝ) (Fin K → ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have hℓ : ∀ j : Fin (K + 6), HasDerivAt (fun ε : ℝ => wallLen j (p + ε • v)) 0 0 := fun j => hasDerivAt_pi.1 h5 j
  have hJ : ∀ k : Fin K, HasDerivAt (fun ε : ℝ => stepN (p + ε • v) k) 0 0 := fun k => hasDerivAt_pi.1 h6 k
  refine kernel hp (fun k hk => ?_) hℓ fun j hj => ?_
  · rcases hk.eq_or_lt with rfl | hk
    · -- the last step, by the closing relation
      have e : (fun ε : ℝ => stepN (p + ε • v) k) =ᶠ[𝓝 0] fun ε : ℝ => zeta * ((wallInf (p + ε • v) : ℂ) +
          ∑ j : Fin (k + 6), zeta ^ ((j : ℕ) + 1) * wallLen j (p + ε • v) -
          ∑ i : Fin k, (1 - zeta ^ (k + 1 - (i : ℕ))) * stepN (p + ε • v) i) := by
        filter_upwards [line_isParam hp v] with ε hε using last_step hε
      have a1 := h3.ofReal_comp
      have a2 := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin (k + 6)) _ => (hℓ j).ofReal_comp.const_mul (zeta ^ ((j : ℕ) + 1))
      have a3 := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin k) _ => (hJ i).const_mul (1 - zeta ^ (k + 1 - (i : ℕ)))
      refine ((((a1.fun_add a2).fun_sub a3).const_mul zeta).congr_of_eventuallyEq e).congr_deriv ?_
      simp
    · exact hJ ⟨k, hk⟩
  · have h7 := hasDerivAt_pi.1 h1 ⟨j, hj⟩
    have h8 : HasDerivAt (fun ε : ℝ => (p + ε • v).1 j) (v.1 j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (v.1 j)).const_add (p.1 j)
      simpa using this
    exact h8.unique h7

theorem finrank_eq (K : ℕ) : Module.finrank ℝ (Param (K + 6 + 1) (K + 1)) = Module.finrank ℝ (Tgt K) := by
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype, Module.finrank_self, Complex.finrank_real_complex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- the measuring map takes neighbourhoods to neighbourhoods -/
theorem meas_open {p : Param (K + 6 + 1) (K + 1)} (hp : IsParam p) : map meas (𝓝 p) = 𝓝 (meas p) := by
  have hs : HasStrictFDerivAt meas (fderiv ℝ meas p) p :=
    ((meas_contDiffOn K).contDiffAt ((isOpen_isParam _ _).mem_nhds hp)).hasStrictFDerivAt_fderiv one_ne_zero
  refine hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 ?_)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq K)).1 (meas_injective hp hs.hasFDerivAt)

/-! ### lattice points -/

theorem near_odd {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) : ∃ i : ℕ, |δ * (2 * i + 1) - ℓ| ≤ δ := by
  refine ⟨⌊ℓ / (2 * δ)⌋₊, ?_⟩
  have h1 := Nat.floor_le (div_nonneg hℓ (by linarith : 0 ≤ 2 * δ))
  have h2 := Nat.lt_floor_add_one (ℓ / (2 * δ))
  rw [le_div_iff₀ (by linarith)] at h1
  rw [div_lt_iff₀ (by linarith)] at h2
  rw [abs_le]
  constructor <;> nlinarith

theorem near_latt {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ∃ w ∈ latt δ, ‖w - z‖ ≤ 2 * δ := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  set t : ℝ := z.im / (δ * (√3 / 2)) with ht
  set s : ℝ := z.re / δ - t / 2 with hs
  have e1 : δ * (s + t * (1 / 2)) = z.re := by rw [hs]; field_simp; ring
  have e2 : δ * (t * (√3 / 2)) = z.im := by rw [ht]; field_simp
  clear_value s t
  have hz : z = δ * (s + t * zeta) := by
    apply Complex.ext
    · rw [← e1, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; rfl
    · rw [← e2, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]; rfl
  refine ⟨δ * ((round s : ℤ) + (round t : ℤ) * zeta), ⟨round s, round t, rfl⟩, ?_⟩
  have e : (δ : ℂ) * ((round s : ℤ) + (round t : ℤ) * zeta) - z =
      δ * ((((round s : ℤ) - s : ℝ) : ℂ) + (((round t : ℤ) - t : ℝ) : ℂ) * zeta) := by
    rw [hz]; push_cast; ring
  have hzn : ‖zeta‖ = 1 := by rw [zeta_exp]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 : |(round s : ℝ) - s| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round s
  have h2 : |(round t : ℝ) - t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round t
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h4 := norm_add_le (((round s : ℤ) - s : ℝ) : ℂ) ((((round t : ℤ) - t : ℝ) : ℂ) * zeta)
  rw [norm_mul, hzn, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h4
  nlinarith

theorem wallLen_nonneg {n M : ℕ} (j : Fin n) {p : Param (n + 1) M} (hp : IsParam p) : 0 ≤ wallLen j p :=
  intervalIntegral.integral_nonneg (hp.x Fin.castSucc_lt_succ).le fun _ _ => norm_nonneg _

theorem wallInf_nonneg {n M : ℕ} (p : Param (n + 1) M) : 0 ≤ wallInf p :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

/-- **Lattice parameters**: for ALL small `δ` (in particular for `δ = 1/N`, all large `N`), a lattice parameter within `κ` of
`p₀`, with the first three corners unchanged -/
theorem exists_lattice_param {p₀ : Param (K + 6 + 1) (K + 1)} (hp₀ : IsParam p₀) {κ : ℝ} (hκ : 0 < κ) : ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ p : Param (K + 6 + 1) (K + 1), IsParam p ∧ dist p p₀ ≤ κ ∧ (∀ j : Fin (K + 6 + 1), (j : ℕ) < 3 → p.1 j = p₀.1 j) ∧
      (∀ k ≤ K, stepN p k ∈ latt δ) ∧ (∀ j : Fin (K + 6), ∃ i : ℕ, wallLen j p = δ * (2 * i + 1)) ∧ ∃ i : ℕ, wallInf p = δ * (2 * i + 1) := by
  have hW : {p | IsParam p} ∩ Metric.closedBall p₀ κ ∈ 𝓝 p₀ :=
    inter_mem ((isOpen_isParam _ _).mem_nhds hp₀) (Metric.closedBall_mem_nhds _ hκ)
  have hI := image_mem_map (m := meas) hW
  rw [meas_open hp₀] at hI
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hI
  refine ⟨r / 4, by linarith, fun δ hδ hδr => ?_⟩
  choose n hn using fun j : Fin (K + 6) => near_odd hδ (wallLen_nonneg j hp₀)
  obtain ⟨n₀, hn₀⟩ := near_odd hδ (wallInf_nonneg p₀)
  choose w hw hwn using fun k : Fin K => near_latt hδ (stepN p₀ k)
  set y : Tgt K := (fun j => p₀.1 ⟨j, by omega⟩, δ * (2 * n₀ + 1), fun j => δ * (2 * n j + 1), w) with hy
  have hyb : y ∈ Metric.ball (meas p₀) r := by
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (b := 2 * δ) ?_ (by linarith)
    simp only [hy, meas, Prod.dist_eq, dist_self]
    refine max_le (by linarith) (max_le ?_ (max_le ?_ ?_))
    · rw [Real.dist_eq]; linarith
    · exact (dist_pi_le_iff (by linarith)).2 fun j => by rw [Real.dist_eq]; linarith [hn j]
    · exact (dist_pi_le_iff (by linarith)).2 fun k => by rw [dist_eq_norm]; exact hwn k
  obtain ⟨p, ⟨hp, hpκ⟩, hpy⟩ := hball hyb
  have e1 : ∀ j : Fin 3, p.1 ⟨j, by omega⟩ = p₀.1 ⟨j, by omega⟩ := fun j => congrFun (congrArg Prod.fst hpy) j
  have e2 : wallInf p = δ * (2 * n₀ + 1) := congrArg (fun x => x.2.1) hpy
  have e3 : ∀ j, wallLen j p = δ * (2 * n j + 1) := fun j => congrFun (congrArg (fun x => x.2.2.1) hpy) j
  have e4 : ∀ k : Fin K, stepN p k = w k := fun k => congrFun (congrArg (fun x => x.2.2.2) hpy) k
  have odd_mem : ∀ i : ℕ, ((δ * (2 * i + 1) : ℝ) : ℂ) ∈ latt δ := fun i => ⟨2 * i + 1, 0, by push_cast; ring⟩
  have pow_mem : ∀ (i : ℕ) {z : ℂ}, z ∈ latt δ → zeta ^ i * z ∈ latt δ := fun i z hz =>
    latt_unit (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_six, one_pow]) hz
  refine ⟨p, hp, hpκ, fun j hj => e1 ⟨j, hj⟩, fun k hk => ?_, fun j => ⟨n j, e3 j⟩, n₀, e2⟩
  rcases hk.eq_or_lt with rfl | hk
  · rw [last_step hp]
    refine latt_zeta (sub_mem (add_mem (by rw [e2]; exact odd_mem _) (sum_mem fun j _ => ?_)) (sum_mem fun i _ => ?_))
    · rw [e3]; exact pow_mem _ (odd_mem _)
    · rw [e4, sub_mul, one_mul]
      exact sub_mem (hw i) (pow_mem _ (hw i))
  · rw [show stepN p k = w ⟨k, hk⟩ from e4 ⟨k, hk⟩]; exact hw _

end RoundLean.Surface
