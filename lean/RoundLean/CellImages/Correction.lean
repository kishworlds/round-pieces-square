/-
Images of cells near one point of the surface, with the correction `ι` that moves the corners a little.
`ι` is only Lipschitz; what is used of it is that `ι - id` has the Lipschitz constant `1/8000`.
-/
import RoundLean.Assembly.Steps

open Metric Set Filter Topology

namespace RoundLean.Assembly.Images

/-! ### 1. maps that are nearly affine -/

/-- if `Ψ` is, on a set `S` and near `c`, affine up to the factor `1/2000`, the images of all small cells in `S` near `c` are good -/
theorem good_of_nearly_affine {Ψ : ℂ → ℂ} {S : Set ℂ} {c A : ℂ} (hA : A ≠ 0) {ρ : ℝ}
    (h : ∀ p ∈ S, ‖p - c‖ ≤ ρ → ∀ q ∈ S, ‖q - c‖ ≤ ρ → ‖Ψ p - Ψ q - A * (p - q)‖ ≤ ‖A‖ / 2000 * ‖p - q‖)
    {T : List ℂ} (hT : IsGadgetCell T) {a b : ℂ} (ha : a ≠ 0) (hin : ∀ z ∈ T, a * z + b ∈ S ∧ ‖a * z + b - c‖ ≤ ρ) :
    GoodCell (T.map fun z => Ψ (a * z + b)) := by
  have hpos := (gadget_ratio hT).1.pos
  refine gadget_margin_similar hT (α := A * a) (mul_ne_zero hA ha) (Ψ (a * poly T 0 + b) - A * a * poly T 0)
    (List.length_map _) fun i => ?_
  rw [poly_map hpos]
  have hi := hin _ (poly_mem hpos i)
  have h0 := hin _ (poly_mem hpos 0)
  have h1 := h _ hi.1 hi.2 _ h0.1 h0.2
  have e1 : Ψ (a * poly T i + b) - (A * a * poly T i + (Ψ (a * poly T 0 + b) - A * a * poly T 0))
      = Ψ (a * poly T i + b) - Ψ (a * poly T 0 + b) - A * (a * poly T i + b - (a * poly T 0 + b)) := by ring
  have e2 : a * poly T i + b - (a * poly T 0 + b) = a * (poly T i - poly T 0) := by ring
  rw [e1]
  refine h1.trans ?_
  rw [e2, norm_mul, norm_mul]
  have h2 := mul_le_mul_of_nonneg_left (poly_dist_le hpos i 0) (show 0 ≤ ‖A‖ / 2000 * ‖a‖ by positivity)
  calc _ = ‖A‖ / 2000 * ‖a‖ * ‖poly T i - poly T 0‖ := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- the estimate behind the next theorem -/
theorem chain_estimate {A B k d g i u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (h1 : k ≤ 1 / 16000 * B * d) (h2 : u ≤ B * d + k) (h3 : i ≤ 1 / 8000 * u) (h4 : v ≤ B * d + k + i)
    (h5 : g ≤ 1 / 16000 * A * v) : g + A * (k + i) ≤ A * B / 2000 * d := by
  have hBd := mul_nonneg hB hd
  have a1 : u ≤ 17 / 16 * (B * d) := by linarith
  have a2 : i ≤ 1 / 7000 * (B * d) := by linarith
  have a3 : v ≤ 2 * (B * d) := by linarith
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1 / 16000 * A by positivity)
  have a5 := mul_le_mul_of_nonneg_left (show k + i ≤ (1 / 16000 + 1 / 7000) * (B * d) by linarith) hA
  have a6 : 0 ≤ A * (B * d) := mul_nonneg hA hBd
  have e : A * B / 2000 * d = 1 / 2000 * (A * (B * d)) := by ring
  rw [e]; linarith

/-- **Cells near a point where the map is `G ∘ ι ∘ κ`** with `G`, `κ` strictly differentiable, derivatives `≠ 0`, and `ι - id` Lipschitz with
the constant `1/8000`.  `S` is the set where the map has this form (the plane, or a closed half-plane). -/
theorem iota_gadget {G ι κ Ψ : ℂ → ℂ} {S : Set ℂ} {c G' κ' : ℂ} (hG : HasStrictDerivAt G G' (ι (κ c))) (hG0 : G' ≠ 0)
    (hκ : HasStrictDerivAt κ κ' c) (hκ0 : κ' ≠ 0) (hιc : ContinuousAt ι (κ c)) {s : ℝ} (hs : 0 < s)
    (hι : ∀ z ∈ ball (κ c) s, ∀ w ∈ ball (κ c) s, ‖(ι z - z) - (ι w - w)‖ ≤ 1 / 8000 * ‖z - w‖)
    (hΨ : ∀ᶠ z in 𝓝 c, z ∈ S → Ψ z = G (ι (κ z))) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → ∀ a b : ℂ, a ≠ 0 → (∀ z ∈ T, a * z + b ∈ S ∧ ‖a * z + b - c‖ ≤ ρ) →
      GoodCell (T.map fun z => Ψ (a * z + b)) := by
  have hn1 : 0 < ‖G'‖ := norm_pos_iff.2 hG0
  have hn2 : 0 < ‖κ'‖ := norm_pos_iff.2 hκ0
  have hκc : ContinuousAt κ c := hκ.hasDerivAt.continuousAt
  have o1 := hκ.isLittleO.def (show 0 < 1 / 16000 * ‖κ'‖ by positivity)
  have o2 := hG.isLittleO.def (show 0 < 1 / 16000 * ‖G'‖ by positivity)
  have hh : ContinuousAt (fun z => ι (κ z)) c := ContinuousAt.comp (g := ι) hιc hκc
  have t1 : Tendsto (fun x : ℂ × ℂ => (ι (κ x.1), ι (κ x.2))) (𝓝 (c, c)) (𝓝 (ι (κ c), ι (κ c))) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact hh.tendsto.prodMap hh.tendsto
  have o3 := t1.eventually o2
  have o4 : ∀ᶠ x : ℂ × ℂ in 𝓝 (c, c), κ x.1 ∈ ball (κ c) s ∧ κ x.2 ∈ ball (κ c) s := by
    rw [nhds_prod_eq]
    exact (hκc.eventually (ball_mem_nhds _ hs)).prod_mk (hκc.eventually (ball_mem_nhds _ hs))
  have o5 : ∀ᶠ x : ℂ × ℂ in 𝓝 (c, c), (x.1 ∈ S → Ψ x.1 = G (ι (κ x.1))) ∧ (x.2 ∈ S → Ψ x.2 = G (ι (κ x.2))) := by
    rw [nhds_prod_eq]; exact hΨ.prod_mk hΨ
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (o1.and (o3.and (o4.and o5)))
  refine ⟨ρ₀ / 2, by linarith, fun T hT a b ha hin => good_of_nearly_affine (A := G' * κ') (mul_ne_zero hG0 hκ0) (c := c) ?_ hT ha hin⟩
  intro p hp hpρ q hq hqρ
  have hmem : ∀ x : ℂ, ‖x - c‖ ≤ ρ₀ / 2 → x ∈ ball c ρ₀ := fun x hx => by rw [mem_ball, dist_eq_norm]; linarith
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := hball (p, q) (by rw [← ball_prod_same]; exact ⟨hmem p hpρ, hmem q hqρ⟩)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1 h2
  rw [h5 hp, h6 hq]
  have h7 := hι _ h3 _ h4
  set k := κ p - κ q - (p - q) * κ' with hk
  set i := (ι (κ p) - κ p) - (ι (κ q) - κ q) with hi
  set g := G (ι (κ p)) - G (ι (κ q)) - (ι (κ p) - ι (κ q)) * G' with hg
  have e1 : G (ι (κ p)) - G (ι (κ q)) - G' * κ' * (p - q) = g + G' * (k + i) := by rw [hg, hk, hi]; ring
  have e2 : κ p - κ q = κ' * (p - q) + k := by rw [hk]; ring
  have e3 : ι (κ p) - ι (κ q) = κ' * (p - q) + k + i := by rw [hk, hi]; ring
  have b2 : ‖κ p - κ q‖ ≤ ‖κ'‖ * ‖p - q‖ + ‖k‖ := by rw [e2, ← norm_mul]; exact norm_add_le _ _
  have b3 : ‖ι (κ p) - ι (κ q)‖ ≤ ‖κ'‖ * ‖p - q‖ + ‖k‖ + ‖i‖ := by rw [e3, ← norm_mul]; exact norm_add₃_le
  rw [e1, norm_mul]
  refine (norm_add_le _ _).trans (le_trans ?_ (chain_estimate (norm_nonneg G') (norm_nonneg κ') (norm_nonneg (p - q)) h1 b2 h7 b3 h2))
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left (norm_add_le k i) (norm_nonneg G')]

/-! ### 2. the correction `ι` -/

theorem clamp_lip (s t : ℝ) : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |s - t| := by
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  have h3 := abs_nonneg (s - t)
  rw [abs_le]
  constructor <;> rcases le_total 1 s with a | a <;> rcases le_total 1 t with b | b <;> rcases le_total 0 s with c | c <;>
    rcases le_total 0 t with d | d <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d, zero_le_one] <;> linarith

variable {m : ℕ} {ϱ : ℝ} {x x' : Fin m → ℝ}

theorem tent_lip (hϱ : 0 < ϱ) (a : ℝ) (z w : ℂ) : |tent ϱ a z - tent ϱ a w| ≤ ‖z - w‖ / ϱ := by
  unfold tent
  refine (clamp_lip _ _).trans ?_
  have e : 2 - ‖z - a‖ / ϱ - (2 - ‖w - a‖ / ϱ) = (‖w - a‖ - ‖z - a‖) / ϱ := by ring
  rw [e, abs_div, abs_of_pos hϱ]
  refine div_le_div_of_nonneg_right ?_ hϱ.le
  rw [abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  congr 1; ring

theorem tent_zero (hϱ : 0 < ϱ) {a : ℝ} {z : ℂ} (h : 2 * ϱ ≤ ‖z - a‖) : tent ϱ a z = 0 := by
  have : 2 ≤ ‖z - a‖ / ϱ := by rwa [le_div_iff₀ hϱ]
  unfold tent; exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem tent_one (hϱ : 0 < ϱ) {a : ℝ} {z : ℂ} (h : ‖z - a‖ ≤ ϱ) : tent ϱ a z = 1 := by
  have : ‖z - a‖ / ϱ ≤ 1 := by rwa [div_le_one hϱ]
  unfold tent; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tent_mem (a : ℝ) (z : ℂ) : 0 ≤ tent ϱ a z ∧ tent ϱ a z ≤ 1 := by
  unfold tent; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `ι` moves a point by a real number -/
theorem iota_eq (z : ℂ) : iota ϱ x x' z = z + ((∑ j, (x j - x' j) * tent ϱ (x j) z : ℝ) : ℂ) := by
  unfold iota; push_cast; rfl

theorem iota_im (z : ℂ) : (iota ϱ x x' z).im = z.im := by rw [iota_eq, Complex.add_im, Complex.ofReal_im, add_zero]

theorem iota_continuous : Continuous (iota ϱ x x') := by
  have h : ∀ j, Continuous (tent ϱ (x j)) := fun j => by
    unfold tent
    exact continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const _)))
  have e : iota ϱ x x' = fun z => z + ((∑ j, (x j - x' j) * tent ϱ (x j) z : ℝ) : ℂ) := funext iota_eq
  rw [e]
  exact continuous_id.add (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ => continuous_const.mul (h j)))

/-- far from all `x j`, `ι` is the identity -/
theorem iota_far (hϱ : 0 < ϱ) {z : ℂ} (h : ∀ j, 2 * ϱ ≤ ‖z - x j‖) : iota ϱ x x' z = z := by
  rw [iota_eq, Finset.sum_eq_zero fun j _ => by rw [tent_zero hϱ (h j), mul_zero]]; simp

/-- near a point, at most one of the summands is not zero -/
theorem iota_one (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) {z₀ : ℂ} {i : Fin m} (hi : ‖z₀ - x i‖ ≤ 5 / 2 * ϱ)
    {z : ℂ} (hz : ‖z - z₀‖ ≤ ϱ / 2) : iota ϱ x x' z = z + (((x i - x' i) * tent ϱ (x i) z : ℝ) : ℂ) := by
  rw [iota_eq, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  have h1 := hs j i hj
  have h2 : ‖((x j : ℝ) : ℂ) - x i‖ = |x j - x i| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 : ‖((x j : ℝ) : ℂ) - x i‖ ≤ ‖z - x j‖ + ‖z - z₀‖ + ‖z₀ - x i‖ := by
    have e : ((x j : ℝ) : ℂ) - x i = -(z - x j) + (z - z₀) + (z₀ - x i) := by ring
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_neg]
  rw [tent_zero hϱ (by linarith), mul_zero]

/-- **(ι1)** near every point, `ι - id` is Lipschitz with the constant `1/8000` -/
theorem iota_lip (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) (z₀ : ℂ) :
    ∀ z ∈ ball z₀ (ϱ / 2), ∀ w ∈ ball z₀ (ϱ / 2), ‖(iota ϱ x x' z - z) - (iota ϱ x x' w - w)‖ ≤ 1 / 8000 * ‖z - w‖ := by
  intro z hz w hw
  have hz' := (mem_ball_iff_norm.1 hz).le
  have hw' := (mem_ball_iff_norm.1 hw).le
  by_cases h : ∃ i, ‖z₀ - x i‖ ≤ 5 / 2 * ϱ
  · obtain ⟨i, hi⟩ := h
    rw [iota_one hϱ hs hi hz', iota_one hϱ hs hi hw', add_sub_cancel_left, add_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm (x i)]
    refine (mul_le_mul (hc i) (tent_lip hϱ (x i) z w) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  · push Not at h
    have key : ∀ y : ℂ, ‖y - z₀‖ ≤ ϱ / 2 → iota ϱ x x' y = y := fun y hy => iota_far hϱ fun j => by
      have h1 : ‖z₀ - x j‖ ≤ ‖y - z₀‖ + ‖y - x j‖ := by
        have e : z₀ - x j = -(y - z₀) + (y - x j) := by ring
        rw [e]; refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      linarith [h j]
    rw [key z hz', key w hw', sub_self, sub_self, sub_self, norm_zero]
    positivity

/-- near `x i`, `ι` is the translation that takes `x' i` to `x i` -/
theorem iota_near (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) {i : Fin m} {z : ℂ} (hz : ‖z - x i‖ ≤ ϱ / 2) :
    iota ϱ x x' z = z + ((x i - x' i : ℝ) : ℂ) := by
  rw [iota_one hϱ hs (z₀ := x i) (i := i) (by rw [sub_self, norm_zero]; positivity) hz, tent_one hϱ (by linarith), mul_one]

/-- `ι` moves no point by more than `ϱ/8000` -/
theorem iota_shift (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) (z : ℂ) :
    ‖iota ϱ x x' z - z‖ ≤ ϱ / 8000 := by
  by_cases h : ∃ i, ‖z - x i‖ ≤ 5 / 2 * ϱ
  · obtain ⟨i, hi⟩ := h
    rw [iota_one hϱ hs hi (by rw [sub_self, norm_zero]; positivity), add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_sub_comm (x i), abs_of_nonneg (tent_mem _ _).1]
    calc _ ≤ ϱ / 8000 * 1 := mul_le_mul (hc i) (tent_mem _ _).2 (tent_mem _ _).1 (by positivity)
      _ = _ := mul_one _
  · push Not at h
    rw [iota_far hϱ fun j => by linarith [h j], sub_self, norm_zero]; positivity

/-- the only point that `ι` takes to `x i` is `x' i` -/
theorem eq_of_iota (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) {i : Fin m} {z : ℂ}
    (h : iota ϱ x x' z = x i) : z = x' i := by
  have h1 := iota_shift hϱ hs hc z
  rw [h, norm_sub_rev] at h1
  rw [iota_near hϱ hs (h1.trans (by linarith))] at h
  push_cast at h
  linear_combination h

/-! ### 3. the disk and the half-plane -/

theorem cay_ne_one (ξ : ℂ) : cay ξ ≠ 1 := by
  unfold cay
  intro h
  by_cases h0 : ξ + Complex.I = 0
  · rw [h0, div_zero] at h; exact zero_ne_one h
  · rw [div_eq_one_iff_eq h0] at h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero this

theorem cayInv_cay' {ξ : ℂ} (h : ξ + Complex.I ≠ 0) : cayInv (cay ξ) = ξ := by
  have h1 : 1 - cay ξ ≠ 0 := sub_ne_zero.2 (cay_ne_one ξ).symm
  unfold cayInv
  rw [div_eq_iff h1]
  unfold cay
  field_simp
  ring

theorem cay_cayInv' {w : ℂ} (h : w ≠ 1) : cay (cayInv w) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 h.symm
  have e1 : cayInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by unfold cayInv; field_simp; ring
  have e2 : cayInv w + Complex.I = 2 * Complex.I / (1 - w) := by unfold cayInv; field_simp; ring
  unfold cay
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

theorem cay_inj {a b : ℂ} (ha : a + Complex.I ≠ 0) (hb : b + Complex.I ≠ 0) (h : cay a = cay b) : a = b := by
  rw [← cayInv_cay' ha, h, cayInv_cay' hb]

theorem iotaD_cay {ξ : ℂ} (h : ξ + Complex.I ≠ 0) : iotaD ϱ x x' (cay ξ) = cay (iota ϱ x x' ξ) := by
  unfold iotaD; rw [ite_eq_right (cay_ne_one ξ), cayInv_cay' h]

theorem hasDerivAt_cayInv {w : ℂ} (h : w ≠ 1) : HasDerivAt cayInv (2 * Complex.I / (1 - w) ^ 2) w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : HasDerivAt (fun w : ℂ => Complex.I * (1 + w) / (1 - w))
      ((Complex.I * 1 * (1 - w) - Complex.I * (1 + w) * (-1)) / (1 - w) ^ 2) w :=
    (((hasDerivAt_id' w).const_add 1).const_mul Complex.I).div ((hasDerivAt_id' w).const_sub 1) h1
  have e : Complex.I * 1 * (1 - w) - Complex.I * (1 + w) * (-1) = 2 * Complex.I := by ring
  rw [e] at h2; exact h2

theorem analyticAt_cayInv {w : ℂ} (h : w ≠ 1) : AnalyticAt ℂ cayInv w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : AnalyticAt ℂ (fun w : ℂ => Complex.I * (1 + w)) w := analyticAt_const.mul (analyticAt_const.add analyticAt_id)
  have h3 : AnalyticAt ℂ (fun w : ℂ => 1 - w) w := analyticAt_const.sub analyticAt_id
  exact h2.div h3 h1

theorem analyticAt_cay' {ξ : ℂ} (h : ξ + Complex.I ≠ 0) : AnalyticAt ℂ cay ξ := by
  have h1 : AnalyticAt ℂ (fun ξ : ℂ => ξ - Complex.I) ξ := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun ξ : ℂ => ξ + Complex.I) ξ := analyticAt_id.add analyticAt_const
  exact h1.div h2 h

/-! ### 4. interior points, and the cone points -/

variable {Q : Set ℂ} {f : ℂ → ℂ} {w l : ℂ} {ρ : ℝ}

/-- **interior points** (also cone points, in the coordinate `z^{6/7}`): the chart `χ` is holomorphic at 0 with `χ'(0) ≠ 0` -/
theorem interior_good (h : DiskBij Q f) (hD : SectorDomain Q) (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|)
    (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ 0) (hχ0 : ‖χ 0‖ < 1) (hχ1 : deriv χ 0 ≠ 0) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → ∀ a b : ℂ, a ≠ 0 → (∀ z ∈ T, ‖a * z + b‖ ≤ ρ) →
      GoodCell (T.map fun z => binv Q f (iotaD ϱ x x' (χ (a * z + b)))) := by
  have hne : χ 0 ≠ 1 := fun h0 => by rw [h0, norm_one] at hχ0; exact lt_irrefl _ hχ0
  have him := cayInv_im hχ0
  set ξ := iota ϱ x x' (cayInv (χ 0)) with hξ
  have hξim : 0 < ξ.im := by rw [hξ, iota_im]; exact him
  have hξI : ξ + Complex.I ≠ 0 := add_I_ne hξim.le
  have hball : cay ξ ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (norm_cay_lt hξim)
  obtain ⟨-, hb1, hb2⟩ := h.binv_interior hD
  have hba : AnalyticAt ℂ (binv Q f) (cay ξ) := hb1.analyticAt (isOpen_ball.mem_nhds hball)
  -- `G = g ∘ cay`
  have hG := hba.hasStrictDerivAt.comp ξ (analyticAt_cay' hξI).hasStrictDerivAt
  have hG0 : deriv (binv Q f) (cay ξ) * deriv cay ξ ≠ 0 := by
    refine mul_ne_zero (hb2 _ hball) ?_
    rw [(hasDerivAt_cay hξI).deriv]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero _ hξI)
  -- `κ = cayInv ∘ χ`
  have hκ := (analyticAt_cayInv hne).hasStrictDerivAt.comp 0 hχ.hasStrictDerivAt
  have hκ0 : deriv cayInv (χ 0) * deriv χ 0 ≠ 0 := by
    refine mul_ne_zero ?_ hχ1
    rw [(hasDerivAt_cayInv hne).deriv]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero _ (sub_ne_zero.2 hne.symm))
  obtain ⟨ρ, hρ, hall⟩ := iota_gadget (Ψ := fun z => binv Q f (iotaD ϱ x x' (χ z))) (S := univ) (ι := iota ϱ x x')
    (G := binv Q f ∘ cay) (κ := cayInv ∘ χ) (c := 0) hG hG0 hκ hκ0
    iota_continuous.continuousAt (half_pos hϱ) (iota_lip hϱ hs hc _) (by
      filter_upwards [hχ.continuousAt.eventually_ne hne] with z hz _
      simp only [Function.comp, iotaD, ite_eq_right hz])
  exact ⟨ρ, hρ, fun T hT a b ha hin => hall T hT a b ha fun z hz => ⟨mem_univ _, by rw [sub_zero]; exact hin z hz⟩⟩

/-! ### 5. points of the walls -/

theorem half_eventually {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, P z) : ∀ᶠ z in 𝓝 (0:ℂ), 0 ≤ z.im → P z :=
  eventually_nhdsWithin_iff.1 h

/-- **a regular point of a wall**: `ξ = x₀ + z j(z)`, and `ι(x₀) = x₁` is the preimage of a point inside an edge of `Q` -/
theorem wall_good (h : DiskBij Q f) (hD : SectorDomain Q) (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|)
    (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) (hw : w ∈ frontier Q) (hsec : SectorAt Q w l 1 ρ) {x₀ x₁ : ℝ}
    (h01 : iota ϱ x x' x₀ = x₁) (hw1 : bext Q f w = cay x₁) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → ∀ a b : ℂ, a ≠ 0 → (∀ z ∈ T, 0 ≤ (a * z + b).im ∧ ‖a * z + b‖ ≤ ρ) →
      GoodCell (T.map fun z => binv Q f (iotaD ϱ x x' (cay (x₀ + (a * z + b) * j (a * z + b))))) := by
  obtain ⟨r, H, hr, hH, hH0, hH1, hform⟩ := h.wall_regular hD hw hsec (c := 1) (x₀ := x₁) (by rw [one_mul, hw1])
    (AxisCoord.const one_pos)
  have hj0 : j 0 ≠ 0 := fun h0 => by have := hj.pos; rw [h0] at this; simp at this
  have hκ : HasStrictDerivAt (fun z : ℂ => (x₀ : ℂ) + z * j z) (j 0) 0 := by
    have h2 := hj.analytic_mul.hasStrictDerivAt
    rw [hj.hasDerivAt_mul.deriv] at h2
    exact h2.const_add (x₀ : ℂ)
  have hκc : (fun z : ℂ => (x₀ : ℂ) + z * j z) 0 = x₀ := by simp
  have hG : HasStrictDerivAt (fun ξ => H (ξ - x₁)) (l * r) (iota ϱ x x' ((fun z : ℂ => (x₀ : ℂ) + z * j z) 0)) := by
    rw [hκc, h01]
    have h1 : HasStrictDerivAt H (l * r) ((x₁ : ℂ) - x₁) := by rw [sub_self, ← hH1]; exact hH.hasStrictDerivAt
    have h0 : HasStrictDerivAt (fun ξ : ℂ => ξ - x₁) 1 (x₁ : ℂ) := (hasStrictDerivAt_id (x₁ : ℂ)).sub_const (x₁ : ℂ)
    have h2 := HasStrictDerivAt.comp (h := fun ξ : ℂ => ξ - x₁) (h₂ := H) (x₁ : ℂ) h1 h0
    rw [mul_one] at h2; exact h2
  obtain ⟨ρ', hρ', hall⟩ := iota_gadget (Ψ := fun z => binv Q f (iotaD ϱ x x' (cay (x₀ + z * j z)))) (S := {z | 0 ≤ z.im})
    (G := fun ξ => H (ξ - x₁)) (κ := fun z : ℂ => (x₀ : ℂ) + z * j z) (c := 0) hG (mul_ne_zero hsec.l_ne (by exact_mod_cast hr.ne')) hκ hj0 iota_continuous.continuousAt (half_pos hϱ) (iota_lip hϱ hs hc _) (by
      have ht : Tendsto (fun z : ℂ => iota ϱ x x' (x₀ + z * j z) - x₁) (𝓝 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun z : ℂ => iota ϱ x x' (x₀ + z * j z)) 0 :=
          ContinuousAt.comp (g := iota ϱ x x') iota_continuous.continuousAt hκ.hasDerivAt.continuousAt
        have h1 : ContinuousAt (fun z : ℂ => iota ϱ x x' (x₀ + z * j z) - x₁) 0 := h0.sub continuousAt_const
        have h2 := h1.tendsto
        rwa [zero_mul, add_zero, h01, sub_self] at h2
      filter_upwards [ht.eventually (half_eventually hform), hj.upper] with z h1 h2 h3
      have h4 := h2 h3
      have h5 : ((x₀ : ℂ) + z * j z).im = (z * j z).im := by rw [Complex.add_im, Complex.ofReal_im, zero_add]
      have h6 := h1 (by rw [Complex.sub_im, iota_im, h5, Complex.ofReal_im, sub_zero]; exact h4)
      rw [iotaD_cay (add_I_ne (by rw [h5]; exact h4)), ← h6]
      simp only [Complex.ofReal_one, mul_one, one_mul]
      congr 2; ring)
  exact ⟨ρ', hρ', fun T hT a b ha hin => hall T hT a b ha fun z hz => ⟨(hin z hz).1, by rw [sub_zero]; exact (hin z hz).2⟩⟩

/-- **the point at infinity**: `-1/ξ = z j(z)`, and `∞` is the preimage of a point inside an edge of `Q` -/
theorem infinity_good (h : DiskBij Q f) (hD : SectorDomain Q) (hϱ : 0 < ϱ) (hw : w ∈ frontier Q) (hsec : SectorAt Q w l 1 ρ)
    (hw1 : bext Q f w = 1) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → ∀ a b : ℂ, a ≠ 0 → (∀ z ∈ T, 0 ≤ (a * z + b).im ∧ ‖a * z + b‖ ≤ ρ) →
      GoodCell (T.map fun z => binv Q f (iotaD ϱ x x' (-cay ((a * z + b) * j (a * z + b))))) := by
  obtain ⟨r, H, hr, hH, hH0, hH1, hform⟩ := h.wall_regular hD hw hsec (c := -1) (x₀ := 0)
    (by rw [hw1, Complex.ofReal_zero, cay_zero]; ring) hj
  have hG : HasStrictDerivAt H (l * r) (id (id (0:ℂ))) := by rw [← hH1]; exact hH.hasStrictDerivAt
  set R : ℝ := 2 * ϱ + ∑ i, |x i| with hR
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  obtain ⟨ρ', hρ', hall⟩ := iota_gadget (Ψ := fun z => binv Q f (iotaD ϱ x x' (-cay (z * j z)))) (S := {z | 0 ≤ z.im}) (ι := id) (κ := id) hG
    (mul_ne_zero hsec.l_ne (by exact_mod_cast hr.ne')) (hasStrictDerivAt_id _) one_ne_zero continuousAt_id one_pos
    (fun z _ w _ => by simp only [id, sub_self, norm_zero]; positivity) (by
      have ht : Tendsto (fun z => ‖z * j z‖) (𝓝 0) (𝓝 0) := by have := hj.tendsto_mul.norm; rwa [norm_zero] at this
      filter_upwards [half_eventually hform, hj.upper, ht.eventually (gt_mem_nhds (inv_pos.2 hR0))] with z h1 h2 h3 h4
      have h5 := h1 h4
      have h6 := h2 h4
      simp only [id]
      rw [← h5, Complex.ofReal_zero, zero_add, neg_one_mul]
      congr 1
      by_cases hu : z * j z = 0
      · rw [hu, cay_zero, neg_neg]; unfold iotaD; rw [ite_eq_left rfl]
      · have h7 : 0 ≤ (-(z * j z)⁻¹).im := by
          rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_nonneg h6 (Complex.normSq_nonneg _)
        rw [← cay_neg_inv hu, iotaD_cay (add_I_ne h7), iota_far hϱ]
        intro i
        have h8 : R ≤ ‖(z * j z)⁻¹‖ := by
          rw [norm_inv]; exact (le_inv_comm₀ hR0 (norm_pos_iff.2 hu)).2 h3.le
        have h9 : ‖(z * j z)⁻¹‖ ≤ ‖-(z * j z)⁻¹ - x i‖ + |x i| := by
          have e : (z * j z)⁻¹ = -(-(z * j z)⁻¹ - x i) + -(x i : ℂ) := by ring
          conv_lhs => rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have h10 : |x i| ≤ ∑ i, |x i| := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
        linarith)
  exact ⟨ρ', hρ', fun T hT a b ha hin => hall T hT a b ha fun z hz => ⟨(hin z hz).1, by rw [sub_zero]; exact (hin z hz).2⟩⟩

/-- **a bend**: `ξ = x₀ + z j(z)`, `x₀` is the preimage of a boundary point of angle `π(1+b)`, and `ι` is the identity near `x₀` -/
theorem bend_good (h : DiskBij Q f) (hD : SectorDomain Q) (hϱ : 0 < ϱ) {b : ℝ} (hb : Real.pi * |b| ≤ 1 / 2000) (hw : w ∈ frontier Q)
    (hsec : SectorAt Q w l (1 + b) ρ) {x₀ : ℝ} (hfar : ∀ i, 5 / 2 * ϱ ≤ ‖(x₀ : ℂ) - x i‖) (hw1 : bext Q f w = cay x₀)
    {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ > 0, ∀ T : List ℂ, IsGadgetCell T → (∀ z ∈ T, 0 ≤ z.im) → ∀ δ s : ℝ, 0 < δ → (∀ z ∈ T, ‖(δ : ℂ) * (z + s)‖ ≤ ρ) →
      GoodCell (T.map fun z => binv Q f (iotaD ϱ x x' (cay (x₀ + (δ * (z + s)) * j (δ * (z + s)))))) := by
  obtain ⟨ρ₁, hρ₁, hall⟩ := h.bend_cells hD hb hw hsec (c := 1) (x₀ := x₀) (by rw [one_mul, hw1]) hj
  have ht : Tendsto (fun z => ‖z * j z‖) (𝓝 0) (𝓝 0) := by have := hj.tendsto_mul.norm; rwa [norm_zero] at this
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hj.upper.and (ht.eventually (gt_mem_nhds (half_pos hϱ))))
  refine ⟨min ρ₁ (ρ₂ / 2), lt_min hρ₁ (by linarith), fun T hT him δ s hδ hin => ?_⟩
  have h1 := hall T hT him δ s hδ fun z hz => (hin z hz).trans (min_le_left _ _)
  unfold bendImage at h1
  have e : (T.map fun z => binv Q f (iotaD ϱ x x' (cay (x₀ + (δ * (z + s)) * j (δ * (z + s))))))
      = T.map fun z => binv Q f (1 * cay (x₀ + (δ * (z + s)) * j (δ * (z + s)))) := by
    apply List.map_congr_left
    intro z hz
    have h2 : (δ : ℂ) * (z + s) ∈ ball (0:ℂ) ρ₂ := by
      rw [mem_ball_zero_iff]; linarith [(hin z hz).trans (min_le_right _ _)]
    obtain ⟨h3, h4⟩ := hball _ h2
    have h5 := h3 (by
      rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]; exact mul_nonneg hδ.le (him z hz))
    rw [one_mul, iotaD_cay (add_I_ne (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h5)), iota_far hϱ]
    intro i
    have h6 : ‖(x₀ : ℂ) - x i‖ ≤ ‖(x₀ : ℂ) + δ * (z + s) * j (δ * (z + s)) - x i‖ + ‖(δ : ℂ) * (z + s) * j (δ * (z + s))‖ := by
      have e : (x₀ : ℂ) - x i = (x₀ + δ * (z + s) * j (δ * (z + s)) - x i) - δ * (z + s) * j (δ * (z + s)) := by ring
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    linarith [hfar i]
  rw [e]; exact h1

end RoundLean.Assembly.Images
