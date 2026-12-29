/-
The new boundary pieces (`HeadsStmt` in `Assembly/Steps.lean`).  The images of the feet lie on the old head in the order of the wall: the
three tabulated feet at each end on the first and the last edge, the others by the monotone parameter of `BoundaryPieces/HeadParameter.lean`.
-/
import RoundLean.BoundaryPieces.HeadParameter
import RoundLean.BoundaryPieces.NewPieceRatio
import RoundLean.Gadgets.CornerBendWallTwo

open Metric Set Filter Topology

namespace RoundLean.Assembly.Heads

/-! ### numbers of the corner gadget -/

theorem footR_vals : footR 0 = 1.609423544 ∧ footR 2 = 5.142721556 := by
  obtain ⟨h0, -, h2⟩ := foot_tab
  exact ⟨by unfold footR; rw [h0], by unfold footR; rw [h2]⟩

theorem norm_tip : ‖CV.tip.pos‖ < footR 0 := by
  have e : CV.tip.pos = ((-0.368951471 : ℝ) : ℂ) * e54 := by unfold CV.pos; rw [ite_eq_left rfl]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, footR_vals.1, show ‖e54‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  rw [Real.norm_eq_abs]; norm_num

theorem pow_big : (5.8 : ℝ) < 7.5 ^ (9 / 10 : ℝ) := by
  have h : (5.8 : ℝ) = (5.8 ^ (10 / 9 : ℝ)) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [h]
  refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
  have h2 : ((5.8 : ℝ) ^ (10 / 9 : ℝ)) ^ (9 : ℕ) < 7.5 ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (10 / 9 : ℝ) * ((9 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  exact lt_of_pow_lt_pow_left₀ 9 (by norm_num) h2

/-- the third foot (tabulated) is before the fourth foot, also with an error of 10 % -/
theorem third_fourth {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    ρ * (9 / 10 * D) * footR 2 < 9 / 10 * (ρ * (7.5 ^ (9 / 10 : ℝ) * D)) := by
  have h1 := mul_lt_mul_of_pos_left (show footR 2 < 7.5 ^ (9 / 10 : ℝ) by rw [footR_vals.2]; linarith [pow_big]) (mul_pos hρ hD)
  linarith

theorem omega_pow : omega ^ (9 / 10 : ℂ) = e108 := by
  have := pow_mir (z := 1) one_ne_zero (by simp)
  simpa [mir120, mir108] using this

/-- the two walls of the wedge are in its closure -/
theorem wall_mem {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ closure wedgeM \ {0} ∧ omega * (x : ℂ) ∈ closure wedgeM \ {0} := by
  have h3 : (0:ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hom : omega ≠ 0 := norm_pos_iff.1 (by rw [norm_omega]; exact one_pos)
  have key : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (mir120 z).im → z ∈ closure wedgeM := by
    intro z h1 h2
    set d : ℂ := ⟨1 / 2, √3 / 2⟩ with hd
    have hc : Continuous fun t : ℝ => z + (t : ℂ) * d := by fun_prop
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ) * d) (𝓝[>] 0) (𝓝 z) := by
      have := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t h0
    have h0 : 0 < t := h0
    simp only [mir120, omega, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h2
    constructor
    · simp only [hd, Complex.add_im, Complex.im_ofReal_mul]; positivity
    · simp only [hd, mir120, omega, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.im_ofReal_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [mul_pos h0 h3]
  refine ⟨⟨key _ (by simp) ?_, by simpa using hxC⟩, ⟨key _ ?_ ?_, by simpa using ⟨hom, hx.ne'⟩⟩⟩
  · simp only [mir120, omega, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [neg_zero, mul_zero, zero_add]; positivity
  · simp only [omega, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [mul_zero, zero_add]; positivity
  · simp only [mir120, omega, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    apply le_of_eq; ring

variable {K : ℕ} {ε τ : ℝ}

/-! ### the valley -/

/-- the direction of the wall 2 at the valley `j+1` is the last edge of the head `j`, backwards -/
theorem valley_dir (H : HeadRing ε τ K) (j : ℕ) : e108 * dirOut H.v (H.s (j + 1))
    = -(((‖dirOut H.v (H.s (j + 1))‖ / ‖dirOut H.v (H.s (j + 1) - 1)‖ : ℝ) : ℂ) * dirOut H.v (H.s (j + 1) - 1)) := by
  have hs := s_succ H j
  set m := H.s (j + 1) - 1 with hm
  have hm1 : H.s (j + 1) = m + 1 := by omega
  have hv := H.valley (j + 1)
  unfold turnAt at hv
  rw [hm1] at hv ⊢
  rw [show m + 1 + H.n - 1 = m + H.n by omega, H.star.per m] at hv
  have n0 := edge_ne H.star m
  have e1 := Complex.norm_mul_exp_arg_mul_I (dirOut H.v (m + 1) / dirOut H.v m)
  have e2 : (dirOut H.v (m + 1) / dirOut H.v m).arg = 2 * Real.pi / 5 := hv
  rw [e2, norm_div] at e1
  have e3 : dirOut H.v (m + 1) = dirOut H.v m * (dirOut H.v (m + 1) / dirOut H.v m) := by field_simp
  have e4 : e108 * Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) = -1 := by
    unfold e108
    rw [← Complex.exp_add, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  conv_lhs => rw [e3, ← e1]
  linear_combination (((‖dirOut H.v (m + 1)‖ / ‖dirOut H.v m‖ : ℝ) : ℂ) * dirOut H.v m) * e4

/-- the valley with the number modulo `K+7` -/
theorem valley_mod (H : HeadRing ε τ K) {j : ℕ} (hj : j < K + 7) :
    H.v (H.s ((j + 1) % (K + 7))) = H.v (H.s (j + 1)) ∧ dirOut H.v (H.s ((j + 1) % (K + 7))) = dirOut H.v (H.s (j + 1)) := by
  rcases (show j + 1 ≤ K + 7 from hj).lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
  · have a := H.star.per 0
    have b := H.star.per 1
    rw [h, Nat.mod_self, H.s_zero, s_last]
    rw [zero_add] at a
    refine ⟨a.symm, ?_⟩
    unfold dirOut
    rw [a, zero_add, add_comm H.n 1, b]

theorem exists_min_pos (M : ℕ) (g : ℕ → ℝ) (hg : ∀ j < M, 0 < g j) : ∃ m > 0, ∀ j < M, m ≤ g j := by
  induction M with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (by omega)⟩
  | succ M ih =>
    obtain ⟨m, hm, h⟩ := ih fun j hj => hg j (by omega)
    refine ⟨min m (g M), lt_min hm (hg M (by omega)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
    · exact (min_le_left _ _).trans (h j h1)
    · exact min_le_right _ _

/-- the fourth foot: the asymptotic form of `Φ` at the corner, for a real parameter `x` -/
theorem fourth_foot {a : ℝ} {P A B : ℂ} (hB : B ≠ 0) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hA : P = (a : ℂ) * B)
    (h : ‖P / (((ρ * x : ℝ) : ℂ) * B) - 1‖ < 1 / 10) : 9 / 10 * (ρ * x) < a := by
  have hr : 0 < ρ * x := mul_pos hρ hx
  have e : P / (((ρ * x : ℝ) : ℂ) * B) - 1 = ((a / (ρ * x) - 1 : ℝ) : ℂ) := by
    have : ((ρ * x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hA, mul_div_mul_right _ _ hB]; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 := (abs_lt.1 h).1
  have h2 : 9 / 10 < a / (ρ * x) := by linarith
  exact (lt_div_iff₀ hr).1 h2

/-! ### one head -/

/-- the parameters of the feet on the head -/
noncomputable def feetT (s s' a a' : ℝ) (g : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if k ≤ 3 then s + a * footR (k - 1) else if k + 3 ≤ N then g k else s' - a' * footR (N - k)

set_option maxHeartbeats 1600000 in
/-- for a fine mesh the images of the feet are a `NewHead` -/
theorem head_exists (H : HeadRing ε τ K) {f : ℂ → ℂ} {ξ : ℕ → ℝ} {ϱ : ℝ} {p : Par K} {Λ : ℕ → ℂ} (hB : BdryMap H.n H.v f ξ)
    (hp : Surface.IsParam p) (hι : H.IotaOk ξ ϱ p) (hΛ : H.LamOk f ξ ϱ p Λ) (hw : ∀ i, ∃ c : LocalChart p, c.kind = .wedge i)
    {j : ℕ} (hj : j < K + 7) {ν e₁ : ℝ} (hν : 0 < ν) (he : 0 < e₁) (he1 : e₁ ≤ 1) :
    ∃ η > 0, ∃ δ₁ > 0, ∀ (δ η' : ℝ) (N : ℕ → ℕ) (th : ℕ → ℕ → ℝ) (bw : ℕ → ℕ → Vx), 0 < δ → δ < δ₁ → η' ≤ η → MeshBdry p δ η' N th bw →
      ∃ t, NewHead H j ν e₁ (N j) (fun k => H.V f ξ ϱ p Λ δ (bw j k)) t := by
  obtain ⟨h, hc, hm, hcor, hΦ⟩ := exists_param H hB hp hι
  have hn := H.star.pos
  have hsj := s_succ H j
  have hsn : H.s (j + 1) ≤ H.n := by rw [← s_last H]; exact H.s_mono.monotone hj
  have hh0 := hcor j hj.le
  have hh1 := hcor (j + 1) hj
  set s := H.s j with hs
  set s' := H.s (j + 1) with hs'
  set m := s' - 1 with hmdef
  have hm1 : s' = m + 1 := by omega
  have hm1R : (s' : ℝ) = m + 1 := by exact_mod_cast hm1
  set j' := (j + 1) % (K + 7) with hj'
  have hj'lt : j' < K + 7 := Nat.mod_lt _ (by omega)
  obtain ⟨vm1, vm2⟩ := valley_mod H hj
  rw [← hj', ← hs'] at vm1 vm2
  set d := dirOut H.v s with hd
  set d' := dirOut H.v m with hd'
  have hd0 : d ≠ 0 := edge_ne H.star s
  have hd0' : d' ≠ 0 := edge_ne H.star m
  have hds0 : dirOut H.v s' ≠ 0 := edge_ne H.star s'
  have hdn := norm_pos_iff.2 hd0
  have hdn' := norm_pos_iff.2 hd0'
  obtain ⟨r, hr, hΛj⟩ := hΛ.dir j hj
  obtain ⟨r', hr', hΛj'⟩ := hΛ.dir j' hj'lt
  rw [vm2] at hΛj'
  set q := ‖dirOut H.v s'‖ / ‖d'‖ with hq
  have hq0 : 0 < q := div_pos (norm_pos_iff.2 hds0) hdn'
  have hval : Λ j' * e108 = -(((r' * q : ℝ) : ℂ) * d') := by
    have := valley_dir H j
    rw [← hs', ← hmdef, ← hd', ← hq] at this
    rw [hΛj']
    calc (r' : ℂ) * dirOut H.v s' * e108 = r' * (e108 * dirOut H.v s') := by ring
      _ = _ := by rw [this]; push_cast; ring
  -- a smaller step, so that the tips are near the valleys
  set e₂ := min e₁ (ν / (‖d‖ + ‖d'‖ + 1)) with he₂
  have he2 : 0 < e₂ := lt_min he (by positivity)
  have hνd : ∀ x : ℝ, 0 ≤ x → x < e₂ → ‖d‖ * x < ν ∧ ‖d'‖ * x < ν := by
    intro x hx0 hx
    have h1 : x * (‖d‖ + ‖d'‖ + 1) < ν := (lt_div_iff₀ (by positivity)).1 (hx.trans_le (min_le_right _ _))
    constructor <;> nlinarith
  -- uniform continuity of the parameter
  obtain ⟨η₀, hη₀, hunif⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := cornerAng p j) (b := cornerAng p (j + 1))).uniformContinuousOn_of_continuous
    hc.continuousOn) e₂ he2
  obtain ⟨c, hck⟩ := hw ⟨j, hj⟩
  obtain ⟨c', hck'⟩ := hw ⟨j', hj'lt⟩
  -- the asymptotic form at the two corners
  have hf1 := (Metric.tendsto_nhds.1 (hΛ.form c _ hck)) (1 / 10) (by norm_num)
  have hf2 := (Metric.tendsto_nhds.1 (hΛ.form c' _ hck')) (1 / 10) (by norm_num)
  obtain ⟨ρ₁, hρ₁, hb1⟩ := Metric.mem_nhdsWithin_iff.1 hf1
  obtain ⟨ρ₂, hρ₂, hb2⟩ := Metric.mem_nhdsWithin_iff.1 hf2
  refine ⟨η₀ / 4, by positivity, min (min ρ₁ ρ₂) (min c.rad c'.rad) / 8,
    by have := c.rad_pos; have := c'.rad_pos; positivity, fun δ η' N th bw hδ hδ₁ hη' hM => ?_⟩
  have hδ8 : δ * 8 < min (min ρ₁ ρ₂) (min c.rad c'.rad) := by linarith
  set x := δ * (3 / 2 + 2 * ((3 : ℕ) : ℝ)) with hx
  have hx' : x = δ * 7.5 := by rw [hx]; push_cast; ring
  have hx0 : 0 < x := by rw [hx']; positivity
  have x1 : x < ρ₁ := by rw [hx']; linarith [min_le_left (min ρ₁ ρ₂) (min c.rad c'.rad), min_le_left ρ₁ ρ₂]
  have x2 : x < ρ₂ := by rw [hx']; linarith [min_le_left (min ρ₁ ρ₂) (min c.rad c'.rad), min_le_right ρ₁ ρ₂]
  have x3 : x < c.rad := by rw [hx']; linarith [min_le_right (min ρ₁ ρ₂) (min c.rad c'.rad), min_le_left c.rad c'.rad]
  have x4 : x < c'.rad := by rw [hx']; linarith [min_le_right (min ρ₁ ρ₂) (min c.rad c'.rad), min_le_right c.rad c'.rad]
  have hN := hM.large j hj
  set M := N j with hMdef
  -- the angles of the feet
  have thm : ∀ a b, a ≤ b → b ≤ M + 1 → th j a ≤ th j b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (hM.mono j hj b (by omega)).le
  have thI : ∀ a ≤ M + 1, th j a ∈ Icc (cornerAng p j) (cornerAng p (j + 1)) := fun a ha =>
    ⟨by rw [← hM.first j hj]; exact thm 0 a (by omega) ha, by rw [← hM.last j hj]; exact thm a (M + 1) ha le_rfl⟩
  have thf : ∀ a, a ≤ M → th j (a + 1) - th j a < η₀ / 4 := fun a ha => (hM.fine j hj a ha).trans_le hη'
  set g : ℕ → ℝ := fun k => h (th j k) with hg
  have g0 : g 0 = s := by show h (th j 0) = s; rw [hM.first j hj, hh0]
  have gl : g (M + 1) = s' := by show h (th j (M + 1)) = s'; rw [hM.last j hj, hh1]
  have gm : ∀ a, a ≤ M → g a < g (a + 1) := fun a ha => hm (hM.mono j hj a ha)
  have gmm : ∀ a b, a ≤ b → b ≤ M + 1 → g a ≤ g b := fun a b h1 h2 => hm.monotone (thm a b h1 h2)
  have gnear : ∀ a b, a ≤ b → b ≤ M + 1 → th j b - th j a < η₀ → g b - g a < e₂ := by
    intro a b hab hb hlt
    have := hunif _ (thI b hb) _ (thI a (by omega)) (by rw [Real.dist_eq, abs_of_nonneg (by linarith [thm a b hab hb])]; exact hlt)
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans_lt this
  have g4 : g 4 - s < e₂ := by
    rw [← g0]
    refine gnear 0 4 (by omega) (by omega) ?_
    linarith [thf 0 (by omega), thf 1 (by omega), thf 2 (by omega), thf 3 (by omega)]
  have g3' : s' - g (M - 3) < e₂ := by
    rw [← gl]
    refine gnear (M - 3) (M + 1) (by omega) le_rfl ?_
    have a1 := thf (M - 3) (by omega)
    have a2 := thf (M - 3 + 1) (by omega)
    have a3 := thf (M - 3 + 1 + 1) (by omega)
    have a4 := thf (M - 3 + 1 + 1 + 1) (by omega)
    rw [show M - 3 + 1 + 1 + 1 + 1 = M + 1 by omega] at a4
    linarith
  have gI : ∀ a, 1 ≤ a → a ≤ M → (s : ℝ) < g a ∧ g a < s' := fun a h1 h2 =>
    ⟨by rw [← g0]; exact (gm 0 (by omega)).trans_le (gmm 1 a h1 (by omega)), by rw [← gl]; exact (gm a h2).trans_le (gmm (a + 1) (M + 1) (by omega) le_rfl)⟩
  -- `Φ` on the wall
  have hon : ∀ a, 1 ≤ a → a ≤ M → H.Phi f ξ ϱ p (circ (th j a)) = pl H.v (g a) := by
    intro a h1 h2
    obtain ⟨b1, b2⟩ := gI a h1 h2
    rw [hΦ]
    exact plPer_eq hn _ ⟨(Nat.cast_nonneg _).trans b1.le, b2.trans_le (by exact_mod_cast hsn)⟩
  -- the scale of the gadget
  set c₀ : ℝ := 9 / 10 * δ ^ (9 / 10 : ℝ) with hc₀
  have hδp : 0 < δ ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hc0 : 0 < c₀ := by positivity
  set a := r * c₀ with ha
  set a' := r' * q * c₀ with ha'
  have ha0 : 0 < a := by positivity
  have ha0' : 0 < a' := by positivity
  obtain ⟨F1, F2, F3, F4⟩ := corner_feet
  obtain ⟨fv0, fv2⟩ := footR_vals
  have hV : ∀ (i : ℕ) (u : CV), H.V f ξ ϱ p Λ δ (.inr (i, u)) = H.v (H.s i) + Λ i * (c₀ : ℂ) * u.pos := fun i u => rfl
  have hxp : x ^ (9 / 10 : ℝ) = 7.5 ^ (9 / 10 : ℝ) * δ ^ (9 / 10 : ℝ) := by
    rw [hx', mul_comm, Real.mul_rpow (by norm_num) hδ.le]
  have hexp : (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) := by push_cast; ring
  have hxC : (x : ℂ) ^ (9 / 10 : ℂ) = ((x ^ (9 / 10 : ℝ) : ℝ) : ℂ) := by rw [hexp, Complex.ofReal_cpow hx0.le]
  have hxpos : 0 < x ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
  obtain ⟨w1, w2⟩ := wall_mem hx0
  -- the fourth foot on wall 1 is behind the third
  have L4 : a * footR 2 < g 4 - s := by
    have e1 := hM.chart₁ j hj c ⟨_, hck, rfl⟩ 3 (by omega) x3
    have e2 := hb1 ⟨by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact x1, w1⟩
    have e2 : dist ((H.Phi f ξ ϱ p (c.χ (x : ℂ)) - H.v s) / (Λ j * (x : ℂ) ^ (9 / 10 : ℂ))) 1 < 1 / 10 := e2
    rw [← e1, hon 4 (by omega) (by omega), dist_eq_norm, hΛj, ← hd, hxC] at e2
    have e3 : pl H.v (g 4) - H.v s = ((g 4 - s : ℝ) : ℂ) * d := by
      rw [pl_lin _ s (gI 4 (by omega) (by omega)).1.le (by linarith [min_le_left e₁ (ν / (‖d‖ + ‖d'‖ + 1))])]; ring
    have e4 : (r : ℂ) * d * ((x ^ (9 / 10 : ℝ) : ℝ) : ℂ) = ((r * x ^ (9 / 10 : ℝ) : ℝ) : ℂ) * d := by push_cast; ring
    rw [e4] at e2
    have e5 := fourth_foot (A := 0) hd0 hr hxpos e3 e2
    refine lt_of_le_of_lt ?_ e5
    rw [ha, hc₀, hxp]
    exact (third_fourth hr hδp).le
  -- the same on wall 2
  have R4 : a' * footR 2 < s' - g (M - 3) := by
    have e1 := hM.chart₂ j hj c' ⟨_, hck', rfl⟩ 3 (by omega) x4
    have e2 := hb2 ⟨by rw [mem_ball, dist_zero_right, norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact x2, w2⟩
    have e2 : dist ((H.Phi f ξ ϱ p (c'.χ (omega * (x : ℂ))) - H.v (H.s j')) / (Λ j' * (omega * (x : ℂ)) ^ (9 / 10 : ℂ))) 1 < 1 / 10 := e2
    have e6 : (omega * (x : ℂ)) ^ (9 / 10 : ℂ) = ((x ^ (9 / 10 : ℝ) : ℝ) : ℂ) * e108 := by
      have := real_mul_cpow hx0 (show (0:ℝ) < 9 / 10 by norm_num) omega
      rw [← hexp, omega_pow] at this
      rw [mul_comm]; exact this
    have b3 := gI (M - 3) (by omega) (by omega)
    rw [← e1, hon (M - 3) (by omega) (by omega), dist_eq_norm, vm1, e6] at e2
    have e3 : pl H.v (g (M - 3)) - H.v s' = ((s' - g (M - 3) : ℝ) : ℂ) * (-d') := by
      rw [pl_lin _ m (by linarith [min_le_left e₁ (ν / (‖d‖ + ‖d'‖ + 1))]) (by linarith [b3.2]), hm1, hd']
      unfold dirOut; push_cast; ring
    have e4 : Λ j' * (((x ^ (9 / 10 : ℝ) : ℝ) : ℂ) * e108) = ((r' * q * x ^ (9 / 10 : ℝ) : ℝ) : ℂ) * (-d') := by
      calc _ = Λ j' * e108 * ((x ^ (9 / 10 : ℝ) : ℝ) : ℂ) := by ring
        _ = _ := by rw [hval]; push_cast; ring
    rw [e4] at e2
    have e5 := fourth_foot (A := 0) (neg_ne_zero.2 hd0') (mul_pos hr' hq0) hxpos e3 e2
    refine lt_of_le_of_lt ?_ e5
    rw [ha', hc₀, hxp]
    exact (third_fourth (mul_pos hr' hq0) hδp).le
  have foot0 : ∀ k, 0 < footR k := fun k => F3.trans_le (F4.monotone (Nat.zero_le k))
  have Lk : ∀ k ≤ 2, 0 < a * footR k ∧ a * footR k ≤ a * footR 2 := fun k hk =>
    ⟨mul_pos ha0 (foot0 k), mul_le_mul_of_nonneg_left (F4.monotone hk) ha0.le⟩
  have Rk : ∀ k ≤ 2, 0 < a' * footR k ∧ a' * footR k ≤ a' * footR 2 := fun k hk =>
    ⟨mul_pos ha0' (foot0 k), mul_le_mul_of_nonneg_left (F4.monotone hk) ha0'.le⟩
  have he21 : e₂ ≤ e₁ := min_le_left _ _
  -- the parameters
  set t := feetT s s' a a' g M with ht
  have tA : ∀ k, k ≤ 3 → t k = s + a * footR (k - 1) := fun k hk => by rw [ht]; unfold feetT; rw [ite_eq_left hk]
  have tB : ∀ k, 4 ≤ k → k + 3 ≤ M → t k = g k := fun k h1 h2 => by rw [ht]; unfold feetT; rw [ite_eq_right (by omega), ite_eq_left h2]
  have tC : ∀ k, M < k + 3 → t k = s' - a' * footR (M - k) := fun k h2 => by
    rw [ht]; unfold feetT; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have gM : g 4 ≤ g (M - 3) := gmm 4 (M - 3) (by omega) (by omega)
  -- order and steps
  have tstep : ∀ k, 1 ≤ k → k < M → t k < t (k + 1) ∧ t (k + 1) - t k < e₂ := by
    intro k h1 h2
    rcases Nat.lt_or_ge k 3 with c1 | c1
    · rw [tA k c1.le, tA (k + 1) c1]
      have := mul_lt_mul_of_pos_left (F4 (show k - 1 < k + 1 - 1 by omega)) ha0
      have b1 := Lk (k + 1 - 1) (by omega)
      have b2 := Lk (k - 1) (by omega)
      constructor <;> linarith
    rcases c1.eq_or_lt with rfl | c1
    · rw [tA 3 le_rfl, tB 4 le_rfl (by omega)]
      have b2 := Lk 2 le_rfl
      simp only [show 3 - 1 = 2 from rfl]
      constructor <;> linarith
    rcases Nat.lt_or_ge (k + 1 + 3) (M + 1) with c2 | c2
    · rw [tB k c1 (by omega), tB (k + 1) (by omega) (by omega)]
      refine ⟨gm k (by omega), gnear k (k + 1) (by omega) (by omega) ?_⟩
      linarith [thf k (by omega)]
    rcases Nat.lt_or_ge (k + 3) (M + 1) with c3 | c3
    · obtain rfl : k = M - 3 := by omega
      rw [tB _ (by omega) (by omega), tC _ (by omega), show M - (M - 3 + 1) = 2 by omega]
      have b2 := Rk 2 le_rfl
      constructor <;> linarith
    · rw [tC k (by omega), tC (k + 1) (by omega)]
      have := mul_lt_mul_of_pos_left (F4 (show M - (k + 1) < M - k by omega)) ha0'
      have b1 := Rk (M - (k + 1)) (by omega)
      have b2 := Rk (M - k) (by omega)
      constructor <;> linarith
  have t1 : t 1 = s + a * footR 0 := tA 1 (by omega)
  have tM : t M = s' - a' * footR 0 := by rw [tC M (by omega), Nat.sub_self]
  have L0 := Lk 0 (by omega)
  have R0 := Rk 0 (by omega)
  refine ⟨t, ⟨by omega, by rw [t1]; linarith, by rw [tM]; linarith, fun k h1 h2 => (tstep k h1 h2).1,
    fun k h1 h2 => (tstep k h1 h2).2.trans_le he21, by rw [t1]; linarith, by rw [tM]; linarith, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- the feet are on the head
    intro k h1 h2
    show H.V f ξ ϱ p Λ δ (bw j k) = pl H.v (t k)
    rcases Nat.lt_or_ge 3 k with c1 | c1
    · rcases Nat.lt_or_ge M (k + 3) with c2 | c2
      · have b := hM.near₂ j hj (M - k) (by omega)
        rw [← hMdef, show M - (M - k) = k by omega] at b
        have bR := Rk (M - k) (by omega)
        rw [b, ← hj', hV, F2, tC k c2, vm1, pl_lin _ m (by linarith) (by linarith), hm1]
        have e1 : Λ j' * (c₀ : ℂ) * ((footR (M - k) : ℂ) * e108) = Λ j' * e108 * (c₀ * footR (M - k)) := by ring
        rw [e1, hval, ha', hd']; unfold dirOut; push_cast; ring
      · rw [hM.far j hj k c1 c2, tB k c1 c2, ← hon k h1 h2]; rfl
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have bL := Lk i (by omega)
      rw [hM.near₁ j hj i (by omega), hV, F1, tA _ c1, Nat.add_sub_cancel, pl_lin _ s (by linarith) (by linarith), hΛj, ← hd, ha]
      push_cast; ring
  · -- the tips
    show ‖H.V f ξ ϱ p Λ δ (bw j 0) - H.v s‖ < ν
    rw [hM.tip₁ j hj, hV, add_sub_cancel_left, hΛj, ← hd, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hc0]
    have b1 := (hνd (a * footR 0) L0.1.le (by linarith)).1
    have b2 := mul_le_mul_of_nonneg_left norm_tip.le (show 0 ≤ r * ‖d‖ * c₀ by positivity)
    have e1 : r * ‖d‖ * c₀ * footR 0 = ‖d‖ * (a * footR 0) := by rw [ha]; ring
    linarith
  · show ‖H.V f ξ ϱ p Λ δ (bw j (M + 1)) - H.v s'‖ < ν
    have e0 : ‖Λ j'‖ = r' * q * ‖d'‖ := by
      have := congrArg norm hval
      rwa [norm_mul, norm_e108, mul_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hr' hq0)] at this
    rw [hM.tip₂ j hj, hV, vm1, add_sub_cancel_left, norm_mul, norm_mul, e0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    have b1 := (hνd (a' * footR 0) R0.1.le (by linarith)).2
    have b2 := mul_le_mul_of_nonneg_left norm_tip.le (show 0 ≤ r' * q * ‖d'‖ * c₀ by positivity)
    have e1 : r' * q * ‖d'‖ * c₀ * footR 0 = ‖d'‖ * (a' * footR 0) := by rw [ha']; ring
    linarith
  · -- the bend at the first foot of wall 1
    obtain ⟨-, k1, k2⟩ := corner_bend
    set u := (CV.foot .one 0).pos - CV.tip.pos with hu
    refine ⟨u.arg, k1, k2, norm_of_polar (ℓ := r * c₀ * ‖u‖ * ‖d‖) (by positivity) ?_⟩
    show H.V f ξ ϱ p Λ δ (bw j 0) - H.V f ξ ϱ p Λ δ (bw j (0 + 1)) = _
    rw [hM.tip₁ j hj, hM.near₁ j hj 0 (by omega), hV, hV, hΛj, ← hd]
    have e1 := Complex.norm_mul_exp_arg_mul_I u
    have e2 := dirOut_ψ H s
    rw [← hd] at e2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    calc _ = (r : ℂ) * c₀ * (-d) * u := by rw [hu]; ring
      _ = _ := by rw [e2]; conv_lhs => rw [← e1]
                  push_cast; ring
  · -- the bend at the first foot of wall 2
    obtain ⟨-, k1, k2⟩ := corner_bend_two
    set u := ((CV.foot .two 0).pos - CV.tip.pos) / e108 with hu
    have he0 : e108 ≠ 0 := norm_pos_iff.1 (by rw [norm_e108]; norm_num)
    refine ⟨-u.arg, by linarith, by linarith, norm_of_polar (ℓ := r' * q * c₀ * ‖u‖ * ‖d'‖) (by positivity) ?_⟩
    show H.V f ξ ϱ p Λ δ (bw j M) - H.V f ξ ϱ p Λ δ (bw j (M + 1)) = _
    have b := hM.near₂ j hj 0 (by omega)
    rw [← hMdef, Nat.sub_zero] at b
    rw [hM.tip₂ j hj, b, hV, hV]
    have e1 := Complex.norm_mul_exp_arg_mul_I u
    have e2 := dirOut_ψ H m
    rw [← hd'] at e2
    have e3 : (CV.foot .two 0).pos - CV.tip.pos = e108 * u := by rw [hu]; field_simp
    rw [sub_neg_eq_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    calc _ = Λ j' * c₀ * ((CV.foot .two 0).pos - CV.tip.pos) := by ring
      _ = Λ j' * e108 * c₀ * u := by rw [e3]; ring
      _ = ((r' * q : ℝ) : ℂ) * c₀ * (-d') * u := by rw [hval]; ring
      _ = _ := by rw [e2]; conv_lhs => rw [← e1]
                  push_cast; ring

end RoundLean.Assembly.Heads

namespace RoundLean.Assembly

/-- **the new boundary pieces** (`HeadsStmt`) -/
theorem headsStmt : HeadsStmt := by
  intro ε τ K H f ξ ϱ p Λ hε hτ hB hp hι hΛ hw
  have one : ∀ j, ∃ η > 0, ∃ δ₁ > 0, j < K + 7 → ∀ (δ η' : ℝ) (N : ℕ → ℕ) (th : ℕ → ℕ → ℝ) (bw : ℕ → ℕ → Vx), 0 < δ → δ < δ₁ → η' ≤ η →
      MeshBdry p δ η' N th bw → ∃ (n : ℕ) (u : ℕ → ℂ), WeakPoly n u ∧ aspect (hull u) < gammaStar + ε ∧
        bdry n u = edge (H.b j) (H.mid j) + edge (H.mid j) (H.b (j + 1))
          + edge (H.b (j + 1)) (H.V f ξ ϱ p Λ δ (.inr ((j + 1) % (K + 7), .tip)))
          - ∑ k ∈ Finset.range (N j + 1), edge (H.V f ξ ϱ p Λ δ (bw j k)) (H.V f ξ ϱ p Λ δ (bw j (k + 1)))
          + edge (H.V f ξ ϱ p Λ δ (.inr (j, .tip))) (H.b j) := by
    intro j
    by_cases hj : j < K + 7
    · obtain ⟨ν₁, hν₁, hweak⟩ := Heads.piece_weak H hτ j
      obtain ⟨ν₂, hν₂, hratio⟩ := Heads.piece_ratio H hε j
      obtain ⟨e₀, he₀, hratio⟩ := hratio (min ν₁ ν₂) (lt_min hν₁ hν₂) (min_le_right _ _)
      obtain ⟨η, hη, δ₁, hδ₁, hall⟩ := Heads.head_exists H hB hp hι hΛ hw hj (lt_min hν₁ hν₂) (lt_min he₀ one_pos) (min_le_right _ _)
      refine ⟨η, hη, δ₁, hδ₁, fun _ δ η' N th bw h1 h2 h3 hM => ?_⟩
      obtain ⟨t, ht⟩ := hall δ η' N th bw h1 h2 h3 hM
      have hW := hweak _ _ _ _ _ (min_le_left _ _) (min_le_right _ _) ht
      refine ⟨_, _, hW, hratio _ _ _ _ (min_le_left _ _) ht hW, ?_⟩
      rw [Heads.piece_bdry, hM.tip₁ j hj, hM.tip₂ j hj]
    · exact ⟨1, one_pos, 1, one_pos, fun h => absurd h hj⟩
  choose η hη δ₁ hδ₁ hall using one
  obtain ⟨η₀, hη₀, a1⟩ := Heads.exists_min_pos (K + 7) η fun j _ => hη j
  obtain ⟨δ₀, hδ₀, a2⟩ := Heads.exists_min_pos (K + 7) δ₁ fun j _ => hδ₁ j
  exact ⟨η₀, hη₀, δ₀, hδ₀, fun δ N th bw h1 h2 hM j hj => hall j hj δ η₀ N th bw h1 (h2.trans_le (a2 j hj)) (a1 j hj) hM⟩

end RoundLean.Assembly
