/-
The Riemann mapping theorem for bounded regions: a bounded simply connected open set that contains 0 is mapped
bijectively and holomorphically onto the open unit disk, with 0 to 0.
-/
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import RoundLean.ConformalMap.Montel

open Metric Set Filter Topology

namespace RoundLean

/-! ### the automorphisms of the disk -/

/-- `w ↦ (w - a) / (1 - ā w)` -/
noncomputable def mob (a w : ℂ) : ℂ := (w - a) / (1 - (starRingEnd ℂ) a * w)

theorem mob_denom {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : 1 - (starRingEnd ℂ) a * w ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) a * w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg w]

theorem mob_norm {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : ‖mob a w‖ < 1 := by
  have hd := norm_pos_iff.2 (mob_denom ha hw)
  rw [mob, norm_div, div_lt_one hd]
  refine lt_of_pow_lt_pow_left₀ 2 hd.le ?_
  have e : ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  nlinarith [mul_pos h1 h2]

theorem mob_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mob a) (ball 0 1) := by
  intro w hw v hv h
  rw [mem_ball_zero_iff] at hw hv
  rw [mob, mob, div_eq_div_iff (mob_denom ha hw) (mob_denom ha hv)] at h
  have h1 : (1 - (starRingEnd ℂ) a * a) * (w - v) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mob_denom ha ha))

theorem mob_hasDerivAt {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (mob a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * w) ^ 2) w := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 w := (hasDerivAt_id w).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => 1 - (starRingEnd ℂ) a * w) (-((starRingEnd ℂ) a)) w := by
    simpa using ((hasDerivAt_id w).const_mul ((starRingEnd ℂ) a)).const_sub 1
  have h3 := h1.fun_div h2 (mob_denom ha hw)
  refine h3.congr_deriv ?_
  congr 1
  ring

/-! ### a continuous square root of a holomorphic function is holomorphic -/

theorem hasDerivAt_of_sq {k g : ℂ → ℂ} {z g' : ℂ} (hk : ContinuousAt k z) (hsq : ∀ w, k w ^ 2 = g w) (hg : HasDerivAt g g' z)
    (h0 : k z ≠ 0) : HasDerivAt k (g' / (2 * k z)) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have h2 : k z + k z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h0
  have hs : Tendsto (fun w => k w + k z) (𝓝[≠] z) (𝓝 (k z + k z)) := (hk.mono_left nhdsWithin_le_nhds).add_const _
  have h3 := hg.div hs h2
  rw [← two_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hs.eventually_ne h2, self_mem_nhdsWithin] with w hw hwz
  have hwz' : w - z ≠ 0 := sub_ne_zero.2 hwz
  simp only [Pi.div_apply, slope_def_field, ← hsq]
  field_simp
  ring

/-! ### the family, and the improvement by a square root -/

/-- the family of the extremal problem: injective holomorphic maps of `Q` into the open disk that fix 0 -/
structure DiskMap (Q : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f Q
  inj : InjOn f Q
  maps : MapsTo f Q (ball 0 1)
  zero : f 0 = 0

/-- if a point of the disk is not in the image, then there is a member of the family with a larger derivative at 0 -/
theorem DiskMap.improve {Q : Set ℂ} (hQ : IsOpen Q) (hs : IsSimplyConnected Q) (h0 : (0 : ℂ) ∈ Q) {f : ℂ → ℂ} (hf : DiskMap Q f)
    (hd : deriv f 0 ≠ 0) {a : ℂ} (ha : ‖a‖ < 1) (haf : a ∉ f '' Q) : ∃ h, DiskMap Q h ∧ ‖deriv f 0‖ < ‖deriv h 0‖ := by
  have hfn : ∀ z ∈ Q, ‖f z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hf.maps hz)
  have hfd : ∀ z ∈ Q, HasDerivAt f (deriv f z) z := fun z hz => ((hf.diff z hz).differentiableAt (hQ.mem_nhds hz)).hasDerivAt
  have hgd : ∀ z ∈ Q, HasDerivAt (fun z => mob a (f z)) _ z := fun z hz => (mob_hasDerivAt ha (hfn z hz)).comp z (hfd z hz)
  have hg0 : ∀ z ∈ Q, mob a (f z) ≠ 0 := fun z hz h =>
    haf ⟨z, hz, sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right (mob_denom ha (hfn z hz)))⟩
  obtain ⟨k, hkc, hk⟩ := Complex.exists_continuousOn_pow_eq hs hQ (g := fun z => mob a (f z))
    (fun z hz => (hgd z hz).continuousAt.continuousWithinAt) (by rintro ⟨z, hz, h⟩; exact hg0 z hz h) two_ne_zero
  have hk0 : ∀ z ∈ Q, k z ≠ 0 := by
    intro z hz h
    refine hg0 z hz ?_
    rw [← hk z, h]; norm_num
  have hkn : ∀ z ∈ Q, ‖k z‖ < 1 := by
    intro z hz
    have h1 := mob_norm ha (hfn z hz)
    rw [← hk z, norm_pow] at h1
    nlinarith [norm_nonneg (k z)]
  have hkd : ∀ z ∈ Q, HasDerivAt k _ z := fun z hz =>
    hasDerivAt_of_sq (hkc.continuousAt (hQ.mem_nhds hz)) hk (hgd z hz) (hk0 z hz)
  set b := k 0 with hb
  have hbn : ‖b‖ < 1 := hkn 0 h0
  have hhd : ∀ z ∈ Q, HasDerivAt (fun z => mob b (k z)) _ z := fun z hz => (mob_hasDerivAt hbn (hkn z hz)).comp z (hkd z hz)
  refine ⟨fun z => mob b (k z), ⟨fun z hz => (hhd z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz w hw h
    have h1 := mob_injOn hbn (mem_ball_zero_iff.2 (hkn z hz)) (mem_ball_zero_iff.2 (hkn w hw)) h
    refine hf.inj hz hw (mob_injOn ha (hf.maps hz) (hf.maps hw) ?_)
    rw [← hk z, ← hk w, h1]
  · intro z hz
    exact mem_ball_zero_iff.2 (mob_norm hbn (hkn z hz))
  · simp [mob, ← hb]
  · have hba : b ^ 2 = -a := by rw [hb, hk 0, hf.zero]; simp [mob]
    have hba' : ‖a‖ = ‖b‖ ^ 2 := by rw [← norm_pow, hba, norm_neg]
    have hbp : 0 < ‖b‖ := norm_pos_iff.2 (hk0 0 h0)
    have hc : ∀ c : ℂ, ‖c‖ < 1 → ‖1 - (starRingEnd ℂ) c * c‖ = 1 - ‖c‖ ^ 2 := by
      intro c hc
      have e : 1 - (starRingEnd ℂ) c * c = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg c])]
    rw [(hhd 0 h0).deriv, hf.zero, ← hb]
    simp only [mul_zero, sub_zero, one_pow, div_one, norm_mul, norm_div, norm_pow, hc a ha, hc b hbn, hba', RCLike.norm_ofNat]
    have hD : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hd
    have hu : 0 < 1 - ‖b‖ ^ 2 := by nlinarith
    have e : (1 - ‖b‖ ^ 2) / (1 - ‖b‖ ^ 2) ^ 2 * ((1 - (‖b‖ ^ 2) ^ 2) * ‖deriv f 0‖ / (2 * ‖b‖)) =
        ‖deriv f 0‖ * ((1 + ‖b‖ ^ 2) / (2 * ‖b‖)) := by
      field_simp
      ring
    rw [e]
    refine lt_mul_of_one_lt_right hD ((one_lt_div (by linarith)).2 ?_)
    nlinarith [sq_pos_of_pos (sub_pos.2 hbn)]

/-! ### the extremal problem -/

/-- the family has a member whose derivative at 0 is not 0, and the derivatives are bounded -/
theorem diskMap_bound {Q : Set ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball 0 r ⊆ Q) {f : ℂ → ℂ} (hf : DiskMap Q f) : ‖deriv f 0‖ ≤ 1 / r := by
  refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.diff.mono hsub) (fun z hz => ?_) hr
  rw [hf.zero]
  exact ball_subset_closedBall (hf.maps (hsub hz))

theorem exists_diskMap {Q : Set ℂ} (hb : Bornology.IsBounded Q) : ∃ f, DiskMap Q f ∧ 0 < ‖deriv f 0‖ := by
  obtain ⟨R, hR, hQR⟩ := hb.subset_ball_lt 0 0
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨fun z => z / R, ⟨by fun_prop, fun z _ w _ h => (div_left_inj₀ hRc).1 h, fun z hz => ?_, by simp⟩, ?_⟩
  · have := mem_ball_zero_iff.1 (hQR hz)
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (div_lt_one hR).2 this
  · have h1 : HasDerivAt (fun z : ℂ => z / R) (1 / R) 0 := (hasDerivAt_id (0 : ℂ)).div_const (R : ℂ)
    rw [h1.deriv]
    exact norm_pos_iff.2 (one_div_ne_zero hRc)

/-- the largest derivative is attained in the family -/
theorem exists_extremal {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) (hb : Bornology.IsBounded Q) (h0 : (0 : ℂ) ∈ Q) :
    ∃ f, DiskMap Q f ∧ deriv f 0 ≠ 0 ∧ ∀ h, DiskMap Q h → ‖deriv h 0‖ ≤ ‖deriv f 0‖ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hQ 0 h0
  obtain ⟨f₀, hf₀, hd₀⟩ := exists_diskMap hb
  set A : Set ℝ := (fun f : ℂ → ℂ => ‖deriv f 0‖) '' {f | DiskMap Q f} with hA
  have hAb : BddAbove A := ⟨1 / r, by rintro _ ⟨f, hf, rfl⟩; exact diskMap_bound hr hsub hf⟩
  have hAn : A.Nonempty := ⟨_, f₀, hf₀, rfl⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hAn hAb
  choose F hF hFu using huA
  obtain ⟨f, φ, hφ, hlim⟩ := montel hQ (B := 1) (fun n => (hF n).diff) fun n z hz => (mem_ball_zero_iff.1 ((hF n).maps hz)).le
  have hdiff : DifferentiableOn ℂ f Q := hlim.differentiableOn (.of_forall fun n => (hF _).diff) hQ
  have hder : ‖deriv f 0‖ = sSup A := by
    have h1 := ((hlim.deriv (.of_forall fun n => (hF _).diff) hQ).tendsto_at h0).norm
    have h2 := hu.comp hφ.tendsto_atTop
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (hFu _).symm
  have hpos : 0 < ‖deriv f 0‖ := by rw [hder]; exact hd₀.trans_le (le_csSup hAb ⟨f₀, hf₀, rfl⟩)
  have hnc : ¬ ∃ c, ∀ z ∈ Q, f z = c := by
    rintro ⟨c, hcf⟩
    have : f =ᶠ[𝓝 0] fun _ => c := by filter_upwards [hQ.mem_nhds h0] with z hz using hcf z hz
    rw [this.deriv_eq, deriv_const, norm_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨f, ⟨hdiff, ?_, ?_, ?_⟩, norm_pos_iff.1 hpos, fun h hh => ?_⟩
  · exact (hurwitz_injOn hQ hc (fun n => (hF _).diff) (fun n => (hF _).inj) hlim).resolve_left hnc
  · have hop := ((hdiff.analyticOnNhd hQ).is_constant_or_isOpen hc).resolve_left hnc Q subset_rfl hQ
    have hcl : f '' Q ⊆ closedBall 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact le_of_tendsto (hlim.tendsto_at hz).norm (.of_forall fun n => (mem_ball_zero_iff.1 ((hF _).maps hz)).le)
    have := interior_maximal hcl hop
    rw [interior_closedBall _ one_ne_zero] at this
    exact fun z hz => this ⟨z, hz, rfl⟩
  · refine tendsto_nhds_unique (hlim.tendsto_at h0) ?_
    simp only [(hF _).zero]
    exact tendsto_const_nhds
  · rw [hder]; exact le_csSup hAb ⟨h, hh, rfl⟩

/-! ### the theorem -/

/-- the Riemann mapping theorem for bounded simply connected regions, with `f 0 = 0` and `f' ≠ 0` at 0 -/
theorem riemann_bounded {Q : Set ℂ} (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hs : IsSimplyConnected Q) (h0 : (0 : ℂ) ∈ Q) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Q ∧ BijOn f Q (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 := by
  obtain ⟨f, hf, hd, hmax⟩ := exists_extremal hQ hs.isPathConnected.isConnected.isPreconnected hb h0
  refine ⟨f, hf.diff, ⟨hf.maps, hf.inj, fun a ha => ?_⟩, hf.zero, hd⟩
  by_contra hcon
  obtain ⟨h, hh, hlt⟩ := hf.improve hQ hs h0 hd (mem_ball_zero_iff.1 ha) hcon
  exact absurd (hmax h hh) (not_le.2 hlt)

/-- the same without the derivative and the value at 0 -/
theorem riemann_star {Q : Set ℂ} (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hs : IsSimplyConnected Q) (h0 : (0 : ℂ) ∈ Q) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Q ∧ BijOn f Q (ball 0 1) := by
  obtain ⟨f, h1, h2, -⟩ := riemann_bounded hQ hb hs h0
  exact ⟨f, h1, h2⟩

/-- a nonempty set that is star-shaped with respect to 0 is simply connected -/
theorem isSimplyConnected_of_star {Q : Set ℂ} (hst : StarConvex ℝ 0 Q) (hne : Q.Nonempty) : IsSimplyConnected Q := by
  have := hst.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible Q

/-- **the Riemann mapping theorem in the form that is used later**: `Q` nonempty, open, bounded, star-shaped with respect to 0
(such a set contains 0 and is not the whole plane) -/
theorem riemann_starConvex {Q : Set ℂ} (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hst : StarConvex ℝ 0 Q) (hne : Q.Nonempty) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Q ∧ BijOn f Q (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 :=
  riemann_bounded hQ hb (isSimplyConnected_of_star hst hne) (hst.mem hne)

end RoundLean
