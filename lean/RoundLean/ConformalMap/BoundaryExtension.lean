/-
The boundary extension theorem: a holomorphic bijection `f` from `Q` onto the open unit disk extends to a homeomorphism of the
closures, if the boundary of `Q` has at each point a half disk or a sector as a coordinate.
The bijection is an assumption here (the Riemann mapping theorem is in `ConformalMap/RiemannMapping.lean`).
Main definitions: `sec`, `SectorAt`, `SectorDomain`, `DiskBij`, `bext`, `binv`, `cay`.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.DSlope
import RoundLean.ConformalMap.BoundaryForm

open Metric Set Filter Topology ComplexConjugate

namespace RoundLean

/-! ### sectors -/

/-- the map `ζ ↦ w + l ζ^e` (principal power) -/
noncomputable def sec (w l : ℂ) (e : ℝ) (ζ : ℂ) : ℂ := w + l * ζ ^ (e : ℂ)

/-- near `w` the set `Q` is an open sector with the vertex `w`: it is the image of a half disk under `ζ ↦ w + l ζ^e`.  The angle is
`π e`, between 0 and 360°; the side that is on the right hand side of an observer at `w` looking into the sector has the direction `l`.
(For `e = 1` this is a half disk.) -/
structure SectorAt (Q : Set ℂ) (w l : ℂ) (e ρ : ℝ) : Prop where
  l_ne : l ≠ 0
  e_pos : 0 < e
  e_lt : e < 2
  rho_pos : 0 < ρ
  image_eq : sec w l e '' halfDisk ρ = Q ∩ ball w (‖l‖ * ρ ^ e)

/-- a bounded open set with a sector (or half disk) at every boundary point -/
structure SectorDomain (Q : Set ℂ) : Prop where
  isOpen : IsOpen Q
  bounded : Bornology.IsBounded Q
  sector : ∀ w ∈ frontier Q, ∃ (l : ℂ) (e ρ : ℝ), SectorAt Q w l e ρ

/-- a holomorphic bijection onto the open unit disk -/
structure DiskBij (Q : Set ℂ) (f : ℂ → ℂ) : Prop where
  isOpen : IsOpen Q
  diff : DifferentiableOn ℂ f Q
  bij : BijOn f Q (ball 0 1)

theorem norm_sec_sub (w l : ℂ) {e : ℝ} (ζ : ℂ) : ‖sec w l e ζ - w‖ = ‖l‖ * ‖ζ‖ ^ e := by
  unfold sec; rw [add_sub_cancel_left, norm_mul, Complex.norm_cpow_real]

theorem sec_zero (w l : ℂ) {e : ℝ} (he : 0 < e) : sec w l e 0 = w := by
  have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  unfold sec; rw [Complex.zero_cpow this, mul_zero, add_zero]

/-- the power is continuous on the closed upper half plane -/
theorem continuousOn_cpow_upper {e : ℝ} (he : 0 < e) : ContinuousOn (fun ζ : ℂ => ζ ^ (e : ℂ)) {ζ | 0 ≤ ζ.im} := by
  intro z hz
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  by_cases h0 : z = 0
  · subst h0
    apply ContinuousAt.continuousWithinAt
    show Tendsto _ _ (𝓝 ((0 : ℂ) ^ (e : ℂ)))
    rw [Complex.zero_cpow heC, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_cpow_real]
    have h1 : ContinuousAt (fun ζ : ℂ => ‖ζ‖ ^ e) 0 := continuous_norm.continuousAt.rpow_const (Or.inr he.le)
    have h2 := h1.tendsto
    rwa [norm_zero, Real.zero_rpow he.ne'] at h2
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_id.cpow continuousAt_const hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at hs
    have hre : z.re < 0 := lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)
    have h1 := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre hs.2
    have h2 : ContinuousWithinAt (fun ζ : ℂ => Complex.exp (Complex.log ζ * e)) {ζ : ℂ | 0 ≤ ζ.im} z :=
      Complex.continuous_exp.continuousAt.comp_continuousWithinAt (h1.mul continuousWithinAt_const)
    refine h2.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero h0 _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw
    exact Complex.cpow_def_of_ne_zero hw _

theorem continuousOn_sec (w l : ℂ) {e : ℝ} (he : 0 < e) : ContinuousOn (sec w l e) {ζ | 0 ≤ ζ.im} :=
  continuousOn_const.add (continuousOn_const.mul (continuousOn_cpow_upper he))

namespace SectorAt

variable {Q : Set ℂ} {w l : ℂ} {e ρ : ℝ}

theorem mem (h : SectorAt Q w l e ρ) {ζ : ℂ} (hζ : ζ ∈ halfDisk ρ) : sec w l e ζ ∈ Q := by
  have : sec w l e ζ ∈ sec w l e '' halfDisk ρ := mem_image_of_mem _ hζ
  rw [h.image_eq] at this
  exact this.1

/-- the points of the diameter go to points outside of `Q` (here `e < 2` is used) -/
theorem axis_notMem (h : SectorAt Q w l e ρ) {x : ℝ} (hx : |x| < ρ) : sec w l e x ∉ Q := by
  intro hQ
  have he := h.e_pos
  have hl : 0 < ‖l‖ := norm_pos_iff.2 h.l_ne
  have h1 : sec w l e x ∈ sec w l e '' halfDisk ρ := by
    rw [h.image_eq]
    refine ⟨hQ, ?_⟩
    rw [mem_ball, dist_eq_norm, norm_sec_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hx he) hl
  obtain ⟨ζ, ⟨_, hζ⟩, h2⟩ := h1
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have h3 : ζ ^ (e : ℂ) = (x : ℂ) ^ (e : ℂ) := by
    unfold sec at h2
    exact mul_left_cancel₀ h.l_ne (add_left_cancel h2)
  have hx0 : (x : ℂ) ≠ 0 := by
    intro h0
    have h4 := congrArg norm h3
    rw [Complex.norm_cpow_real, Complex.norm_cpow_real, h0, norm_zero, Real.zero_rpow he.ne'] at h4
    exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hζ0) e).ne' h4
  rw [Complex.cpow_def_of_ne_zero hζ0, Complex.cpow_def_of_ne_zero hx0, Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.log_im, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, mul_one, add_zero] at h4
  have hpi := Real.pi_pos
  have a1 : 0 < ζ.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hζ.le) fun h5 => by
    have := (Complex.arg_eq_zero_iff.1 h5.symm).2; linarith
  have a2 : ζ.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun h5 => by
    have := (Complex.arg_eq_pi_iff.1 h5).2; linarith
  have b0 : Complex.arg (x : ℂ) = 0 ∨ Complex.arg (x : ℂ) = Real.pi := by
    rcases le_total 0 x with h5 | h5
    · exact Or.inl (Complex.arg_ofReal_of_nonneg h5)
    · exact Or.inr (Complex.arg_ofReal_of_neg (lt_of_le_of_ne h5 fun h6 => hx0 (by rw [h6]; simp)))
  have h2e := h.e_lt
  -- the difference is a multiple of `2π` with absolute value less than `2π`
  have key : ∀ n : ℤ, |(n:ℝ) * (2 * Real.pi)| < 2 * Real.pi → (n:ℝ) * (2 * Real.pi) = 0 := by
    intro n hn
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hn
    have h5 : |(n:ℝ)| < 1 := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have h6 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 this
    rw [h6]; simp
  have c1 : ζ.arg * e < 2 * Real.pi := by nlinarith
  have c2 : (Real.pi - ζ.arg) * e < 2 * Real.pi := by nlinarith
  have c3 : 0 < ζ.arg * e := mul_pos a1 he
  have c4 : 0 < (Real.pi - ζ.arg) * e := mul_pos (by linarith) he
  rcases b0 with h5 | h5 <;> rw [h5] at h4
  · have := key n (by rw [abs_lt]; constructor <;> nlinarith)
    nlinarith
  · have := key n (by rw [abs_lt]; constructor <;> nlinarith)
    nlinarith

theorem notMem (h : SectorAt Q w l e ρ) : w ∉ Q := by
  have := h.axis_notMem (x := 0) (by simpa using h.rho_pos)
  rwa [Complex.ofReal_zero, sec_zero w l h.e_pos] at this

/-- a set that contains the images of all points near 0 contains the points of `Q` near `w` -/
theorem nhds_le (h : SectorAt Q w l e ρ) : 𝓝[Q] w ≤ map (sec w l e) (𝓝[{ζ : ℂ | 0 < ζ.im}] 0) := by
  intro S hS
  have hl : 0 < ‖l‖ := norm_pos_iff.2 h.l_ne
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 hS)
  set η := min r ρ with hη
  have hη0 : 0 < η := lt_min hr h.rho_pos
  have hpow : 0 < η ^ e := Real.rpow_pos_of_pos hη0 e
  refine Metric.mem_nhdsWithin_iff.2 ⟨‖l‖ * η ^ e, by positivity, ?_⟩
  rintro q ⟨hq, hqQ⟩
  have h1 : q ∈ sec w l e '' halfDisk ρ := by
    rw [h.image_eq]
    refine ⟨hqQ, ball_subset_ball ?_ hq⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη0.le (min_le_right _ _) h.e_pos.le) hl.le
  obtain ⟨ζ, hζ, rfl⟩ := h1
  rw [mem_ball, dist_eq_norm, norm_sec_sub] at hq
  have h2 : ‖ζ‖ < η := (Real.rpow_lt_rpow_iff (norm_nonneg _) hη0.le h.e_pos).1 (lt_of_mul_lt_mul_left hq hl.le)
  exact hsub ⟨by simpa using h2.trans_le (min_le_left _ _), hζ.2⟩

end SectorAt

/-! ### holomorphic bijections onto the disk -/

namespace DiskBij

variable {Q : Set ℂ} {f : ℂ → ℂ}

theorem isOpen_image (h : DiskBij Q f) {s : Set ℂ} (hs : s ⊆ Q) (ho : IsOpen s) : IsOpen (f '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han : AnalyticAt ℂ f z := h.diff.analyticAt (h.isOpen.mem_nhds (hs hz))
  refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun hc => ?_) (image_mem_map (ho.mem_nhds hz))
  have h1 : ∀ᶠ y in 𝓝[≠] z, f y = f z ∧ y ∈ Q :=
    (hc.and (h.isOpen.mem_nhds (hs hz))).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
  exact h4 (h.bij.injOn h3 (hs hz) h2)

theorem inv_mem (h : DiskBij Q f) {y : ℂ} (hy : y ∈ ball (0:ℂ) 1) : Function.invFunOn f Q y ∈ Q := h.bij.surjOn.mapsTo_invFunOn hy
theorem right_inv (h : DiskBij Q f) {y : ℂ} (hy : y ∈ ball (0:ℂ) 1) : f (Function.invFunOn f Q y) = y :=
  h.bij.surjOn.rightInvOn_invFunOn hy
theorem left_inv (h : DiskBij Q f) {z : ℂ} (hz : z ∈ Q) : Function.invFunOn f Q (f z) = z := h.bij.injOn.leftInvOn_invFunOn hz

theorem continuousOn_inv (h : DiskBij Q f) : ContinuousOn (Function.invFunOn f Q) (ball 0 1) := by
  rw [_root_.continuousOn_iff']
  intro t ht
  refine ⟨f '' (t ∩ Q), h.isOpen_image inter_subset_right (ht.inter h.isOpen), ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨h1, h.inv_mem h2⟩, h.right_inv h2⟩, h2⟩
  · rintro ⟨⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
    exact ⟨by show Function.invFunOn f Q (f z) ∈ t; rwa [h.left_inv h2], h3⟩

theorem isPreconnected (h : DiskBij Q f) : IsPreconnected Q := by
  have e : Q = Function.invFunOn f Q '' ball 0 1 := by
    ext z
    constructor
    · intro hz; exact ⟨f z, h.bij.mapsTo hz, h.left_inv hz⟩
    · rintro ⟨y, hy, rfl⟩; exact h.inv_mem hy
  rw [e]
  exact (convex_ball (0:ℂ) 1).isPreconnected.image _ h.continuousOn_inv

/-- the inverse is holomorphic, and the derivatives are not zero -/
theorem hasDerivAt_inv (h : DiskBij Q f) {y : ℂ} (hy : y ∈ ball (0:ℂ) 1) :
    deriv f (Function.invFunOn f Q y) ≠ 0 ∧ HasDerivAt (Function.invFunOn f Q) (deriv f (Function.invFunOn f Q y))⁻¹ y := by
  set g := Function.invFunOn f Q with hg
  have hgc : ∀ y ∈ ball (0:ℂ) 1, ContinuousAt g y := fun y hy => h.continuousOn_inv.continuousAt (isOpen_ball.mem_nhds hy)
  have hright : ∀ y ∈ ball (0:ℂ) 1, ∀ᶠ x in 𝓝 y, f (g x) = x := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx; exact h.right_inv hx
  have hfd : ∀ z ∈ Q, HasDerivAt f (deriv f z) z := fun z hz => (h.diff.differentiableAt (h.isOpen.mem_nhds hz)).hasDerivAt
  -- where the derivative of `f` is not zero
  have step1 : ∀ y ∈ ball (0:ℂ) 1, deriv f (g y) ≠ 0 → HasDerivAt g (deriv f (g y))⁻¹ y := fun y hy h0 =>
    (hfd _ (h.inv_mem hy)).of_local_left_inverse (hgc y hy) h0 (hright y hy)
  -- the zeros of the derivative are isolated
  have hz : g y ∈ Q := h.inv_mem hy
  have han : AnalyticAt ℂ (deriv f) (g y) := (h.diff.analyticAt (h.isOpen.mem_nhds hz)).deriv
  have hne : ∀ᶠ z in 𝓝[≠] (g y), deriv f z ≠ 0 := by
    refine han.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 => ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (h.isOpen.mem_nhds hz))
    have hconst : ∀ z ∈ ball (g y) r, f z = f (g y) := fun z hz' =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun x hx => (hfd x (hball x hx).2).differentiableAt.differentiableWithinAt) (fun x hx => (hball x hx).1) hz' (mem_ball_self hr)
    have h1 : ∀ᶠ z in 𝓝[≠] (g y), z ∈ ball (g y) r := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)
    obtain ⟨z, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact h3 (h.bij.injOn (hball z h2).2 hz (hconst z h2))
  -- removable singularity
  have hdiff : DifferentiableAt ℂ g y := by
    have h1 : ∀ᶠ x in 𝓝 y, x ≠ y → deriv f (g x) ≠ 0 := by
      filter_upwards [(hgc y hy).eventually (eventually_nhdsWithin_iff.1 hne), isOpen_ball.mem_nhds hy] with x h2 h3 h4
      refine h2 fun h5 => h4 ?_
      have := congrArg f h5
      rwa [h.right_inv h3, h.right_inv hy] at this
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (isOpen_ball.mem_nhds hy))
    have h2 : DifferentiableOn ℂ g (ball y r) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds y hr)).1 ⟨fun x hx => ?_, hgc y hy⟩
      exact (step1 x (hball x hx.1).2 ((hball x hx.1).1 hx.2)).differentiableAt.differentiableWithinAt
    exact h2.differentiableAt (ball_mem_nhds y hr)
  have h0 : deriv f (g y) ≠ 0 := by
    intro h0
    have h1 := (hfd (g y) hz).comp y hdiff.hasDerivAt
    have h2 : HasDerivAt (f ∘ g) 1 y := (hasDerivAt_id y).congr_of_eventuallyEq (hright y hy)
    have h3 := h1.unique h2
    rw [h0, zero_mul] at h3
    exact zero_ne_one h3
  exact ⟨h0, step1 y hy h0⟩

/-! ### the boundary charts -/

variable {w l : ℂ} {e ρ : ℝ}

/-- the boundary reflection theorem at a boundary point -/
theorem exists_chart (h : DiskBij Q f) (hs : SectorAt Q w l e ρ) :
    ∃ a G, 4 * a ≤ ρ ∧ BoundaryChart (fun ζ => f (sec w l e ζ)) G a := by
  apply exists_boundaryChart hs.rho_pos
  · intro ζ hζ
    have h1 : DifferentiableAt ℂ (sec w l e) ζ := by
      have h2 : DifferentiableAt ℂ (fun ζ : ℂ => ζ ^ (e : ℂ)) ζ :=
        differentiableAt_id.cpow_const (Or.inr hζ.2.ne')
      exact (h2.const_mul l).const_add w
    exact ((h.diff.differentiableAt (h.isOpen.mem_nhds (hs.mem hζ))).comp ζ h1).differentiableWithinAt
  · intro ζ hζ
    exact mem_ball_zero_iff.1 (h.bij.mapsTo (hs.mem hζ))
  · intro x hx
    have h1 := tendsto_norm_one h.isOpen h.isPreconnected h.diff h.bij (hs.axis_notMem hx)
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 := continuousOn_sec w l hs.e_pos (x : ℂ) (by simp)
      exact h2.tendsto.mono_left (nhdsWithin_mono _ fun ζ hζ => hζ.2.le)
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact hs.mem hζ

theorem tendsto_boundary {a : ℝ} {G : ℂ → ℂ} (hs : SectorAt Q w l e ρ) (hG : BoundaryChart (fun ζ => f (sec w l e ζ)) G a) :
    Tendsto f (𝓝[Q] w) (𝓝 (Complex.exp (Complex.I * G 0))) := by
  have hbox := (isOpen_box a).mem_nhds hG.zero_mem
  refine Tendsto.mono_left ?_ hs.nhds_le
  rw [tendsto_map'_iff]
  have h1 : ContinuousAt (fun ζ => Complex.exp (Complex.I * G ζ)) 0 :=
    (continuousAt_const.mul (hG.diff.differentiableAt hbox).continuousAt).cexp
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbox] with ζ h2 h3
  exact (hG.eq_exp ζ h3 h2).symm

end DiskBij

/-! ### the extension to the closure -/

/-- the extension of `f` to the closure, by limits -/
noncomputable def bext (Q : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ := extendFrom Q f

/-- the inverse of the extension, on the closed disk -/
noncomputable def binv (Q : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn (bext Q f) (closure Q)

theorem closure_cases {Q : Set ℂ} (hQ : IsOpen Q) {z : ℂ} (hz : z ∈ closure Q) : z ∈ Q ∨ z ∈ frontier Q := by
  by_cases h : z ∈ Q
  · exact Or.inl h
  · exact Or.inr ⟨hz, by rwa [hQ.interior_eq]⟩

/-- the inverse of a continuous bijection of a compact set is continuous -/
theorem continuousOn_invFunOn_of_compact {F : ℂ → ℂ} {K L : Set ℂ} (hK : IsCompact K) (hF : ContinuousOn F K) (hb : BijOn F K L) :
    ContinuousOn (Function.invFunOn F K) L := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨h1, hb.surjOn.mapsTo_invFunOn h2⟩, hb.surjOn.rightInvOn_invFunOn h2⟩, h2⟩
  · rintro ⟨⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
    exact ⟨by show Function.invFunOn F K (F z) ∈ t; rwa [hb.injOn.leftInvOn_invFunOn h2], h3⟩

namespace DiskBij

variable {Q : Set ℂ} {f : ℂ → ℂ} {w l : ℂ} {e ρ : ℝ}

theorem bext_eq (h : DiskBij Q f) {z : ℂ} (hz : z ∈ Q) : bext Q f z = f z :=
  extendFrom_eq (subset_closure hz) (h.diff.continuousOn z hz)

theorem bext_chart (hw : w ∈ frontier Q) (hs : SectorAt Q w l e ρ) {a : ℝ} {G : ℂ → ℂ}
    (hG : BoundaryChart (fun ζ => f (sec w l e ζ)) G a) : bext Q f w = Complex.exp (Complex.I * G 0) :=
  extendFrom_eq hw.1 (tendsto_boundary hs hG)

theorem bext_continuousOn (h : DiskBij Q f) (hD : SectorDomain Q) : ContinuousOn (bext Q f) (closure Q) := by
  refine continuousOn_extendFrom subset_rfl fun z hz => ?_
  rcases closure_cases hD.isOpen hz with h1 | h1
  · exact ⟨_, h.diff.continuousOn z h1⟩
  · obtain ⟨l, e, ρ, hs⟩ := hD.sector z h1
    obtain ⟨a, G, _, hG⟩ := h.exists_chart hs
    exact ⟨_, tendsto_boundary hs hG⟩

theorem norm_exp_I_mul_of_im {z : ℂ} (hz : z.im = 0) : ‖Complex.exp (Complex.I * z)‖ = 1 := by
  rw [Complex.norm_exp]; simp [hz]

/-- the boundary goes to the unit circle -/
theorem bext_norm (h : DiskBij Q f) (hD : SectorDomain Q) {z : ℂ} (hz : z ∈ frontier Q) : ‖bext Q f z‖ = 1 := by
  obtain ⟨l, e, ρ, hs⟩ := hD.sector z hz
  obtain ⟨a, G, _, hG⟩ := h.exists_chart hs
  rw [bext_chart hz hs hG, norm_exp_I_mul_of_im hG.im_zero]

/-- **the boundary map is injective** -/
theorem bext_injOn (h : DiskBij Q f) (hD : SectorDomain Q) : InjOn (bext Q f) (closure Q) := by
  have inner : ∀ z ∈ Q, ‖bext Q f z‖ < 1 := fun z hz => by
    rw [h.bext_eq hz]; exact mem_ball_zero_iff.1 (h.bij.mapsTo hz)
  intro z hz z' hz' heq
  rcases closure_cases hD.isOpen hz with h1 | h1 <;> rcases closure_cases hD.isOpen hz' with h2 | h2
  · rw [h.bext_eq h1, h.bext_eq h2] at heq
    exact h.bij.injOn h1 h2 heq
  · have := inner z h1
    rw [heq, h.bext_norm hD h2] at this
    exact absurd this (lt_irrefl _)
  · have := inner z' h2
    rw [← heq, h.bext_norm hD h1] at this
    exact absurd this (lt_irrefl _)
  · by_contra hne
    obtain ⟨l, e, ρ, hs⟩ := hD.sector z h1
    obtain ⟨l', e', ρ', hs'⟩ := hD.sector z' h2
    obtain ⟨a, G, haρ, hG⟩ := h.exists_chart hs
    obtain ⟨a', G', haρ', hG'⟩ := h.exists_chart hs'
    rw [bext_chart h1 hs hG, bext_chart h2 hs' hG'] at heq
    -- images of small half disks are far from each other
    set d := dist z z' / 2 with hd
    have hd0 : 0 < d := by have := dist_pos.2 hne; positivity
    have small : ∀ {w l : ℂ} {e : ℝ}, 0 < e → ∀ᶠ ζ in 𝓝 (0:ℂ), 0 < ζ.im → dist (sec w l e ζ) w < d := by
      intro w l e he
      have h3 := continuousOn_sec w l he 0 (by simp)
      have h4 := h3.tendsto.eventually (ball_mem_nhds _ hd0)
      rw [sec_zero w l he] at h4
      filter_upwards [eventually_nhdsWithin_iff.1 h4] with ζ h5 h6
      exact h5 h6.le
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 ((small (w := z) (l := l) hs.e_pos).and
      (small (w := z') (l := l') hs'.e_pos))
    obtain ⟨z₁, z₂, b1, b2, b3, b4, b5⟩ := hG.same_value hG' heq (ε := min r (min ρ ρ'))
      (lt_min hr (lt_min hs.rho_pos hs'.rho_pos))
    have m1 : z₁ ∈ halfDisk ρ := ⟨b1.trans_le ((min_le_right _ _).trans (min_le_left _ _)), b3⟩
    have m2 : z₂ ∈ halfDisk ρ' := ⟨b2.trans_le ((min_le_right _ _).trans (min_le_right _ _)), b4⟩
    have b6 : sec z l e z₁ = sec z' l' e' z₂ := h.bij.injOn (hs.mem m1) (hs'.mem m2) b5
    have c1 := (hr' z₁ (by simpa using b1.trans_le (min_le_left _ _))).1 b3
    have c2 := (hr' z₂ (by simpa using b2.trans_le (min_le_left _ _))).2 b4
    rw [b6] at c1
    have c3 := dist_triangle_left z z' (sec z' l' e' z₂)
    linarith

/-- **Boundary extension, the closures correspond**: the extension is a bijection from the closure of `Q` onto the closed disk -/
theorem bext_bijOn (h : DiskBij Q f) (hD : SectorDomain Q) : BijOn (bext Q f) (closure Q) (closedBall 0 1) := by
  have hK : IsCompact (closure Q) := hD.bounded.isCompact_closure
  refine ⟨fun z hz => ?_, h.bext_injOn hD, ?_⟩
  · rw [mem_closedBall_zero_iff]
    rcases closure_cases hD.isOpen hz with h1 | h1
    · rw [h.bext_eq h1]; exact (mem_ball_zero_iff.1 (h.bij.mapsTo h1)).le
    · exact (h.bext_norm hD h1).le
  · have h1 : IsClosed (bext Q f '' closure Q) := (hK.image_of_continuousOn (h.bext_continuousOn hD)).isClosed
    have h2 : ball (0:ℂ) 1 ⊆ bext Q f '' closure Q := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := h.bij.surjOn hy
      exact ⟨z, subset_closure hz, h.bext_eq hz⟩
    have h3 := closure_minimal h2 h1
    rwa [closure_ball (0:ℂ) one_ne_zero] at h3

theorem binv_continuousOn (h : DiskBij Q f) (hD : SectorDomain Q) : ContinuousOn (binv Q f) (closedBall 0 1) :=
  continuousOn_invFunOn_of_compact hD.bounded.isCompact_closure (h.bext_continuousOn hD) (h.bext_bijOn hD)

theorem binv_bext (h : DiskBij Q f) (hD : SectorDomain Q) {z : ℂ} (hz : z ∈ closure Q) : binv Q f (bext Q f z) = z :=
  (h.bext_injOn hD).leftInvOn_invFunOn hz

theorem bext_binv (h : DiskBij Q f) (hD : SectorDomain Q) {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) : bext Q f (binv Q f y) = y :=
  (h.bext_bijOn hD).surjOn.rightInvOn_invFunOn hy

theorem binv_mem (h : DiskBij Q f) (hD : SectorDomain Q) {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 1) : binv Q f y ∈ closure Q :=
  (h.bext_bijOn hD).surjOn.mapsTo_invFunOn hy

/-- **The boundary extension theorem**: the bijection `f` extends to a homeomorphism from the closure of `Q` onto the closed unit disk -/
theorem exists_homeomorph (h : DiskBij Q f) (hD : SectorDomain Q) :
    ∃ F : closure Q ≃ₜ closedBall (0:ℂ) 1, (∀ z : closure Q, (z : ℂ) ∈ Q → (F z : ℂ) = f z) ∧
      (∀ z : closure Q, (z : ℂ) ∈ frontier Q ↔ ‖(F z : ℂ)‖ = 1) ∧
      (∀ z : closure Q, (F z : ℂ) = bext Q f z) ∧ ∀ y : closedBall (0:ℂ) 1, (F.symm y : ℂ) = binv Q f y := by
  refine ⟨{ toFun := fun z => ⟨bext Q f z, (h.bext_bijOn hD).mapsTo z.2⟩
            invFun := fun y => ⟨binv Q f y, h.binv_mem hD y.2⟩
            left_inv := fun z => Subtype.ext (h.binv_bext hD z.2)
            right_inv := fun y => Subtype.ext (h.bext_binv hD y.2)
            continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 (h.bext_continuousOn hD)).subtype_mk _
            continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 (h.binv_continuousOn hD)).subtype_mk _ },
    fun z hz => h.bext_eq hz, fun z => ⟨fun hz => h.bext_norm hD hz, fun hz => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  refine (closure_cases hD.isOpen z.2).resolve_left fun h1 => ?_
  have h2 : ‖bext Q f z‖ = 1 := hz
  have h3 := mem_ball_zero_iff.1 (h.bij.mapsTo h1)
  rw [h.bext_eq h1] at h2
  linarith

/-- the inverse map inside the disk: a holomorphic bijection onto `Q` with derivative `≠ 0` -/
theorem binv_interior (h : DiskBij Q f) (hD : SectorDomain Q) : BijOn (binv Q f) (ball 0 1) Q ∧
    DifferentiableOn ℂ (binv Q f) (ball 0 1) ∧ ∀ y ∈ ball (0:ℂ) 1, deriv (binv Q f) y ≠ 0 := by
  have e : ∀ y ∈ ball (0:ℂ) 1, binv Q f y = Function.invFunOn f Q y := by
    intro y hy
    apply h.bext_injOn hD (h.binv_mem hD (ball_subset_closedBall hy)) (subset_closure (h.inv_mem hy))
    rw [h.bext_binv hD (ball_subset_closedBall hy), h.bext_eq (h.inv_mem hy), h.right_inv hy]
  have hd : ∀ y ∈ ball (0:ℂ) 1, HasDerivAt (binv Q f) (deriv f (Function.invFunOn f Q y))⁻¹ y := by
    intro y hy
    refine (h.hasDerivAt_inv hy).2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    exact e x hx
  refine ⟨⟨fun y hy => by rw [e y hy]; exact h.inv_mem hy, ?_, fun z hz => ⟨f z, h.bij.mapsTo hz, ?_⟩⟩,
    fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, fun y hy => ?_⟩
  · intro y hy y' hy' heq
    rw [← h.bext_binv hD (ball_subset_closedBall hy), heq, h.bext_binv hD (ball_subset_closedBall hy')]
  · rw [e _ (h.bij.mapsTo hz), h.left_inv hz]
  · rw [(hd y hy).deriv]; exact inv_ne_zero (h.hasDerivAt_inv hy).1

/-- the circle goes to the boundary -/
theorem binv_frontier (h : DiskBij Q f) (hD : SectorDomain Q) {y : ℂ} (hy : ‖y‖ = 1) : binv Q f y ∈ frontier Q := by
  have hy' : y ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff]; exact hy.le
  refine (closure_cases hD.isOpen (h.binv_mem hD hy')).resolve_left fun h1 => ?_
  have h2 := mem_ball_zero_iff.1 (h.bij.mapsTo h1)
  rw [← h.bext_eq h1, h.bext_binv hD hy'] at h2
  linarith

/-- the formula `f̄(w + l ζ^e) = e^{iG(ζ)}` holds on the closed half of the square -/
theorem bext_sec (h : DiskBij Q f) (hD : SectorDomain Q) (hs : SectorAt Q w l e ρ) {a : ℝ} {G : ℂ → ℂ} (ha : 4 * a ≤ ρ)
    (hG : BoundaryChart (fun ζ => f (sec w l e ζ)) G a) :
    ∀ ζ ∈ box a, 0 ≤ ζ.im → sec w l e ζ ∈ closure Q ∧ bext Q f (sec w l e ζ) = Complex.exp (Complex.I * G ζ) := by
  have hup : ∀ ζ ∈ upBox a, ζ ∈ box a ∧ sec w l e ζ ∈ Q := by
    intro ζ hζ
    refine ⟨⟨hζ.1, abs_lt.2 ⟨by linarith [hζ.2.1, hG.pos], hζ.2.2⟩⟩, hs.mem ?_⟩
    have h1 := upBox_subset a hζ
    exact ⟨h1.1.trans_le ha, h1.2⟩
  have hcl : box a ∩ {z | 0 ≤ z.im} ⊆ closure (upBox a) := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    rcases (show 0 ≤ z.im from h3).lt_or_eq with h4 | h4
    · exact subset_closure ⟨h1, h4, (le_abs_self _).trans_lt h2⟩
    · have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h4.symm)
      rw [e1]; exact mem_closure_upBox hG.pos h1
  have hsc : ContinuousOn (sec w l e) (box a ∩ {z | 0 ≤ z.im}) := (continuousOn_sec w l hs.e_pos).mono inter_subset_right
  have hsub : upBox a ⊆ box a ∩ {z | 0 ≤ z.im} := fun ζ hζ => ⟨(hup ζ hζ).1, hζ.2.1.le⟩
  have hmem : MapsTo (sec w l e) (box a ∩ {z | 0 ≤ z.im}) (closure Q) := fun ζ hζ =>
    ((hsc ζ hζ).mono hsub).mem_closure (hcl hζ) fun ξ hξ => (hup ξ hξ).2
  have heq : EqOn (fun ζ => bext Q f (sec w l e ζ)) (fun ζ => Complex.exp (Complex.I * G ζ)) (box a ∩ {z | 0 ≤ z.im}) := by
    refine EqOn.of_subset_closure (s := upBox a) (fun ζ hζ => ?_) ((h.bext_continuousOn hD).comp hsc hmem) ?_ hsub hcl
    · show bext Q f (sec w l e ζ) = _
      rw [h.bext_eq (hup ζ hζ).2]
      exact hG.eq_exp ζ (hup ζ hζ).1 hζ.2.1
    · exact (continuousOn_const.mul (hG.diff.continuousOn.mono inter_subset_left)).cexp
  exact fun ζ h1 h2 => ⟨hmem ⟨h1, h2⟩, heq ⟨h1, h2⟩⟩

end DiskBij

end RoundLean
