/-
Gluing of the quotients `G_k / f_k` of the strips to one entire function (first part of the proof of `Surface.kernel`).
-/
import RoundLean.FlatSurface.StripPoints
import RoundLean.FlatSurface.Interpolation
import RoundLean.ConformalMap.Reflection

open Set Filter Topology ComplexConjugate

namespace RoundLean.Surface

section glue

variable {m M : ℕ} {p : Param m M}

/-- every point of the closed upper half plane lies in a strip -/
theorem exists_strip (hp : IsParam p) {z : ℂ} (hz : 0 ≤ z.im) : ∃ k ≤ M, z ∈ stripT p k := by
  classical
  let P : ℕ → Prop := fun k => ∀ l : Fin M, (l : ℕ) < k → (p.2.1 l).im ≤ z.im
  have h0 : P (Nat.findGreatest P M) := Nat.findGreatest_spec (P := P) (Nat.zero_le M) fun l h => absurd h (Nat.not_lt_zero _)
  refine ⟨Nat.findGreatest P M, Nat.findGreatest_le M, hz, fun l => ⟨h0 l, fun h => ?_⟩⟩
  by_contra hcon
  push Not at hcon
  refine Nat.findGreatest_is_greatest (P := P) (n := M) (Nat.lt_succ_self _) (by have := l.2; omega) fun l' hl' => ?_
  exact (hp.a.monotone (Fin.le_def.2 (by omega))).trans hcon.le

/-- off the horizontal lines, in an open strip -/
theorem exists_open_strip (hp : IsParam p) {z : ℂ} (hz : 0 < z.im) (hl : ∀ l, z.im ≠ (p.2.1 l).im) : ∃ k ≤ M, z ∈ stripS p k := by
  obtain ⟨k, hk, h⟩ := exists_strip hp hz.le
  exact ⟨k, hk, hz, fun l => ⟨fun h' => lt_of_le_of_ne ((h.2 l).1 h') (hl l).symm, fun h' => lt_of_le_of_ne ((h.2 l).2 h') (hl l)⟩⟩

variable {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ}

/-- the hypotheses of the gluing: `G k` is a primitive of `f_k g` on the strip `k` that vanishes at the cone points of its boundary and
at the corners -/
structure Glue (p : Param m M) (g : ℂ → ℂ) (G : ℕ → ℂ → ℂ) : Prop where
  par : IsParam p
  prim : ∀ k ≤ M, Prim p k (fun z => fk p k z * g z) (G k)
  real : ∀ r : ℝ, (g r).im = 0
  low : ∀ l : Fin M, G l (p.2.1 l) = 0
  high : ∀ l : Fin M, G (l + 1) (p.2.1 l) = 0
  corner : ∀ j, G 0 (p.1 j) = 0
  nonempty : 0 < m

theorem Glue.line (h : Glue p g G) (l : Fin M) {z : ℂ} (hz : z.im = (p.2.1 l).im) (hn : ∀ i, z ≠ node i p) :
    G (l + 1) z / fk p (l + 1) z = G l z / fk p l z := by
  have h1 := h.prim l l.2.le
  have h2 := h.prim (l + 1) l.2
  rcases le_or_gt (p.2.1 l).re z.re with hr | hr
  · have e : p.2.1 l + ((z.re - (p.2.1 l).re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hz]
    have h3 := line_right h.par l h1 h2 (sub_nonneg.2 hr)
    rw [e, h.low, h.high, sub_zero, sub_zero] at h3
    rw [h3, fk_line_right l hz hr]
  · have e : p.2.1 l - (((p.2.1 l).re - z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hz]
    have h3 := line_left h.par l h1 h2 (sub_pos.2 hr)
    rw [e, h.low, h.high, sub_zero, sub_zero] at h3
    rw [h3, fk_line_left l hz hr, mul_div_mul_left _ _ zeta_ne]

theorem Glue.agree (h : Glue p g G) {z : ℂ} (hn : ∀ i, z ≠ node i p) {k k' : ℕ} (hk' : k' ≤ M) (hkk : k ≤ k')
    (hz : z ∈ stripT p k) (hz' : z ∈ stripT p k') : G k' z / fk p k' z = G k z / fk p k z := by
  rcases hkk.eq_or_lt with h1 | h1
  · rw [h1]
  · have him : ∀ l : Fin M, k ≤ l → (l : ℕ) < k' → z.im = (p.2.1 l).im := fun l a b => le_antisymm ((hz.2 l).2 a) ((hz'.2 l).1 b)
    have h2 : k' = k + 1 := by
      by_contra hne
      have a1 := him ⟨k, by omega⟩ le_rfl h1
      have a2 := him ⟨k + 1, by omega⟩ (Nat.le_succ k) (by show k + 1 < k'; omega)
      have a3 : (p.2.1 ⟨k, by omega⟩).im < (p.2.1 ⟨k + 1, by omega⟩).im := h.par.a (Fin.lt_def.2 (Nat.lt_succ_self k))
      linarith
    subst h2
    exact h.line ⟨k, by omega⟩ (him ⟨k, by omega⟩ le_rfl h1) hn

open Classical in
/-- the glued function on the closed upper half plane -/
noncomputable def glued (p : Param m M) (G : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ k ≤ M, z ∈ stripT p k then G h.choose z / fk p h.choose z else 0

theorem Glue.glued_eq (h : Glue p g G) {z : ℂ} (hn : ∀ i, z ≠ node i p) {k : ℕ} (hk : k ≤ M) (hz : z ∈ stripT p k) :
    glued p G z = G k z / fk p k z := by
  have h1 : ∃ k ≤ M, z ∈ stripT p k := ⟨k, hk, hz⟩
  rw [glued, dite_eq_left h1]
  rcases le_total k h1.choose with h2 | h2
  · exact h.agree hn h1.choose_spec.1 h2 hz h1.choose_spec.2
  · exact (h.agree hn hk h2 h1.choose_spec.2 hz).symm

theorem upper_eq (hp : IsParam p) : {z : ℂ | 0 ≤ z.im} = ⋃ k : Fin (M + 1), stripT p k := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨k, hk, h⟩ := exists_strip hp hz
    exact ⟨⟨k, by omega⟩, h⟩
  · rintro ⟨k, h⟩; exact h.1

/-- the complement of the nodes -/
def offNodes (p : Param m M) : Set ℂ := {z | ∀ i, z ≠ node i p}

theorem offNodes_isOpen (p : Param m M) : IsOpen (offNodes p) := by
  have e : offNodes p = ⋂ i, {z | z ≠ node i p} := by ext z; simp [offNodes]
  rw [e]; exact isOpen_iInter_of_finite fun i => isOpen_ne

theorem Glue.quot_cont (h : Glue p g G) {k : ℕ} (hk : k ≤ M) {z : ℂ} (hz : z ∈ stripT p k) (hn : z ∈ offNodes p) :
    ContinuousWithinAt (fun z => G k z / fk p k z) (stripT p k) z :=
  ((h.prim k hk).cont z hz).div (fk_continuousWithinAt h.par hz fun j => hn (.inl j)) (fk_ne_zero h.par hn)

theorem Glue.cont (h : Glue p g G) : ContinuousOn (glued p G) (offNodes p ∩ {z | 0 ≤ z.im}) := by
  rintro z ⟨hn, hz⟩
  refine ContinuousWithinAt.mono (t := {z | 0 ≤ z.im}) ?_ inter_subset_right
  rw [ContinuousWithinAt, upper_eq h.par, nhdsWithin_iUnion, tendsto_iSup]
  intro k
  by_cases hk : z ∈ stripT p k
  · have h1 : Tendsto (fun z => G k z / fk p k z) (𝓝[stripT p k] z) (𝓝 (G k z / fk p k z)) := h.quot_cont (Nat.lt_succ_iff.1 k.2) hk hn
    rw [← h.glued_eq hn (Nat.lt_succ_iff.1 k.2) hk] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((offNodes_isOpen p).mem_nhds hn)] with y hy hyn
    exact (h.glued_eq hyn (Nat.lt_succ_iff.1 k.2) hy).symm
  · have : 𝓝[stripT p k] z = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot, (stripT_isClosed p k).closure_eq]; exact hk
    rw [this]; exact tendsto_bot

theorem Glue.quot_hasDerivAt (h : Glue p g G) {k : ℕ} (hk : k ≤ M) {z : ℂ} (hz : z ∈ stripS p k) :
    HasDerivAt (fun z => G k z / fk p k z) (g z - logD p z * (G k z / fk p k z)) z := by
  have hn : fk p k z ≠ 0 := fk_ne_zero h.par fun i hi => strip_im_ne h.par hz i (by rw [hi, sub_self, Complex.zero_im])
  refine (((h.prim k hk).interior hz).fun_div (fk_hasDerivAt h.par hz) hn).congr_deriv ?_
  field_simp

theorem strip_offNodes (hp : IsParam p) {k : ℕ} {z : ℂ} (hz : z ∈ stripS p k) : z ∈ offNodes p := fun i hi =>
  strip_im_ne hp hz i (by rw [hi, sub_self, Complex.zero_im])

/-- continuous, and holomorphic off one horizontal line -/
theorem differentiableOn_of_off_line {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (b : ℝ) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ b → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  have hs : Continuous fun z : ℂ => z + b * Complex.I := by fun_prop
  have h1 := differentiableOn_of_off_real (hU.preimage hs) (f := fun z => f (z + b * Complex.I))
    (hc.comp hs.continuousOn fun z hz => hz) (fun z hz h0 => by
      have h2 := hd _ hz (by simpa using h0)
      exact h2.comp z (by fun_prop))
  intro z hz
  have h3 : z - b * Complex.I ∈ (fun z : ℂ => z + b * Complex.I) ⁻¹' U := by simpa using hz
  have h4 := (h1.differentiableAt ((hU.preimage hs).mem_nhds h3)).comp z (f := fun z => z - b * Complex.I) (by fun_prop)
  have e : (fun z => f (z + b * Complex.I)) ∘ (fun z => z - b * Complex.I) = f := by funext z; simp
  rw [e] at h4
  exact h4.differentiableWithinAt

theorem Glue.diff (h : Glue p g G) : DifferentiableOn ℂ (glued p G) (offNodes p ∩ {z | 0 < z.im}) := by
  rintro z ⟨hn, hz⟩
  set V : Set ℂ := (offNodes p ∩ {y | 0 < y.im}) ∩ ⋂ l : Fin M, ⋂ _ : (p.2.1 l).im ≠ z.im, {y : ℂ | y.im ≠ (p.2.1 l).im} with hV
  have hVo : IsOpen V := ((offNodes_isOpen p).inter (isOpen_lt continuous_const Complex.continuous_im)).inter
    (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => isOpen_ne_fun Complex.continuous_im continuous_const)
  have hzV : z ∈ V := ⟨⟨hn, hz⟩, by simp only [mem_iInter]; exact fun l hl => hl.symm⟩
  have h1 := differentiableOn_of_off_line hVo z.im (f := glued p G) (h.cont.mono fun y hy => ⟨hy.1.1, show (0 : ℝ) ≤ y.im from le_of_lt hy.1.2⟩) (by
    intro y hy hyz
    obtain ⟨k, hk, hyk⟩ := exists_open_strip h.par hy.1.2 (fun l hl => by
      have := hy.2
      simp only [mem_iInter] at this
      exact this l (fun h' => hyz (hl.trans h')) hl)
    refine (h.quot_hasDerivAt hk hyk).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [(stripS_isOpen p k).mem_nhds hyk] with x hx
    exact h.glued_eq (strip_offNodes h.par hx) hk (stripS_subset hx))
  exact (h1.differentiableAt (hVo.mem_nhds hzV)).differentiableWithinAt

/-- the quotient is real on the real axis -/
theorem Glue.isReal (h : Glue p g G) {z : ℂ} (hn : z ∈ offNodes p) (hz : z.im = 0) : (glued p G z).im = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, by apply Complex.ext <;> simp [hz]⟩
  have hr : ∀ j, r ≠ p.1 j := fun j hj => hn (.inl j) (by rw [hj]; rfl)
  rw [h.glued_eq hn (Nat.zero_le M) (real_mem h.par r)]
  -- the nearest corner
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun j => |p.1 j - r|) ⟨⟨0, h.nonempty⟩, Finset.mem_univ _⟩
  have hbet : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, |p.1 j + t * (r - p.1 j) - r| < |p.1 i - r| := by
    intro t ht i
    have e : p.1 j + t * (r - p.1 j) - r = (1 - t) * (p.1 j - r) := by ring
    rw [e, abs_mul, abs_of_pos (sub_pos.2 ht.2)]
    have h1 := hj i (Finset.mem_univ i)
    have h2 : 0 < |p.1 j - r| := abs_pos.2 (sub_ne_zero.2 (hr j).symm)
    nlinarith [ht.1]
  set n := (Finset.univ.filter fun i => r < p.1 i).card
  have hcard : ∀ t ∈ Ioo (0 : ℝ) 1, (Finset.univ.filter fun i => p.1 j + t * (r - p.1 j) < p.1 i) =
      Finset.univ.filter fun i => r < p.1 i := by
    intro t ht
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hbet t ht i
    constructor
    · intro h2
      by_contra h3
      push Not at h3
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
      linarith
    · intro h2
      by_contra h3
      push Not at h3
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
      linarith
  have hz1 : zeta⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero zeta_ne)
  have key := (h.prim 0 (Nat.zero_le M)).segment_im (real_mem h.par (p.1 j)) (real_mem h.par r) (fun t ht i hi => by
      have h1 := hbet t ht i
      have h2 : p.1 j + t * (r - p.1 j) = p.1 i := by exact_mod_cast hi
      rw [h2] at h1; exact lt_irrefl _ h1) (zeta⁻¹ ^ n)⁻¹ (fun t ht => by
      have e : ((p.1 j : ℝ) : ℂ) + t * ((r : ℂ) - p.1 j) = ((p.1 j + t * (r - p.1 j) : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      have hf := fk_real p h.par.c (p.1 j + t * (r - p.1 j))
      rw [hcard t ht] at hf
      have e2 : (zeta⁻¹ ^ n)⁻¹ * (fk p 0 ((p.1 j + t * (r - p.1 j) : ℝ) : ℂ) *
          g ((p.1 j + t * (r - p.1 j) : ℝ) : ℂ) * ((r : ℂ) - p.1 j)) =
          ((‖fk p 0 ((p.1 j + t * (r - p.1 j) : ℝ) : ℂ)‖ * (r - p.1 j) : ℝ) : ℂ) * g ((p.1 j + t * (r - p.1 j) : ℝ) : ℂ) := by
        have h4 := (inv_mul_eq_iff_eq_mul₀ hz1).2 hf
        rw [Complex.ofReal_mul, ← h4, Complex.ofReal_sub]
        ring
      rw [e2, Complex.im_ofReal_mul, h.real, mul_zero])
  rw [h.corner, sub_zero] at key
  have hfr : fk p 0 r = zeta⁻¹ ^ n * ((‖fk p 0 r‖ : ℝ) : ℂ) := fk_real p h.par.c r
  have e3 : G 0 r / fk p 0 r = ((‖fk p 0 r‖⁻¹ : ℝ) : ℂ) * ((zeta⁻¹ ^ n)⁻¹ * G 0 r) := by
    generalize ((‖fk p 0 r‖ : ℝ)) = N at hfr ⊢
    rw [hfr, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [e3, Complex.im_ofReal_mul, key, mul_zero]

/-- the behaviour at a node, from above -/
theorem Glue.node_lim (h : Glue p g G) (i : Fin m ⊕ Fin M ⊕ Fin M) :
    Tendsto (fun z => (z - node i p) * glued p G z) (𝓝[{z | 0 ≤ z.im} \ {node i p}] (node i p)) (𝓝 0) := by
  rw [upper_eq h.par, Set.iUnion_sdiff, nhdsWithin_iUnion, tendsto_iSup]
  intro k
  by_cases hk : node i p ∈ stripT p k
  · have h1 : Tendsto (fun z => (z - node i p) / fk p k z) (𝓝[stripT p k \ {node i p}] (node i p)) (𝓝 0) :=
      (node_small h.par i k).mono_left (nhdsWithin_mono _ fun z hz => hz.2)
    have h2 : Tendsto (G k) (𝓝[stripT p k \ {node i p}] (node i p)) (𝓝 (G k (node i p))) :=
      ((h.prim k (Nat.lt_succ_iff.1 k.2)).cont _ hk).mono_left (nhdsWithin_mono _ Set.sdiff_subset)
    have h3 := h1.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    have hoth : ∀ᶠ z in 𝓝 (node i p), ∀ i', i' ≠ i → z ≠ node i' p := by
      refine eventually_all.2 fun i' => ?_
      by_cases hi : i' = i
      · exact .of_forall fun z h => absurd hi h
      · filter_upwards [isOpen_ne.mem_nhds fun h' => hi (node_inj h.par h').symm] with z hz _ using hz
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoth] with z hz hz'
    have hzn : z ∈ offNodes p := fun i' => by
      by_cases hi : i' = i
      · rw [hi]; exact hz.2
      · exact hz' i' hi
    rw [h.glued_eq hzn (Nat.lt_succ_iff.1 k.2) hz.1]
    ring
  · have : 𝓝[stripT p k \ {node i p}] (node i p) = ⊥ := by
      rw [eq_bot_iff, ← (notMem_closure_iff_nhdsWithin_eq_bot (s := stripT p k)).1 (by rwa [(stripT_isClosed p k).closure_eq])]
      exact nhdsWithin_mono _ Set.sdiff_subset
    rw [this]; exact tendsto_bot

theorem conj_offNodes {z : ℂ} (hz : z ∈ offNodes p) : conj z ∈ offNodes p := by
  intro i hi
  refine hz (swp i) ?_
  rw [← conj_node, ← hi, Complex.conj_conj]

/-- **steps (1)–(4)**: the quotients `G_k / f_k` are the restrictions of one entire function, symmetric to the real axis -/
theorem Glue.exists_entire (h : Glue p g G) : ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ (∀ z ∈ offNodes p, U (conj z) = conj (U z)) ∧
    ∀ k ≤ M, ∀ z ∈ stripS p k, U z = G k z / fk p k z := by
  classical
  have hd := reflect_differentiableOn (offNodes_isOpen p) (fun z hz => conj_offNodes hz) h.cont h.diff fun z hz h0 => h.isReal hz h0
  set S : Finset ℂ := Finset.univ.image fun i => node i p with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = offNodes p := by
    ext z
    simp only [hS, Finset.coe_image, Finset.coe_univ, image_univ, mem_compl_iff, mem_range, not_exists, offNodes, mem_ofPred_eq]
    exact forall_congr' fun i => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  obtain ⟨U, hU, hUe⟩ := Surface.exists_entire S (reflect (glued p G)) (by rw [hSc]; exact hd) (by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hsplit : ({node i p}ᶜ : Set ℂ) = ({z : ℂ | 0 ≤ z.im} \ {node i p}) ∪ ({z : ℂ | z.im < 0} \ {node i p}) := by
      ext z
      simp only [mem_compl_iff, mem_singleton_iff, mem_union, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · intro hz; rcases le_or_gt 0 z.im with h1 | h1
        · exact .inl ⟨h1, hz⟩
        · exact .inr ⟨h1, hz⟩
      · rintro (h1 | h1) <;> exact h1.2
    rw [hsplit, nhdsWithin_union, tendsto_sup]
    constructor
    · refine (h.node_lim i).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [reflect_of_nonneg _ hz.1]
    · have h1 := h.node_lim (swp i)
      have h2 : Tendsto (fun z : ℂ => conj z) (𝓝[{z : ℂ | z.im < 0} \ {node i p}] (node i p))
          (𝓝[{z | 0 ≤ z.im} \ {node (swp i) p}] (node (swp i) p)) := by
        rw [← conj_node]
        refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_conj.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz
        refine ⟨?_, fun h' => hz.2 (Complex.conjCLE.injective h')⟩
        show 0 ≤ (conj z).im
        rw [Complex.conj_im]
        exact neg_nonneg.2 (le_of_lt hz.1)
      have h3 := (Complex.continuous_conj.tendsto _).comp (h1.comp h2)
      rw [map_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h4 : reflect (glued p G) z = conj (glued p G (conj z)) := ite_eq_right (not_le.2 hz.1)
      simp only [Function.comp_apply, h4, map_mul, map_sub, Complex.conj_conj, ← conj_node])
  have hUe' : ∀ z ∈ offNodes p, U z = reflect (glued p G) z := fun z hz => hUe z (by rw [← hSc] at hz; simpa using hz)
  refine ⟨U, hU, fun z hz => ?_, fun k hk z hz => ?_⟩
  · rw [hUe' z hz, hUe' _ (conj_offNodes hz)]
    exact reflect_conj fun h0 => h.isReal hz h0
  · have hn := strip_offNodes h.par hz
    rw [hUe' z hn, reflect_of_nonneg _ hz.1.le, h.glued_eq hn hk (stripS_subset hz)]

end glue

end RoundLean.Surface
