/-
The factors of the functions `f_k` on the strips: continuity on the closed strips, derivative in the open
strips, the jump by `ζ` across a horizontal line, the direction on the real axis, size near the nodes and at infinity.
(`f_k` is a branch of the sixth root of the sextic differential of the flat surface; it is defined in `FlatSurface/EdgeIntegrals.lean`.)
-/
import Mathlib.Order.CountableDenseLinearOrder
import RoundLean.FlatSurface.EdgeIntegrals
import RoundLean.Gadgets.Cone

open Set Filter Topology ComplexConjugate

namespace RoundLean.Surface

/-! ### strips -/

/-- the closed strip number `k`: `a_1, …, a_k` are not above, `a_{k+1}, …` are not below -/
def stripT {m M : ℕ} (p : Param m M) (k : ℕ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ ∀ l : Fin M, ((l : ℕ) < k → (p.2.1 l).im ≤ z.im) ∧ (k ≤ (l : ℕ) → z.im ≤ (p.2.1 l).im)}

/-- the open strip number `k` -/
def stripS {m M : ℕ} (p : Param m M) (k : ℕ) : Set ℂ :=
  {z | 0 < z.im ∧ ∀ l : Fin M, ((l : ℕ) < k → (p.2.1 l).im < z.im) ∧ (k ≤ (l : ℕ) → z.im < (p.2.1 l).im)}

variable {m M : ℕ} {p : Param m M} {k : ℕ}

theorem stripS_subset : stripS p k ⊆ stripT p k :=
  fun _ hz => ⟨hz.1.le, fun l => ⟨fun h => ((hz.2 l).1 h).le, fun h => ((hz.2 l).2 h).le⟩⟩

theorem stripS_isOpen (p : Param m M) (k : ℕ) : IsOpen (stripS p k) := by
  have e : stripS p k = {z : ℂ | 0 < z.im} ∩ ⋂ l : Fin M, ((⋂ _ : (l : ℕ) < k, {z : ℂ | (p.2.1 l).im < z.im}) ∩
      ⋂ _ : k ≤ (l : ℕ), {z : ℂ | z.im < (p.2.1 l).im}) := by
    ext z; simp [stripS]
  rw [e]
  refine (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_iInter_of_finite fun l => IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const Complex.continuous_im
  · exact isOpen_iInter_of_finite fun _ => isOpen_lt Complex.continuous_im continuous_const

/-- a proper convex combination of a point of the closed strip and a point of the open strip lies in the open strip -/
theorem strip_combo {z w : ℂ} (hz : z ∈ stripT p k) (hw : w ∈ stripS p k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    w + t * (z - w) ∈ stripS p k := by
  have e : (w + t * (z - w)).im = (1 - t) * w.im + t * z.im := by simp; ring
  have h2 : 0 < 1 - t := by linarith
  refine ⟨by rw [e]; have := mul_pos h2 hw.1; have := mul_nonneg h0 hz.1; linarith, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have a1 := mul_pos h2 (sub_pos.2 ((hw.2 l).1 h))
    have a2 := mul_nonneg h0 (sub_nonneg.2 ((hz.2 l).1 h))
    rw [e]; nlinarith
  · have a1 := mul_pos h2 (sub_pos.2 ((hw.2 l).2 h))
    have a2 := mul_nonneg h0 (sub_nonneg.2 ((hz.2 l).2 h))
    rw [e]; nlinarith

theorem stripT_convex (p : Param m M) (k : ℕ) : Convex ℝ (stripT p k) := by
  intro z hz w hw a b ha hb hab
  have e : (a • z + b • w).im = a * z.im + b * w.im := by simp
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨by rw [e]; have := mul_nonneg ha hz.1; have := mul_nonneg hb hw.1; linarith, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have a1 := mul_nonneg ha (sub_nonneg.2 ((hz.2 l).1 h))
    have a2 := mul_nonneg hb (sub_nonneg.2 ((hw.2 l).1 h))
    rw [e]; nlinarith
  · have a1 := mul_nonneg ha (sub_nonneg.2 ((hz.2 l).2 h))
    have a2 := mul_nonneg hb (sub_nonneg.2 ((hw.2 l).2 h))
    rw [e]; nlinarith

theorem stripS_convex (p : Param m M) (k : ℕ) : Convex ℝ (stripS p k) := by
  intro z hz w hw a b ha hb hab
  rcases hb.eq_or_lt with h | h
  · subst h
    have : a = 1 := by linarith
    subst this
    simpa using hz
  · have h2 := strip_combo (stripS_subset hw) hz hb (t := b)
    rcases (show b ≤ 1 by linarith).eq_or_lt with h1 | h1
    · have : a = 0 := by linarith
      subst this h1
      simpa using hw
    · have h3 := h2 h1
      have e : a • z + b • w = z + b * (w - z) := by
        have : a = 1 - b := by linarith
        subst this
        simp only [Complex.real_smul]; push_cast; ring
      rwa [e]

theorem stripS_nonempty (hp : IsParam p) (k : ℕ) : (stripS p k).Nonempty := by
  classical
  obtain ⟨y, h1, h2⟩ := Order.exists_between_finsets
    (insert 0 ((Finset.univ.filter fun l : Fin M => (l : ℕ) < k).image fun l => (p.2.1 l).im))
    ((Finset.univ.filter fun l : Fin M => k ≤ (l : ℕ)).image fun l => (p.2.1 l).im) (by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨l', hl', rfl⟩ := hy
      rcases hx with rfl | ⟨l, hl, rfl⟩
      · exact hp.pos l'
      · exact hp.a (Fin.lt_def.2 (lt_of_lt_of_le hl hl')))
  refine ⟨⟨0, y⟩, h1 0 (Finset.mem_insert_self _ _), fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact h1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using h)))
  · exact h2 _ (Finset.mem_image_of_mem _ (by simpa using h))

theorem stripT_subset_closure (hp : IsParam p) (k : ℕ) : stripT p k ⊆ closure (stripS p k) := by
  intro z hz
  obtain ⟨w, hw⟩ := stripS_nonempty hp k
  have hc : Tendsto (fun t : ℝ => w + t * (z - w)) (𝓝[<] 1) (𝓝 z) := by
    have : Continuous fun t : ℝ => w + t * (z - w) := by fun_prop
    have h := this.tendsto 1
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using strip_combo hz hw ht.1.le ht.2

theorem stripT_isClosed (p : Param m M) (k : ℕ) : IsClosed (stripT p k) := by
  have e : stripT p k = {z : ℂ | 0 ≤ z.im} ∩ ⋂ l : Fin M, ((⋂ _ : (l : ℕ) < k, {z : ℂ | (p.2.1 l).im ≤ z.im}) ∩
      ⋂ _ : k ≤ (l : ℕ), {z : ℂ | z.im ≤ (p.2.1 l).im}) := by
    ext z; simp [stripT]
  rw [e]
  refine (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_iInter fun l => IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun _ => isClosed_le continuous_const Complex.continuous_im
  · exact isClosed_iInter fun _ => isClosed_le Complex.continuous_im continuous_const

theorem closure_stripS (hp : IsParam p) (k : ℕ) : closure (stripS p k) = stripT p k :=
  (closure_minimal stripS_subset (stripT_isClosed p k)).antisymm (stripT_subset_closure hp k)

/-! ### nodes -/

theorem node_inl_im (p : Param m M) (j : Fin m) : (node (.inl j) p).im = 0 := by simp [node]

theorem node_inj (hp : IsParam p) : Function.Injective fun i => node i p := by
  have ha : Function.Injective fun l => p.2.1 l := fun l l' h => hp.a.injective (congrArg Complex.im h)
  rintro (j | l | l) (j' | l' | l') h
  · have h1 : ((p.1 j : ℝ) : ℂ) = p.1 j' := h
    exact congrArg _ (hp.x.injective (Complex.ofReal_injective h1))
  · have h1 := congrArg Complex.im h
    simp [node] at h1; exact absurd h1 (hp.pos l').ne
  · have h1 := congrArg Complex.im h
    simp [node] at h1; exact absurd h1 (hp.pos l').ne'
  · have h1 := congrArg Complex.im h
    simp [node] at h1; exact absurd h1 (hp.pos l).ne'
  · exact congrArg _ (congrArg _ (ha h))
  · have h1 := congrArg Complex.im h
    simp [node] at h1; linarith [hp.pos l, hp.pos l']
  · have h1 := congrArg Complex.im h
    simp [node] at h1; exact absurd h1 (hp.pos l).ne'
  · have h1 := congrArg Complex.im h
    simp [node] at h1; linarith [hp.pos l, hp.pos l']
  · exact congrArg _ (congrArg _ (ha (Complex.conjCLE.injective h)))

/-- a point of an open strip is not a node; more precisely, every factor of `f_k` is off the real axis there -/
theorem strip_im_ne (hp : IsParam p) {z : ℂ} (hz : z ∈ stripS p k) (i : Fin m ⊕ Fin M ⊕ Fin M) : (z - node i p).im ≠ 0 := by
  rcases i with j | l | l
  · simp only [node, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz.1.ne'
  · simp only [node, Complex.sub_im]
    rcases lt_or_ge (l : ℕ) k with h | h
    · exact (sub_pos.2 ((hz.2 l).1 h)).ne'
    · exact (sub_neg.2 ((hz.2 l).2 h)).ne
  · simp only [node, Complex.sub_im, Complex.conj_im]
    have h1 := hp.pos l
    have h2 : 0 < z.im := hz.1
    exact (by linarith : 0 < z.im - -(p.2.1 l).im).ne'

end RoundLean.Surface
