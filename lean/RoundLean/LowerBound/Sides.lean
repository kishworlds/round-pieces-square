/-
Geometry of the pieces along the bottom side.  A base angle `θ` is recorded by its cotangent, i.e. by the slope `k` of a
supporting line `re p - a = k * im p`.
-/
import RoundLean.LowerBound.Inequalities
import RoundLean.Polygon.Radii

open Metric Set

namespace RoundLean

theorem disk_halfplane {P : Set ℂ} {c : ℂ} {r α β γ N : ℝ} (h : closedBall c r ⊆ P) (hr : 0 ≤ r)
    (hP : ∀ p ∈ P, α * p.re + β * p.im ≤ γ) (hN : 0 < N) (hN2 : N ^ 2 = α ^ 2 + β ^ 2) :
    α * c.re + β * c.im + r * N ≤ γ := by
  have hm : (⟨c.re + r * (α / N), c.im + r * (β / N)⟩ : ℂ) ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    apply le_of_sq _ hr
    rw [norm_sq_sub]
    simp only
    rw [add_sub_cancel_left, add_sub_cancel_left]
    apply le_of_eq
    field_simp
    rw [hN2]
  have h1 := hP _ (h hm)
  simp only at h1
  have e : α * (r * (α / N)) + β * (r * (β / N)) = r * N := by
    field_simp
    rw [hN2]
  linarith

theorem dist_sq_le {p o : ℂ} {R : ℝ} (h : p ∈ closedBall o R) :
    (p.re - o.re) ^ 2 + (p.im - o.im) ^ 2 ≤ R ^ 2 := by
  rw [← norm_sq_sub]
  rw [mem_closedBall, dist_eq_norm] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- the smallest enclosing circle and a largest inscribed disk -/
theorem IsConvexPiece.circles {P : Set ℂ} (h : IsConvexPiece P) :
    ∃ (c o : ℂ) (r R : ℝ), 0 < r ∧ closedBall c r ⊆ P ∧ P ⊆ closedBall o R ∧ dist c o + r < R ∧
      aspect P = R / r := by
  obtain ⟨c, hc⟩ := h.exists_inner
  obtain ⟨o, ho⟩ := h.exists_outer
  have hr := h.inRadius_pos
  refine ⟨c, o, inRadius P, outRadius P, hr, hc, ho, ?_, rfl⟩
  obtain ⟨⟨s, hs⟩, _⟩ := h
  exact no_touch (s := s) hr (by rw [hs]; exact hc) (by rw [hs]; exact ho)

/-- Lemmas "side piece" and "one angle" of the paper together: a piece above the bottom side whose left base angle has
cotangent `k ≥ cot θ*` and whose right supporting line has slope `l ≤ k` has aspect ratio above `γ*`. -/
theorem side_piece {P : Set ℂ} (h : IsConvexPiece P) {a w k l : ℝ} (hup : ∀ p ∈ P, 0 ≤ p.im)
    (ha : (⟨a, 0⟩ : ℂ) ∈ P) (hw : (⟨w, 0⟩ : ℂ) ∈ P) (hk : ∀ p ∈ P, k * p.im ≤ p.re - a)
    (hl : ∀ p ∈ P, p.re - w ≤ l * p.im) (hlk : l ≤ k) (hks : kStar ≤ k) : gammaStar < aspect P := by
  obtain ⟨c, o, r, R, hr, hc, ho, hnt, hasp⟩ := h.circles
  have hS : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS2 : √(1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hT : 0 < √(1 + l ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hT2 : √(1 + l ^ 2) ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
  generalize √(1 + k ^ 2) = S at hS hS2
  generalize √(1 + l ^ 2) = T at hT hT2
  have y1 := disk_halfplane (α := 0) (β := -1) (γ := 0) (N := 1) hc hr.le
    (fun p hp => by linarith [hup p hp]) one_pos (by norm_num)
  have x1 := disk_halfplane (α := -1) (β := k) (γ := -a) (N := S) hc hr.le
    (fun p hp => by linarith [hk p hp]) hS (by rw [hS2]; ring)
  have w1 := disk_halfplane (α := 1) (β := -l) (γ := w) (N := T) hc hr.le
    (fun p hp => by linarith [hl p hp]) hT (by rw [hT2]; ring)
  have d1 := dist_sq_le (ho ha)
  have d2 := dist_sq_le (ho hw)
  simp only at d1 d2
  have hdc : 0 ≤ dist c o := dist_nonneg
  have d3 : (c.re - o.re) ^ 2 + (c.im - o.im) ^ 2 < (R - r) ^ 2 := by
    rw [← norm_sq_sub, ← dist_eq_norm]
    exact pow_lt_pow_left₀ (by linarith) hdc two_ne_zero
  have d4 : (c.re - a) ^ 2 + c.im ^ 2 ≤ (2 * R - r) ^ 2 := by
    have h1 : dist c (⟨a, 0⟩ : ℂ) ≤ 2 * R - r := by
      have h2 := dist_triangle_right c (⟨a, 0⟩ : ℂ) o
      have h3 := ho ha
      rw [mem_closedBall] at h3
      linarith
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rw [dist_eq_norm, norm_sq_sub] at h2
    simpa using h2
  -- scale the inscribed disk to radius 1
  have scale : ∀ t : ℝ, ∃ u, t = r * u := fun t => ⟨t / r, by field_simp⟩
  obtain ⟨x, hx⟩ := scale (c.re - a)
  obtain ⟨y, hy⟩ := scale c.im
  obtain ⟨W, hW⟩ := scale (w - a)
  obtain ⟨ξ, hξ⟩ := scale (o.re - a)
  obtain ⟨q, hq⟩ := scale o.im
  obtain ⟨Q, hQ⟩ := scale R
  have hr2 : 0 < r ^ 2 := by positivity
  have hQe : aspect P = Q := by rw [hasp, hQ]; field_simp
  rw [hQe]
  have i1 : 1 ≤ y := by
    apply le_of_mul_le_mul_left _ hr; rw [← hy]; linarith
  have i2 : k * y + S ≤ x := by
    apply le_of_mul_le_mul_left _ hr
    rw [← hx, show r * (k * y + S) = k * (r * y) + r * S by ring, ← hy]; linarith
  have i3 : T - l * y ≤ W - x := by
    apply le_of_mul_le_mul_left _ hr
    rw [show r * (T - l * y) = r * T - l * (r * y) by ring, show r * (W - x) = r * W - r * x by ring,
      ← hy, ← hx, ← hW]; linarith
  have i4 : 1 ≤ Q := by
    apply le_of_mul_le_mul_left _ hr; rw [← hQ]; linarith
  rcases le_or_gt k 0.205 with hk1 | hk1
  · have j1 : ξ ^ 2 + q ^ 2 ≤ Q ^ 2 := by
      apply le_of_mul_le_mul_left _ hr2
      rw [show r ^ 2 * (ξ ^ 2 + q ^ 2) = (r * ξ) ^ 2 + (r * q) ^ 2 by ring,
        show r ^ 2 * Q ^ 2 = (r * Q) ^ 2 by ring, ← hξ, ← hq, ← hQ]
      linarith
    have j2 : (W - ξ) ^ 2 + q ^ 2 ≤ Q ^ 2 := by
      apply le_of_mul_le_mul_left _ hr2
      rw [show r ^ 2 * ((W - ξ) ^ 2 + q ^ 2) = (r * W - r * ξ) ^ 2 + (r * q) ^ 2 by ring,
        show r ^ 2 * Q ^ 2 = (r * Q) ^ 2 by ring, ← hW, ← hξ, ← hq, ← hQ]
      linarith
    have j3 : (x - ξ) ^ 2 + (y - q) ^ 2 < (Q - 1) ^ 2 := by
      apply lt_of_mul_lt_mul_left _ hr2.le
      rw [show r ^ 2 * ((x - ξ) ^ 2 + (y - q) ^ 2) = (r * x - r * ξ) ^ 2 + (r * y - r * q) ^ 2 by ring,
        show r ^ 2 * (Q - 1) ^ 2 = (r * Q - r) ^ 2 by ring, ← hx, ← hξ, ← hy, ← hq, ← hQ]
      linarith
    have := side_core (kStar_nonneg.trans hks) hk1 hS hS2 hT hT2 hlk i1 i2 i3 i4 j1 j2 j3
    rw [gammaStar_eq]
    have h9 := pow_le_pow_left₀ kStar_nonneg hks 2
    linarith
  · have j4 : √(x ^ 2 + y ^ 2) + 1 ≤ 2 * Q := by
      have : √(x ^ 2 + y ^ 2) ≤ 2 * Q - 1 := by
        apply Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        apply le_of_mul_le_mul_left _ hr2
        rw [show r ^ 2 * (x ^ 2 + y ^ 2) = (r * x) ^ 2 + (r * y) ^ 2 by ring,
          show r ^ 2 * (2 * Q - 1) ^ 2 = (2 * (r * Q) - r) ^ 2 by ring, ← hx, ← hy, ← hQ]
        exact d4
      linarith
    exact gammaStar_mem.2.trans (angle_core hk1.le hS hS2 i1 i2 j4)

/-- Lemma "corner piece" of the paper. -/
theorem corner_piece {P : Set ℂ} (h : IsConvexPiece P) {β β' l l' : ℝ} (hup : ∀ p ∈ P, 0 ≤ p.im)
    (hri : ∀ p ∈ P, 0 ≤ p.re) (hb : (⟨β, 0⟩ : ℂ) ∈ P) (hb' : (⟨0, β'⟩ : ℂ) ∈ P)
    (hl : ∀ p ∈ P, p.re - β ≤ l * p.im) (hl' : ∀ p ∈ P, p.im - β' ≤ l' * p.re)
    (h1 : l < kStar) (h2 : l' < kStar) : gammaStar < aspect P := by
  obtain ⟨c, o, r, R, hr, hc, ho, hnt, hasp⟩ := h.circles
  have hT : 0 < √(1 + l ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hT2 : √(1 + l ^ 2) ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
  have hT' : 0 < √(1 + l' ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hT2' : √(1 + l' ^ 2) ^ 2 = 1 + l' ^ 2 := Real.sq_sqrt (by positivity)
  generalize √(1 + l ^ 2) = T at hT hT2
  generalize √(1 + l' ^ 2) = T' at hT' hT2'
  have y1 := disk_halfplane (α := 0) (β := -1) (γ := 0) (N := 1) hc hr.le
    (fun p hp => by linarith [hup p hp]) one_pos (by norm_num)
  have x1 := disk_halfplane (α := -1) (β := 0) (γ := 0) (N := 1) hc hr.le
    (fun p hp => by linarith [hri p hp]) one_pos (by norm_num)
  have w1 := disk_halfplane (α := 1) (β := -l) (γ := β) (N := T) hc hr.le
    (fun p hp => by linarith [hl p hp]) hT (by rw [hT2]; ring)
  have w2 := disk_halfplane (α := -l') (β := 1) (γ := β') (N := T') hc hr.le
    (fun p hp => by linarith [hl' p hp]) hT' (by rw [hT2']; ring)
  have hdc : 0 ≤ dist c o := dist_nonneg
  have d1 : β ^ 2 + β' ^ 2 ≤ (2 * R) ^ 2 := by
    have h1 : dist (⟨β, 0⟩ : ℂ) (⟨0, β'⟩ : ℂ) ≤ 2 * R := by
      have h2 := dist_triangle_right (⟨β, 0⟩ : ℂ) (⟨0, β'⟩ : ℂ) o
      have h3 := ho hb
      have h4 := ho hb'
      rw [mem_closedBall] at h3 h4
      linarith
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rw [dist_eq_norm, norm_sq_sub] at h2
    simpa using h2
  have scale : ∀ t : ℝ, ∃ u, t = r * u := fun t => ⟨t / r, by field_simp⟩
  obtain ⟨x, hx⟩ := scale c.re
  obtain ⟨y, hy⟩ := scale c.im
  obtain ⟨B, hB⟩ := scale β
  obtain ⟨B', hB'⟩ := scale β'
  obtain ⟨Q, hQ⟩ := scale R
  have hr2 : 0 < r ^ 2 := by positivity
  have hQe : aspect P = Q := by rw [hasp, hQ]; field_simp
  rw [hQe]
  apply corner_core (x := x) (y := y) (β := B) (β' := B') hT hT2 h1 hT' hT2' h2
  · apply le_of_mul_le_mul_left _ hr; rw [← hx]; linarith
  · apply le_of_mul_le_mul_left _ hr; rw [← hy]; linarith
  · apply le_of_mul_le_mul_left _ hr
    rw [show r * (T - l * y) = r * T - l * (r * y) by ring, show r * (B - x) = r * B - r * x by ring,
      ← hy, ← hx, ← hB]; linarith
  · apply le_of_mul_le_mul_left _ hr
    rw [show r * (T' - l' * x) = r * T' - l' * (r * x) by ring, show r * (B' - y) = r * B' - r * y by ring,
      ← hy, ← hx, ← hB']; linarith
  · apply le_of_mul_le_mul_left _ hr; rw [← hQ]; linarith
  · apply le_of_mul_le_mul_left _ hr2
    rw [show r ^ 2 * (B ^ 2 + B' ^ 2) = (r * B) ^ 2 + (r * B') ^ 2 by ring,
      show r ^ 2 * (2 * Q) ^ 2 = (2 * (r * Q)) ^ 2 by ring, ← hB, ← hB', ← hQ]
    exact d1

/-! ### supporting lines at the ends of the bottom side of a piece -/

theorem IsConvexPiece.exists_im_pos {P : Set ℂ} (h : IsConvexPiece P) (hup : ∀ p ∈ P, 0 ≤ p.im) :
    ∃ p ∈ P, 0 < p.im := by
  obtain ⟨x, hx⟩ := h.2
  obtain ⟨ε, hε, _, h2⟩ := interior_step hx
  refine ⟨_, h2, ?_⟩
  have := hup x (interior_subset hx)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
  linarith

/-- the extreme slope at the point `a` of the bottom line; `σ = 1` for the left end, `σ = -1` for the right end -/
theorem IsConvexPiece.exists_end_slope {P : Set ℂ} (h : IsConvexPiece P) (hup : ∀ p ∈ P, 0 ≤ p.im) (σ a : ℝ)
    (ha : ∀ p ∈ P, p.im = 0 → 0 ≤ σ * (p.re - a)) :
    ∃ (k : ℝ) (v : ℂ), v ∈ P ∧ 0 < v.im ∧ σ * (v.re - a) = k * v.im ∧ ∀ p ∈ P, k * p.im ≤ σ * (p.re - a) := by
  obtain ⟨p₀, hp₀, hp₀'⟩ := h.exists_im_pos hup
  obtain ⟨⟨s, rfl⟩, _⟩ := h
  have hne : (s.filter fun v => 0 < v.im).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have h1 : convexHull ℝ (s : Set ℂ) ⊆ {z | z.im ≤ 0} :=
      convexHull_min (fun v hv => by simpa using hcon hv) (convex_halfSpace_im_le 0)
    have h2 := h1 hp₀
    simp only [mem_ofPred_eq] at h2
    linarith
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun v : ℂ => σ * (v.re - a) / v.im) hne
  rw [Finset.mem_filter] at hv
  refine ⟨σ * (v.re - a) / v.im, v, subset_convexHull ℝ _ hv.1, hv.2, by field_simp [hv.2.ne'], ?_⟩
  generalize σ * (v.re - a) / v.im = k at hmin
  have hconv : Convex ℝ {p : ℂ | k * p.im ≤ σ * (p.re - a)} := by
    intro p hp q hq α β hα hβ hαβ
    simp only [mem_ofPred_eq] at *
    obtain rfl : β = 1 - α := by linarith
    have e3 : (α • p + (1 - α) • q).re = α * p.re + (1 - α) * q.re := by simp
    have e4 : (α • p + (1 - α) • q).im = α * p.im + (1 - α) * q.im := by simp
    rw [e3, e4]
    linarith [mul_le_mul_of_nonneg_left hp hα, mul_le_mul_of_nonneg_left hq hβ]
  have hall : convexHull ℝ (s : Set ℂ) ⊆ {p : ℂ | k * p.im ≤ σ * (p.re - a)} := by
    refine convexHull_min (fun p hp => ?_) hconv
    have hpP := subset_convexHull ℝ _ hp
    simp only [mem_ofPred_eq]
    rcases (hup p hpP).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact ha p hpP h0.symm
    · have := hmin p (Finset.mem_filter.2 ⟨hp, h0⟩)
      rwa [le_div_iff₀ h0] at this
  exact fun p hp => hall hp

/-! ### two pieces with disjoint interiors -/

theorem IsConvexPiece.closure_interior {P : Set ℂ} (h : IsConvexPiece P) : P ⊆ closure (interior P) := by
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.2]
  exact subset_closure

theorem separate {P Q : Set ℂ} (hP : IsConvexPiece P) (hQ : IsConvexPiece Q)
    (hd : Disjoint (interior P) (interior Q)) :
    ∃ α β γ : ℝ, ¬ (α = 0 ∧ β = 0) ∧ (∀ p ∈ P, α * p.re + β * p.im ≤ γ) ∧ (∀ q ∈ Q, γ ≤ α * q.re + β * q.im) := by
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_open_open hP.convex.interior isOpen_interior hQ.convex.interior
    isOpen_interior hd
  have hf : ∀ z : ℂ, f z = f 1 * z.re + f Complex.I * z.im := by
    intro z
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨f 1, f Complex.I, u, ?_, ?_, ?_⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨p, hp⟩ := hP.2
    obtain ⟨q, hq⟩ := hQ.2
    have a1 := h1 p hp
    have a2 := h2 q hq
    rw [hf, h3, h4] at a1 a2
    linarith
  · intro p hp
    rw [← hf]
    have h3 : closure (interior P) ⊆ f ⁻¹' Iic u :=
      closure_minimal (fun x hx => (h1 x hx).le) (isClosed_Iic.preimage f.continuous)
    exact h3 (hP.closure_interior hp)
  · intro q hq
    rw [← hf]
    have h3 : closure (interior Q) ⊆ f ⁻¹' Ici u :=
      closure_minimal (fun x hx => (h2 x hx).le) (isClosed_Ici.preimage f.continuous)
    exact h3 (hQ.closure_interior hq)

/-- two different pieces do not share a segment of the bottom line -/
theorem no_overlap {P Q : Set ℂ} (hP : IsConvexPiece P) (hQ : IsConvexPiece Q)
    (hd : Disjoint (interior P) (interior Q)) (uP : ∀ p ∈ P, 0 ≤ p.im) (uQ : ∀ p ∈ Q, 0 ≤ p.im)
    {x₁ x₂ y₁ y₂ : ℝ} (h1 : (⟨x₁, 0⟩ : ℂ) ∈ P) (h2 : (⟨x₂, 0⟩ : ℂ) ∈ P) (h3 : (⟨y₁, 0⟩ : ℂ) ∈ Q)
    (h4 : (⟨y₂, 0⟩ : ℂ) ∈ Q) (h12 : x₁ < y₂) (h34 : y₁ < x₂) : False := by
  obtain ⟨α, β, γ, hne, sP, sQ⟩ := separate hP hQ hd
  have a1 := sP _ h1
  have a2 := sP _ h2
  have a3 := sQ _ h3
  have a4 := sQ _ h4
  simp only [mul_zero, add_zero] at a1 a2 a3 a4
  rcases lt_trichotomy α 0 with h | h | h
  · nlinarith
  · obtain ⟨v, hv, hv'⟩ := hP.exists_im_pos uP
    obtain ⟨v', hv2, hv2'⟩ := hQ.exists_im_pos uQ
    have b1 := sP _ hv
    have b2 := sQ _ hv2
    rw [h, zero_mul] at a1 a3
    rw [h, zero_mul, zero_add] at b1 b2
    apply hne ⟨h, le_antisymm ?_ ?_⟩
    · by_contra h9; nlinarith [not_le.1 h9]
    · by_contra h9; nlinarith [not_le.1 h9]
  · nlinarith

/-- at a common point `w` of the bottom line the angles of the left piece `P` and the right piece `Q` add up to at
most `π`: the slope of the right end of `P` is at most the slope of the left end of `Q` -/
theorem slope_le {P Q : Set ℂ} (hP : IsConvexPiece P) (hQ : IsConvexPiece Q)
    (hd : Disjoint (interior P) (interior Q)) {a w b l k : ℝ} {v v' : ℂ}
    (h1 : (⟨a, 0⟩ : ℂ) ∈ P) (haw : a < w) (h2 : (⟨w, 0⟩ : ℂ) ∈ P) (h3 : (⟨w, 0⟩ : ℂ) ∈ Q)
    (h4 : (⟨b, 0⟩ : ℂ) ∈ Q) (_hwb : w < b) (hv : v ∈ P) (hv0 : 0 < v.im) (hvl : v.re - w = l * v.im)
    (hv' : v' ∈ Q) (hv0' : 0 < v'.im) (hvk : v'.re - w = k * v'.im) : l ≤ k := by
  obtain ⟨α, β, γ, hne, sP, sQ⟩ := separate hP hQ hd
  have a1 := sP _ h1
  have a2 := sP _ h2
  have a3 := sQ _ h3
  have a4 := sQ _ h4
  have b1 := sP _ hv
  have b2 := sQ _ hv'
  simp only [mul_zero, add_zero] at a1 a2 a3 a4
  have hγ : γ = α * w := le_antisymm a3 a2
  have hα : 0 ≤ α := by
    by_contra h; nlinarith [not_le.1 h]
  have c1 : α * l + β ≤ 0 := by
    apply le_of_mul_le_mul_right _ hv0
    rw [show v.re = w + l * v.im by linarith] at b1
    linarith
  have c2 : 0 ≤ α * k + β := by
    apply le_of_mul_le_mul_right _ hv0'
    rw [show v'.re = w + k * v'.im by linarith] at b2
    linarith
  rcases hα.eq_or_lt with h | h
  · rw [← h] at c1 c2
    exact absurd ⟨h.symm, by linarith⟩ hne
  · by_contra h9; nlinarith [not_le.1 h9]

/-- two pieces that share the lower left corner of the square: the product of the cotangents is at least 1 -/
theorem corner_slopes {P Q : Set ℂ} (hP : IsConvexPiece P) (hQ : IsConvexPiece Q)
    (hd : Disjoint (interior P) (interior Q)) {a b k k' : ℝ} {v v' : ℂ}
    (h0 : (⟨0, 0⟩ : ℂ) ∈ P) (h1 : (⟨a, 0⟩ : ℂ) ∈ P) (ha : 0 < a) (h0' : (⟨0, 0⟩ : ℂ) ∈ Q)
    (h2 : (⟨0, b⟩ : ℂ) ∈ Q) (hb : 0 < b) (hv : v ∈ P) (hv0 : 0 < v.im) (hvk : v.re = k * v.im)
    (hv' : v' ∈ Q) (hv0' : 0 < v'.re) (hvk' : v'.im = k' * v'.re) (hk : 0 ≤ k) (_hk' : 0 ≤ k') :
    1 ≤ k ∨ 1 ≤ k' := by
  obtain ⟨α, β, γ, hne, sP, sQ⟩ := separate hP hQ hd
  have a1 := sP _ h0
  have a2 := sP _ h1
  have a3 := sQ _ h0'
  have a4 := sQ _ h2
  have b1 := sP _ hv
  have b2 := sQ _ hv'
  simp only [mul_zero, add_zero, zero_add] at a1 a2 a3 a4
  have hγ : γ = 0 := le_antisymm a3 a1
  rw [hγ] at a2 a4 b1 b2
  have hα : α ≤ 0 := by
    by_contra h; nlinarith [not_le.1 h]
  have hβ : 0 ≤ β := by
    by_contra h; nlinarith [not_le.1 h]
  have c1 : α * k + β ≤ 0 := by
    apply le_of_mul_le_mul_right _ hv0
    rw [hvk] at b1
    linarith
  have c2 : 0 ≤ α + β * k' := by
    apply le_of_mul_le_mul_right _ hv0'
    rw [hvk'] at b2
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨g1, g2⟩ := hcon
  -- `β ≤ -α k` and `-α ≤ β k'` with `k, k' < 1` force `α = β = 0`
  have e1 : β ≤ -α := by nlinarith
  have e2 : -α ≤ β := by nlinarith
  have e3 : -α = β := le_antisymm e2 e1
  rcases hβ.eq_or_lt with h | h
  · exact hne ⟨by linarith, h.symm⟩
  · nlinarith

end RoundLean
