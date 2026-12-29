/-
The steps of `Assembly/Steps.lean` fit together: from them follows Theorem 1(ii) of the paper, with no further assumption (`upper_of`), and
with the lower bound the main statement (`main_of`).
-/
import RoundLean.Assembly.Steps

open Metric Set Filter Topology

namespace RoundLean.Assembly

/-! ### the square -/

theorem sq_zero (L : ℝ) : sq L 0 = ⟨-L, -L⟩ := by apply Complex.ext <;> simp [sq]
theorem sq_one (L : ℝ) : sq L 1 = ⟨L, -L⟩ := by apply Complex.ext <;> simp [sq]
theorem sq_two (L : ℝ) : sq L 2 = ⟨L, L⟩ := by apply Complex.ext <;> simp [sq, Complex.I_sq]
theorem sq_three (L : ℝ) : sq L 3 = ⟨-L, L⟩ := by apply Complex.ext <;> simp [sq, Complex.I_pow_three]
theorem sq_per (L : ℝ) (k : ℕ) : sq L (k + 4) = sq L k := by unfold sq; rw [pow_add, Complex.I_pow_four, mul_one]
theorem sq_mod (L : ℝ) (k : ℕ) : sq L (k % 4) = sq L k := Function.Periodic.map_mod_nat (f := sq L) (sq_per L) k
theorem sq_succ (L : ℝ) (k : ℕ) : sq L (k % 4 + 1) = sq L (k + 1) := by rw [← sq_mod L (k % 4 + 1), Nat.mod_add_mod, sq_mod]
theorem sq_four (L : ℝ) : sq L 4 = ⟨-L, -L⟩ := by rw [← sq_zero]; exact sq_per L 0

theorem sq_weak {L : ℝ} (hL : 0 < L) : WeakPoly 4 (sq L) := by
  refine ⟨by norm_num, sq_per L, fun i j => ?_, 0, 2, ?_⟩
  · rw [← sq_mod L i, ← sq_succ L i, ← sq_mod L j]
    have hi := Nat.mod_lt i (show 0 < 4 by norm_num)
    have hj := Nat.mod_lt j (show 0 < 4 by norm_num)
    generalize i % 4 = a at *
    generalize j % 4 = b at *
    interval_cases a <;> interval_cases b <;>
      simp only [zero_add, Nat.reduceAdd, sq_zero, sq_one, sq_two, sq_three, sq_four, cross] <;> nlinarith
  · simp only [zero_add, sq_zero, sq_one, sq_two, cross]; nlinarith

theorem sq_inj {L : ℝ} (hL : 0 < L) : InjOn (sq L) (Finset.range 4 : Set ℕ) := by
  intro i hi j hj h
  simp only [Finset.coe_range, mem_Iio] at hi hj
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  interval_cases i <;> interval_cases j <;> first | rfl | (simp only [sq_zero, sq_one, sq_two, sq_three] at h1 h2; exfalso; linarith)

theorem mem_hull_sq {L : ℝ} (hL : 0 < L) (z : ℂ) : z ∈ hull (sq L) ↔ (-L ≤ z.re ∧ z.re ≤ L) ∧ -L ≤ z.im ∧ z.im ≤ L := by
  rw [(sq_weak hL).hull_eq_halfplanes]
  · constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [zero_add, Nat.reduceAdd, sq_zero, sq_one, sq_two, sq_three, sq_four, cross] at h0 h1 h2 h3
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨⟨a, b⟩, c, d⟩ i
      rw [← sq_mod L i, ← sq_succ L i]
      have hi := Nat.mod_lt i (show 0 < 4 by norm_num)
      generalize i % 4 = a at *
      interval_cases a <;> simp only [zero_add, Nat.reduceAdd, sq_zero, sq_one, sq_two, sq_three, sq_four, cross] <;> nlinarith
  · intro k h
    rw [← sq_mod L k, ← sq_succ L k] at h
    have hi := Nat.mod_lt k (show 0 < 4 by norm_num)
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    generalize k % 4 = a at *
    interval_cases a <;> simp only [zero_add, Nat.reduceAdd, sq_zero, sq_one, sq_two, sq_three, sq_four] at h1 h2 <;> linarith

/-! ### a similarity takes partitions to partitions -/

theorem image_piece {P : Set ℂ} (h : IsConvexPiece P) {α : ℂ} (hα : α ≠ 0) (β : ℂ) : IsConvexPiece ((fun z => α * z + β) '' P) ∧
    interior ((fun z => α * z + β) '' P) = (fun z => α * z + β) '' interior P := by
  classical
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ α hα).trans (Homeomorph.addRight β)
  have he : (e : ℂ → ℂ) = fun z => α * z + β := by ext z; rfl
  have hi : interior ((fun z => α * z + β) '' P) = (fun z => α * z + β) '' interior P := by
    rw [← he]; exact (e.image_interior P).symm
  obtain ⟨⟨s, rfl⟩, hs⟩ := h
  refine ⟨⟨⟨s.image fun z => α * z + β, ?_⟩, ?_⟩, hi⟩
  · let A : ℂ →ᵃ[ℝ] ℂ := (LinearMap.mulLeft ℝ α).toAffineMap + AffineMap.const ℝ ℂ β
    have hA : (A : ℂ → ℂ) = fun z => α * z + β := by ext z; simp [A]
    rw [Finset.coe_image, ← hA, AffineMap.image_convexHull]
  · rw [hi]; exact hs.image _

theorem image_partition {ι : Type*} {P : ι → Set ℂ} {S : Set ℂ} (h : IsConvexPartition P S) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    IsConvexPartition (fun i => (fun z => α * z + β) '' P i) ((fun z => α * z + β) '' S) := by
  have hinj : Function.Injective fun z : ℂ => α * z + β := fun x y hxy => mul_left_cancel₀ hα (add_right_cancel hxy)
  refine ⟨fun i => (image_piece (h.piece i) hα β).1, fun i j hij => ?_, ?_⟩
  · show Disjoint (interior ((fun z => α * z + β) '' P i)) (interior ((fun z => α * z + β) '' P j))
    rw [(image_piece (h.piece i) hα β).2, (image_piece (h.piece j) hα β).2]
    exact (disjoint_image_iff hinj).2 (h.disj hij)
  · rw [← image_iUnion, h.cover]

theorem image_sq {L : ℝ} (hL : 0 < L) :
    (fun z : ℂ => ((1 / (2 * L) : ℝ) : ℂ) * z + ⟨1 / 2, 1 / 2⟩) '' hull (sq L) = unitSquare := by
  have hL2 : 2 * L ≠ 0 := by positivity
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨⟨a, b⟩, c, d⟩ := (mem_hull_sq hL z).1 hz
    have k : ∀ x : ℝ, -L ≤ x → x ≤ L → 0 ≤ 1 / (2 * L) * x + 1 / 2 ∧ 1 / (2 * L) * x + 1 / 2 ≤ 1 := by
      intro x h1 h2
      have e : 1 / (2 * L) * x + 1 / 2 = (x + L) / (2 * L) := by field_simp
      rw [e]
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e1 : (((1 / (2 * L) : ℝ) : ℂ) * z + ⟨1 / 2, 1 / 2⟩ : ℂ).re = 1 / (2 * L) * z.re + 1 / 2 := by
      rw [Complex.add_re, Complex.re_ofReal_mul]
    have e2 : (((1 / (2 * L) : ℝ) : ℂ) * z + ⟨1 / 2, 1 / 2⟩ : ℂ).im = 1 / (2 * L) * z.im + 1 / 2 := by
      rw [Complex.add_im, Complex.im_ofReal_mul]
    refine ⟨?_, ?_⟩
    · show _ ∈ Icc _ _; rw [e1]; exact k _ a b
    · show _ ∈ Icc _ _; rw [e2]; exact k _ c d
  · rintro ⟨⟨a, b⟩, c, d⟩
    refine ⟨⟨2 * L * w.re - L, 2 * L * w.im - L⟩, (mem_hull_sq hL _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · show -L ≤ 2 * L * w.re - L; nlinarith
    · show 2 * L * w.re - L ≤ L; nlinarith
    · show -L ≤ 2 * L * w.im - L; nlinarith
    · show 2 * L * w.im - L ≤ L; nlinarith
    · apply Complex.ext
      · show (((1 / (2 * L) : ℝ) : ℂ) * _ + _ : ℂ).re = _
        rw [Complex.add_re, Complex.re_ofReal_mul]; field_simp; ring
      · show (((1 / (2 * L) : ℝ) : ℂ) * _ + _ : ℂ).im = _
        rw [Complex.add_im, Complex.im_ofReal_mul]; field_simp; ring

/-! ### small things -/

theorem exists_pos_le {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ a ∈ S, 0 < f a) : ∃ r > 0, ∀ a ∈ S, r ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨r, hr, h⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine ⟨min r (f a), lt_min hr (hf a (Finset.mem_insert_self _ _)), fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h b hb)

variable {K : ℕ}

theorem BdryMap.lt {n : ℕ} {v : ℕ → ℂ} {f : ℂ → ℂ} {ξ : ℕ → ℝ} (h : BdryMap n v f ξ) {i j : ℕ} (hij : i < j) (hj : j < n) : ξ i < ξ j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.mono i hj
  | succ j hij ih => exact (ih (by omega)).trans (h.mono j hj)

theorem BdryMap.ne {n : ℕ} {v : ℕ → ℂ} {f : ℂ → ℂ} {ξ : ℕ → ℝ} (h : BdryMap n v f ξ) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    0 < |ξ i - ξ j| := by
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1
  · exact abs_pos.2 (sub_ne_zero.2 (h.lt h1 hj).ne)
  · exact abs_pos.2 (sub_ne_zero.2 (h.lt h1 hi).ne')

theorem HeadRing.s_lt_n {ε τ : ℝ} (H : HeadRing ε τ K) {j : ℕ} (hj : j < K + 7) : H.s j < H.n := by
  have h1 := H.s_per 0
  rw [zero_add, H.s_zero, zero_add] at h1
  rw [← h1]; exact H.s_mono hj

/-- a chart with the centre at a corner is a wedge -/
theorem exists_wedge_chart (h : ChartStmt) {p : Par K} (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) : ∃ c : LocalChart p, c.kind = .wedge i := by
  have hq : cay (p.1 i) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, norm_cay_real]
  obtain ⟨c, hc⟩ := h K p hp _ hq
  have h1 := c.near c.rad c.rad_pos le_rfl
  rw [hc] at h1
  obtain ⟨z, hz, h2⟩ := mem_of_mem_nhdsWithin hq h1
  exact ⟨c, (c.corner z hz i h2).2⟩

/-- the choice of `ϱ`, of the cone points, and of the moved surface -/
theorem exists_surface (hD : LatticeStmt) {ε τ : ℝ} (H : HeadRing ε τ K) {f : ℂ → ℂ} {ξ : ℕ → ℝ} (hB : BdryMap H.n H.v f ξ) :
    ∃ (ϱ : ℝ) (p : Par K) (δ : ℝ), Surface.IsParam p ∧ IsLattice δ p ∧ H.IotaOk ξ ϱ p := by
  classical
  have hs : ∀ i : Fin (K + 6 + 1), H.s i < H.n := fun i => H.s_lt_n i.2
  obtain ⟨r₁, hr₁, h1⟩ := exists_pos_le (Finset.univ.filter fun q : Fin (K + 6 + 1) × Fin (K + 6 + 1) => q.1 ≠ q.2)
    (fun q => |H.x₀ ξ q.1 - H.x₀ ξ q.2|) (by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact hB.ne (hs i) (hs j) fun h => hij (Fin.ext (H.s_mono.injective h)))
  obtain ⟨r₂, hr₂, h2⟩ := exists_pos_le ((Finset.range H.n ×ˢ (Finset.univ : Finset (Fin (K + 6 + 1)))).filter fun q => ∀ j, q.1 ≠ H.s j)
    (fun q => |ξ q.1 - H.x₀ ξ q.2|) (by
      rintro ⟨k, i⟩ hk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hk
      exact hB.ne hk.1 (hs i) (hk.2 i))
  set ϱ := min r₁ r₂ / 5 with hϱ
  have hϱ0 : 0 < ϱ := by have := lt_min hr₁ hr₂; positivity
  have hϱ1 : 5 * ϱ ≤ r₁ := by rw [hϱ]; linarith [min_le_left r₁ r₂]
  have hϱ2 : 5 * ϱ ≤ r₂ := by rw [hϱ]; linarith [min_le_right r₁ r₂]
  let p₀ : Par K := (H.x₀ ξ, fun l => ((4 * ϱ + 1 + (l : ℕ) : ℝ) : ℂ) * Complex.I, 1)
  have him : ∀ l, (p₀.2.1 l).im = 4 * ϱ + 1 + (l : ℕ) := by
    intro l; show (((4 * ϱ + 1 + (l : ℕ) : ℝ) : ℂ) * Complex.I).im = _
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hp₀ : Surface.IsParam p₀ := by
    refine ⟨fun i j hij => hB.lt (H.s_mono hij) (hs j), fun i j hij => ?_, fun l => ?_, one_pos⟩
    · show (p₀.2.1 i).im < (p₀.2.1 j).im
      rw [him, him]
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      linarith
    · rw [him]; positivity
  obtain ⟨p, δ, hp, hδ, hx, ha⟩ := hD K p₀ hp₀ (ϱ / 8000) (by positivity)
  refine ⟨ϱ, p, δ, hp, hδ, hϱ0, fun i j hij => ?_, fun k hk hks i => ?_, fun l i => ?_, hx⟩
  · exact hϱ1.trans (h1 (i, j) (by simpa using hij))
  · have := h2 (k, i) (by simpa using ⟨hk, hks⟩)
    simp only at this
    linarith
  · have e1 : (p.2.1 l - H.x₀ ξ i : ℂ).im = (p₀.2.1 l).im + (p.2.1 l - p₀.2.1 l).im := by simp
    have e2 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (ha l))).1
    have e3 := (le_abs_self _).trans (Complex.abs_im_le_norm (p.2.1 l - H.x₀ ξ i : ℂ))
    rw [e1, him] at e3
    have : (0:ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    linarith

/-! ### the sum of all edges -/

/-- the edges between neighbouring boundary pieces cancel -/
theorem stalks_cancel (m : ℕ) (hm : 0 < m) (b : ℕ → ℂ) (hb : b m = b 0) (q : ℕ → ℂ) :
    ∑ j ∈ Finset.range m, (edge (b (j + 1)) (q ((j + 1) % m)) + edge (q j) (b j)) = 0 := by
  have h : ∀ j ∈ Finset.range m, edge (b (j + 1)) (q ((j + 1) % m)) + edge (q j) (b j)
      = (fun j => edge (b j) (q (j % m))) (j + 1) - (fun j => edge (b j) (q (j % m))) j := by
    intro j hj
    simp only [Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
    rw [edge_swap (b j) (q j)]; abel
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_range_sub (fun j => edge (b j) (q (j % m))) m).trans ?_
  simp only [Nat.mod_self, Nat.zero_mod, hb, sub_self]

/-- **the statements of the steps give Theorem 1(ii)** -/
theorem upper_of (hA : HeadRingStmt) (hB : BdryMapStmt) (hD : LatticeStmt) (hC : ChartStmt) (hC2 : AtlasStmt) (hI : CellGoodStmt)
    (hM : MeshStmt) (hH : HeadsStmt) : UpperBound := by
  classical
  intro ε₀ hε₀
  set ε := min ε₀ (1 / 2000) with hε
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  have hε1 : ε < 1 / 1000 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K, ⟨H⟩⟩ := hA ε (1 / 2000) hε0 hε1 (by norm_num)
  obtain ⟨f, ξ, hf⟩ := hB H.n H.v H.star
  obtain ⟨ϱ, p, δ₀, hp, hδ₀, hι⟩ := exists_surface hD H hf
  obtain ⟨Λ, hΛ, hgood⟩ := hI ε (1 / 2000) K H f ξ ϱ p le_rfl hf hp hι
  choose r hr0 hr using hgood
  obtain ⟨A, hAr⟩ := hC2 K p hp r hr0
  obtain ⟨η, hη, δ₁, hδ₁, hheads⟩ := hH ε (1 / 2000) K H f ξ ϱ p Λ hε0 le_rfl hf hp hι hΛ (exists_wedge_chart hC hp)
  obtain ⟨q₀, hq₀⟩ := hM K p δ₀ hp hδ₀ A η hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (δ₀ / δ₁)
  set q := 2 * (q₀ + N₁) + 1 with hq
  have hqpos : (0:ℝ) < q := by rw [hq]; positivity
  set δ := δ₀ / q with hδ
  have hδ0 : 0 < δ := div_pos hδ₀.pos hqpos
  have hδ1 : δ < δ₁ := by
    rw [hδ, div_lt_iff₀ hqpos]
    rw [div_lt_iff₀ hδ₁] at hN₁
    have : (N₁:ℝ) ≤ q := by rw [hq]; push_cast; linarith [(Nat.cast_nonneg q₀ : (0:ℝ) ≤ q₀), (Nat.cast_nonneg N₁ : (0:ℝ) ≤ N₁)]
    nlinarith
  obtain ⟨F, N, th, bw, hbd, hF, hsum⟩ := hq₀ q ⟨q₀ + N₁, hq⟩ (by omega)
  set V := H.V f ξ ϱ p Λ δ with hV
  choose nn u hu1 hu2 hu3 using hheads δ N th bw hδ0 hδ1 hbd
  -- the cells of the mesh are good
  have hcell : ∀ L ∈ F, GoodCell (L.map V) := by
    intro L hL
    obtain ⟨i, y, T, hT, hy, hin, rfl⟩ := hF L hL
    exact hr (A.ch i) δ y T hT hδ0 hy fun z hz => (hin z hz).trans_le (hAr i)
  -- the tiling lemma
  let ι := {L // L ∈ F} ⊕ Fin (K + 7)
  let n : ι → ℕ := Sum.elim (fun L => (L.1.map V).length) fun j => nn j j.2
  let v : ι → ℕ → ℂ := Sum.elim (fun L => poly (L.1.map V)) fun j => u j j.2
  have hv : ∀ i, WeakPoly (n i) (v i) := by
    rintro (L | j)
    · exact (hcell L.1 L.2).1.convPoly.weak
    · exact hu1 j j.2
  have hasp : ∀ i, aspect (hull (v i)) < gammaStar + ε := by
    rintro (L | j)
    · obtain ⟨h1, h2⟩ := hcell L.1 L.2
      show aspect (hull (poly (L.1.map V))) < _
      rw [← cell_eq h1.pos]
      linarith [gammaStar_mem.1]
    · exact hu2 j j.2
  have hedges : ∑ i, bdry (n i) (v i) - bdry 4 (sq H.L) ∈ cutGroup := by
    have e1 : ∑ i, bdry (n i) (v i) = ∑ L ∈ F, bdry (L.map V).length (poly (L.map V)) + ∑ j : Fin (K + 7), bdry (nn j j.2) (u j j.2) := by
      rw [Fintype.sum_sum_type]
      congr 1
      exact Finset.sum_coe_sort F fun L => bdry (L.map V).length (poly (L.map V))
    have e2 : ∑ j : Fin (K + 7), bdry (nn j j.2) (u j j.2) = ∑ j ∈ Finset.range (K + 7),
        (edge (H.b j) (H.mid j) + edge (H.mid j) (H.b (j + 1)) + edge (H.b (j + 1)) (V (.inr ((j + 1) % (K + 7), .tip)))
          - ∑ k ∈ Finset.range (N j + 1), edge (V (bw j k)) (V (bw j (k + 1))) + edge (V (.inr (j, .tip))) (H.b j)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hu3 j j.2
    have e3 := stalks_cancel (K + 7) (by omega) H.b (by simpa using H.b_per 0) fun j => V (.inr (j, .tip))
    have e4 : ∑ i, bdry (n i) (v i) = ∑ j ∈ Finset.range (K + 7), (edge (H.b j) (H.mid j) + edge (H.mid j) (H.b (j + 1))) := by
      rw [e1, e2, hsum V]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at e3 ⊢
      have : ∀ a b c d e : ℂ × ℂ →₀ ℤ, d + e = 0 → a + (b + c + d - a + e) = b + c := by
        intro a b c d e h
        have : a + (b + c + d - a + e) = b + c + (d + e) := by abel
        rw [this, h, add_zero]
      exact this _ _ _ _ _ e3
    rw [e4]; exact H.base_sum
  have hpart := tiling_of_edges_cancel' n v hv (sq_weak H.L_pos) (sq_inj H.L_pos) hedges
  -- the unit square
  have hα : ((1 / (2 * H.L) : ℝ) : ℂ) ≠ 0 := by have := H.L_pos; exact_mod_cast (by positivity : (1 / (2 * H.L) : ℝ) ≠ 0)
  have hpart' := image_partition hpart hα ⟨1 / 2, 1 / 2⟩
  rw [image_sq H.L_pos] at hpart'
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => (fun z : ℂ => ((1 / (2 * H.L) : ℝ) : ℂ) * z + ⟨1 / 2, 1 / 2⟩) '' hull (v (e.symm i)), ⟨fun i => hpart'.piece _,
    fun i j hij => hpart'.disj fun h => hij (e.symm.injective h), ?_⟩, fun i => ?_⟩
  · rw [← hpart'.cover]
    exact e.symm.surjective.iUnion_comp fun i => (fun z : ℂ => ((1 / (2 * H.L) : ℝ) : ℂ) * z + ⟨1 / 2, 1 / 2⟩) '' hull (v i)
  · rw [(sim_affine hα).aspect]
    exact (hasp _).trans_le (by linarith [min_le_left ε₀ (1 / 2000)])

/-- Theorem 1(ii) and the lower bound together -/
theorem main_of (h : UpperBound) : MainStatement := by
  have key : ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P unitSquare ∧ ⨆ i, aspect (P i) < gammaStar + ε := by
    intro ε hε
    obtain ⟨n, P, h1, h2⟩ := h ε hε
    obtain ⟨i₀, -⟩ := lower_bound h1
    have : Nonempty (Fin n) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => aspect (P i))
    exact ⟨n, P, h1, by rw [← hi]; exact h2 i⟩
  refine ⟨fun n P hP => gammaStar_lt_iSup hP, key, le_antisymm ?_ bestRatio_mem.1⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, P, h1, h2⟩ := key ε hε
  refine lt_of_le_of_lt (csInf_le ⟨gammaStar, ?_⟩ ⟨n, P, h1, rfl⟩) h2
  rintro γ ⟨n, Q, hQ, rfl⟩
  exact (gammaStar_lt_iSup hQ).le

end RoundLean.Assembly
