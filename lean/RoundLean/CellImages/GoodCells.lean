/-
Each chart has a radius inside which the images of all cells are strictly convex with ratio less than `1.2886`, for all mesh sizes `δ` and
all shifts (`CellGoodStmt` in `Assembly/Steps.lean`; the proposition on the images of all cells in Section 8 of the paper, chart by chart, so that no compactness is needed here).
The five kinds of points: interior point, regular point of a wall (also `∞`), bend, corner, cone point.
-/
import RoundLean.Polygon.StarShaped
import RoundLean.CellImages.Corner
import RoundLean.ConformalMap.RegionMap

open Metric Set Filter Topology

namespace RoundLean.Assembly

open Images

variable {ε τ : ℝ} {K : ℕ}

/-! ### the boundary of `Q` in the coordinate of the half-plane -/

theorem HeadRing.s_lt (H : HeadRing ε τ K) {j : ℕ} (hj : j < K + 7) : H.s j < H.n := by
  have h1 := H.s_mono hj
  have h2 := H.s_per 0
  rw [zero_add, H.s_zero, zero_add] at h2
  rwa [h2] at h1

theorem HeadRing.valley_exp (H : HeadRing ε τ K) (j : ℕ) : expAt H.n H.v (H.s j) = 3 / 5 := by
  have := Real.pi_pos.ne'
  unfold expAt
  rw [H.valley]; field_simp; norm_num

theorem HeadRing.bend_exp (H : HeadRing ε τ K) (hτ : τ ≤ 1 / 2000) {k : ℕ} (hk : ∀ j, k ≠ H.s j) :
    ∃ b : ℝ, expAt H.n H.v k = 1 + b ∧ Real.pi * |b| ≤ 1 / 2000 := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := H.bend k hk
  refine ⟨-(turnAt H.n H.v k / Real.pi), by unfold expAt; ring, ?_⟩
  rw [abs_neg, abs_div, abs_of_pos hpi, mul_div_cancel₀ _ hpi.ne', abs_of_neg h2]
  linarith

/-- the corner `j` of the surface belongs to the valley `j` -/
theorem HeadRing.IotaOk.sep' {H : HeadRing ε τ K} {ξ : ℕ → ℝ} {ϱ : ℝ} {p : Par K} (h : H.IotaOk ξ ϱ p) :
    ∀ i j, i ≠ j → 5 * ϱ ≤ |H.x₀ ξ i - H.x₀ ξ j| := h.sep

/-- the preimage of a real point: a vertex, or a point inside an edge -/
theorem wall_point (hR : RegionStmt) {n : ℕ} {v : ℕ → ℂ} (hv : StarPoly n v) {f : ℂ → ℂ} {ξ : ℕ → ℝ} (hB : BdryMap n v f ξ) (x₁ : ℝ) :
    (∃ k < n, x₁ = ξ k) ∨ ∃ w ∈ frontier (region n v), bext (region n v) f w = cay x₁ ∧ ∃ l ρ, SectorAt (region n v) w l 1 ρ := by
  obtain ⟨-, -, -, -, -, hfr, -, -, hedge⟩ := hR n v hv
  have hn : ‖cay (x₁ : ℂ)‖ = 1 := norm_cay_real x₁
  have hw := hB.disk.binv_frontier hB.dom hn
  have hb : bext (region n v) f (binv (region n v) f (cay x₁)) = cay x₁ :=
    hB.disk.bext_binv hB.dom (by rw [mem_closedBall_zero_iff]; exact hn.le)
  have hw' := hw
  rw [hfr] at hw'
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := hw'
  set k := ⌊t⌋₊ with hk
  have h2 : (k : ℝ) ≤ t := Nat.floor_le h0
  have h3 : t < k + 1 := Nat.lt_floor_add_one t
  have hkn : k < n := by
    have : (k : ℝ) < n := h2.trans_lt h1
    exact_mod_cast this
  rcases h2.eq_or_lt with h4 | h4
  · left
    refine ⟨k, hkn, ?_⟩
    rw [← h4, pl_nat] at ht
    rw [← ht, hB.vertex k hkn] at hb
    exact_mod_cast (cay_inj (add_I_ne (by simp)) (add_I_ne (by simp)) hb).symm
  · right
    obtain ⟨ρ, hρ⟩ := hedge k hkn (t - k) (by linarith) (by linarith)
    rw [show (k : ℝ) + (t - k) = t by ring, ht] at hρ
    exact ⟨_, hw, hb, _, ρ, hρ⟩

/-! ### the walls -/

variable {H : HeadRing ε τ K} {f : ℂ → ℂ} {ξ : ℕ → ℝ} {ϱ : ℝ} {p : Par K}

/-- a point of a wall that is not a corner, `ξ = x₀ + z j(z)` -/
theorem half_core (hR : RegionStmt) (hτ : τ ≤ 1 / 2000) (hB : BdryMap H.n H.v f ξ) (hI : H.IotaOk ξ ϱ p) {x₀ : ℝ} (hne : ∀ i, x₀ ≠ p.1 i)
    {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ > 0, ∀ c : SC, c.Valid → ∀ δ y : ℝ, 0 < δ → (∀ z ∈ c.poly, ‖(δ : ℂ) * (z + 3 / 2) - y‖ ≤ ρ) →
      GoodCell (c.poly.map fun z => binv (region H.n H.v) f (iotaD ϱ (H.x₀ ξ) p.1
        (cay (x₀ + ((δ : ℂ) * (z + 3 / 2) - y) * j ((δ : ℂ) * (z + 3 / 2) - y))))) := by
  have hϱ := hI.pos
  obtain ⟨x₁, h01⟩ : ∃ x₁ : ℝ, iota ϱ (H.x₀ ξ) p.1 (x₀ : ℂ) = x₁ :=
    ⟨(iota ϱ (H.x₀ ξ) p.1 (x₀ : ℂ)).re, Complex.ext (by simp) (by rw [iota_im]; simp)⟩
  -- a regular point
  have regular : ∀ w ∈ frontier (region H.n H.v), bext (region H.n H.v) f w = cay x₁ →
      (∃ l ρ, SectorAt (region H.n H.v) w l 1 ρ) → _ := fun w hw hw1 ⟨l, ρ, hs⟩ =>
    wall_good hB.disk hB.dom hϱ hI.sep hI.close hw hs h01 hw1 hj
  rcases wall_point hR H.star hB x₁ with ⟨k, hk, hx⟩ | ⟨w, hw, hw1, hs⟩
  · by_cases hv : ∃ i, k = H.s i
    · -- a valley: then `x₀` is a corner
      obtain ⟨i, rfl⟩ := hv
      have hi : i < K + 7 := by
        by_contra hcon
        have h1 := H.s_mono.monotone (not_lt.1 hcon)
        have h2 := H.s_per 0
        rw [zero_add, H.s_zero, zero_add] at h2
        omega
      have h1 : iota ϱ (H.x₀ ξ) p.1 (x₀ : ℂ) = (H.x₀ ξ (⟨i, hi⟩ : Fin (K + 6 + 1)) : ℝ) := by rw [h01, hx]; rfl
      have h2 := eq_of_iota hϱ hI.sep hI.close h1
      exact absurd (by exact_mod_cast h2) (hne ⟨i, hi⟩)
    · -- a bend
      push Not at hv
      obtain ⟨b, hb1, hb2⟩ := H.bend_exp hτ hv
      obtain ⟨-, -, -, -, -, hfr, -, hvert, -⟩ := hR H.n H.v H.star
      obtain ⟨ρ, hs⟩ := hvert k hk
      rw [hb1] at hs
      have hn : ∀ i, 3 * ϱ ≤ ‖((x₁ : ℝ) : ℂ) - H.x₀ ξ i‖ := fun i => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx]; exact hI.bend k hk hv i
      have h1 := iota_shift hϱ hI.sep hI.close (x₀ : ℂ)
      rw [h01] at h1
      have hfar : ∀ i, 5 / 2 * ϱ ≤ ‖(x₀ : ℂ) - H.x₀ ξ i‖ := fun i => by
        have h2 : ‖((x₁ : ℝ) : ℂ) - H.x₀ ξ i‖ ≤ ‖((x₁ : ℝ) : ℂ) - x₀‖ + ‖(x₀ : ℂ) - H.x₀ ξ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [hn i]
      have h2 : (x₀ : ℂ) = x₁ := by rw [← h01, iota_far hϱ fun i => by linarith [hfar i]]
      have hw : H.v k ∈ frontier (region H.n H.v) := by
        rw [hfr]; exact ⟨k, ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩, pl_nat _ _⟩
      obtain ⟨ρ', hρ', hall⟩ := bend_good (x := H.x₀ ξ) (x' := p.1) hB.disk hB.dom hϱ hb2 hw hs hfar (by rw [hB.vertex k hk, h2, hx]) hj
      refine ⟨ρ', hρ', fun c hc δ y hδ hin => ?_⟩
      have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have e : ∀ z : ℂ, (δ : ℂ) * (z + ((3 / 2 - y / δ : ℝ) : ℂ)) = (δ : ℂ) * (z + 3 / 2) - y := fun z => by
        push_cast; field_simp; ring
      have h3 := hall c.poly (.strip c hc) (strip_upper hc) δ (3 / 2 - y / δ) hδ fun z hz => by rw [e]; exact hin z hz
      simpa only [e] using h3
  · obtain ⟨ρ, hρ, hall⟩ := regular w hw hw1 hs
    refine ⟨ρ, hρ, fun c hc δ y hδ hin => ?_⟩
    have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have e : ∀ z : ℂ, (δ : ℂ) * z + ((δ * (3 / 2) - y : ℝ) : ℂ) = (δ : ℂ) * (z + 3 / 2) - y := fun z => by push_cast; ring
    have h3 := hall c.poly (.strip c hc) δ ((δ * (3 / 2) - y : ℝ) : ℂ) hδC fun z hz => by
      refine ⟨?_, by rw [e]; exact hin z hz⟩
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg hδ.le (strip_upper hc z hz)
    simpa only [e] using h3

/-- the point at infinity -/
theorem infinity_core (hR : RegionStmt) (hB : BdryMap H.n H.v f ξ) (hI : H.IotaOk ξ ϱ p) {j : ℂ → ℂ} (hj : AxisCoord j) :
    ∃ ρ > 0, ∀ c : SC, c.Valid → ∀ δ y : ℝ, 0 < δ → (∀ z ∈ c.poly, ‖(δ : ℂ) * (z + 3 / 2) - y‖ ≤ ρ) →
      GoodCell (c.poly.map fun z => binv (region H.n H.v) f (iotaD ϱ (H.x₀ ξ) p.1
        (-cay (((δ : ℂ) * (z + 3 / 2) - y) * j ((δ : ℂ) * (z + 3 / 2) - y))))) := by
  obtain ⟨-, -, -, -, -, hfr, -, -, hedge⟩ := hR H.n H.v H.star
  obtain ⟨s, hs0, hs1, hs⟩ := hB.infty
  have hn := H.star.three
  obtain ⟨ρ₀, hsec⟩ := hedge (H.n - 1) (by omega) s hs0 hs1
  have hw : pl H.v ((H.n - 1 : ℕ) + s) ∈ frontier (region H.n H.v) := by
    rw [hfr]
    refine mem_image_of_mem _ ⟨by positivity, ?_⟩
    have : ((H.n - 1 : ℕ) : ℝ) + 1 = H.n := by exact_mod_cast (show H.n - 1 + 1 = H.n by omega)
    linarith
  obtain ⟨ρ, hρ, hall⟩ := infinity_good (x := H.x₀ ξ) (x' := p.1) hB.disk hB.dom hI.pos hw hsec hs hj
  refine ⟨ρ, hρ, fun c hc δ y hδ hin => ?_⟩
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e : ∀ z : ℂ, (δ : ℂ) * z + ((δ * (3 / 2) - y : ℝ) : ℂ) = (δ : ℂ) * (z + 3 / 2) - y := fun z => by push_cast; ring
  have h3 := hall c.poly (.strip c hc) δ ((δ * (3 / 2) - y : ℝ) : ℂ) hδC fun z hz => by
    refine ⟨?_, by rw [e]; exact hin z hz⟩
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_nonneg hδ.le (strip_upper hc z hz)
  simpa only [e] using h3

/-! ### the charts, one kind after the other -/

/-- the statement for one chart -/
def ChartGood (H : HeadRing ε τ K) (f : ℂ → ℂ) (ξ : ℕ → ℝ) (ϱ : ℝ) (p : Par K) (Λ : ℕ → ℂ) (c : LocalChart p) : Prop :=
  ∃ r > 0, ∀ (δ : ℝ) (y : ℂ), ∀ T ∈ c.kind.pat, 0 < δ → c.kind.OffsetOk y → c.Inside δ y r T →
    GoodCell ((T.map (c.place δ y)).map (H.V f ξ ϱ p Λ δ))

/-- the images of a cell without names -/
theorem image_inl (Λ : ℕ → ℂ) (c : LocalChart p) (δ : ℝ) (y : ℂ) (L : List ℂ) :
    ((L.map Sum.inl).map (c.place δ y)).map (H.V f ξ ϱ p Λ δ)
      = L.map fun z => binv (region H.n H.v) f (iotaD ϱ (H.x₀ ξ) p.1 (c.χ (c.put δ y z))) := by
  rw [List.map_map, List.map_map]; rfl

theorem good_plane (hB : BdryMap H.n H.v f ξ) (hI : H.IotaOk ξ ϱ p) (Λ : ℕ → ℂ) {c : LocalChart p} (hk : c.kind = .plane) :
    ChartGood H f ξ ϱ p Λ c := by
  have hs := c.spec
  rw [hk] at hs
  have hs : ModelChart (diskR (sextic p)) univ (ball 0 c.rad) c.χ := hs
  have h0 : (0:ℂ) ∈ univ ∩ ball 0 c.rad := ⟨mem_univ _, mem_ball_self c.rad_pos⟩
  have hχ : AnalyticAt ℂ c.χ 0 := hs.diff.analyticAt ((isOpen_univ.inter isOpen_ball).mem_nhds h0)
  have hd : deriv c.χ 0 ≠ 0 := fun h => by
    have := hs.flat 0 h0
    rw [h, zero_pow (by norm_num), zero_mul] at this
    exact zero_ne_one this
  obtain ⟨ρ, hρ, hall⟩ := interior_good hB.disk hB.dom hI.pos hI.sep hI.close hχ (hs.inner 0 h0) hd
  refine ⟨ρ, hρ, fun δ y T hT hδ _ hin => ?_⟩
  rw [hk] at hT
  obtain ⟨_, ⟨u, v, rfl⟩, rfl⟩ := hT
  have e : ∀ z, c.put δ y z = (δ : ℂ) * z + -y := fun z => by unfold LocalChart.put; rw [hk, ← sub_eq_add_neg]; rfl
  rw [image_inl]
  simp only [e]
  refine hall _ (.regular _) δ (-y) (by exact_mod_cast hδ.ne') fun z hz => ?_
  rw [← e]; exact (hin z (List.mem_map.2 ⟨z, hz, rfl⟩)).le

theorem good_cone (hB : BdryMap H.n H.v f ξ) (hI : H.IotaOk ξ ϱ p) (Λ : ℕ → ℂ) {c : LocalChart p} {l : Fin (K + 1)}
    (hk : c.kind = .cone l) : ChartGood H f ξ ϱ p Λ c := by
  have hs := c.spec
  rw [hk] at hs
  obtain ⟨hdiff, hmaps, -, hd, -⟩ := hs
  have h0 : (0:ℂ) ∈ ball 0 c.rad := mem_ball_self c.rad_pos
  have hχ : AnalyticAt ℂ c.χ 0 := hdiff.analyticAt (isOpen_ball.mem_nhds h0)
  obtain ⟨ρ, hρ, hall⟩ := interior_good hB.disk hB.dom hI.pos hI.sep hI.close hχ (mem_ball_zero_iff.1 (hmaps h0)) hd
  refine ⟨ρ, hρ, fun δ y T hT hδ hy hin => ?_⟩
  rw [hk] at hT hy
  obtain ⟨c', hc', rfl⟩ := hT
  have hy : y = 0 := hy
  have e : ∀ z, c.put δ y z = ((δ ^ (6 / 7 : ℝ) : ℝ) : ℂ) * z + 0 := fun z => by
    unfold LocalChart.put; rw [hk, hy, sub_zero, add_zero]; rfl
  rw [image_inl]
  simp only [e]
  refine hall _ (.cone c' hc') _ 0 (by exact_mod_cast (Real.rpow_pos_of_pos hδ _).ne') fun z hz => ?_
  rw [← e]; exact (hin z (List.mem_map.2 ⟨z, hz, rfl⟩)).le

theorem good_half (hR : RegionStmt) (hτ : τ ≤ 1 / 2000) (hB : BdryMap H.n H.v f ξ) (hI : H.IotaOk ξ ϱ p) (Λ : ℕ → ℂ)
    {c : LocalChart p} (hk : c.kind = .half) : ChartGood H f ξ ϱ p Λ c := by
  have hs := c.spec
  rw [hk] at hs
  obtain ⟨-, c₀, x₀, j, hc, hj, hform⟩ := hs
  -- the two cases have the same form
  have core : ∃ ρ > 0, ∀ c : SC, c.Valid → ∀ δ y : ℝ, 0 < δ → (∀ z ∈ c.poly, ‖(δ : ℂ) * (z + 3 / 2) - y‖ ≤ ρ) →
      GoodCell (c.poly.map fun z => binv (region H.n H.v) f (iotaD ϱ (H.x₀ ξ) p.1
        (c₀ * cay (x₀ + ((δ : ℂ) * (z + 3 / 2) - y) * j ((δ : ℂ) * (z + 3 / 2) - y))))) := by
    rcases hc with rfl | ⟨rfl, rfl⟩
    · simp only [one_mul] at hform ⊢
      refine half_core hR hτ hB hI (fun i hi => ?_) hj
      have h1 := hform.self_of_nhdsWithin (show (0:ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp)
      rw [zero_mul, add_zero, hi] at h1
      have h2 := (c.corner 0 ⟨by
        rw [hk]; exact (by simp [Kind.M, Complex.closure_setOfPred_lt_im] : (0:ℂ) ∈ closure {z : ℂ | 0 < z.im}),
        mem_ball_self c.rad_pos⟩ i h1).2
      rw [hk] at h2; cases h2
    · simp only [Complex.ofReal_zero, zero_add, neg_one_mul]
      exact infinity_core hR hB hI hj
  obtain ⟨ρ, hρ, hall⟩ := core
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (half_eventually hform)
  refine ⟨min ρ r, lt_min hρ hr, fun δ y T hT hδ hy hin => ?_⟩
  rw [hk] at hT hy
  obtain ⟨_, ⟨c', hc', rfl⟩, rfl⟩ := hT
  have hy : y.im = 0 := hy
  have hy' : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using hy)
  have e : ∀ z, c.put δ y (z + 3 / 2) = (δ : ℂ) * (z + 3 / 2) - y.re := fun z => by
    rw [← hy']; unfold LocalChart.put; rw [hk]; rfl
  have hin' : ∀ z ∈ c'.poly, ‖(δ : ℂ) * (z + 3 / 2) - y.re‖ < min ρ r := fun z hz => by
    rw [← e]; exact hin _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, rfl⟩)
  have h1 := hall c' hc' δ y.re hδ fun z hz => ((hin' z hz).trans_le (min_le_left _ _)).le
  rw [image_inl, List.map_map]
  convert h1 using 1
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp, e]
  rw [hball _ (mem_ball_zero_iff.2 ((hin' z hz).trans_le (min_le_right _ _)))]
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero, Complex.add_im]
  have h2 := strip_upper hc' z hz
  have h3 : (3 / 2 : ℂ).im = 0 := by norm_num
  rw [h3, add_zero]; exact mul_nonneg hδ.le h2

/-! ### the corners -/

/-- the leading coefficient `j(0)` at the corner `i`, for all charts at once -/
theorem exists_leading (hp : Surface.IsParam p) (i : Fin (K + 6 + 1)) : ∃ J : ℝ, 0 < J ∧ ∀ c : LocalChart p, c.kind = .wedge i →
    ∃ j : ℂ → ℂ, AxisCoord j ∧ (j 0).re = J ∧ ∀ᶠ z in 𝓝[closure wedgeM] 0,
      c.χ z = cay (p.1 i + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ))) := by
  by_cases h : ∃ c : LocalChart p, c.kind = .wedge i
  · obtain ⟨c₁, hc₁⟩ := h
    have hs := c₁.spec
    rw [hc₁] at hs
    obtain ⟨hm₁, j₁, hj₁, hf₁⟩ := hs
    refine ⟨(j₁ 0).re, hj₁.pos, fun c hc => ?_⟩
    have hs := c.spec
    rw [hc] at hs
    obtain ⟨hm, j, hj, hf⟩ := hs
    exact ⟨j, hj, corner_unique hp i c.rad_pos c₁.rad_pos hm hm₁ hj hj₁ hf hf₁, hf⟩
  · exact ⟨1, one_pos, fun c hc => absurd ⟨c, hc⟩ h⟩

/-- the form of `Φ` at the corner `i`, with a factor that belongs to all charts -/
theorem exists_factor (hR : RegionStmt) (hB : BdryMap H.n H.v f ξ) (hp : Surface.IsParam p) (hI : H.IotaOk ξ ϱ p) (i : Fin (K + 6 + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : LocalChart p, c.kind = .wedge i → ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
      ∀ᶠ z in 𝓝[closure wedgeM] 0, H.Phi f ξ ϱ p (c.χ z)
        = H.v (H.s i) + (r * dirOut H.v (H.s i)) * z ^ (9 / 10 : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ))) := by
  have hϱ := hI.pos
  have hsi : H.s i < H.n := H.s_lt i.2
  obtain ⟨-, -, -, -, -, hfr, -, hvert, -⟩ := hR H.n H.v H.star
  obtain ⟨ρ, hs⟩ := hvert _ hsi
  rw [H.valley_exp] at hs
  have hw : H.v (H.s i) ∈ frontier (region H.n H.v) := by
    rw [hfr]; exact ⟨(H.s i : ℕ), ⟨Nat.cast_nonneg _, by exact_mod_cast hsi⟩, pl_nat _ _⟩
  obtain ⟨R, hR0, hform⟩ := corner_form hB.disk hB.dom hw hs (hB.vertex _ hsi)
  obtain ⟨J, hJ, hall⟩ := exists_leading hp i
  refine ⟨R * J ^ (3 / 5 : ℝ), mul_pos hR0 (Real.rpow_pos_of_pos hJ _), fun c hc => ?_⟩
  obtain ⟨j, hj, hjJ, hχ⟩ := hall c hc
  obtain ⟨E, hE, hE0, hev⟩ := hform j hj
  refine ⟨E, hE, hE0, ?_⟩
  have ht : Tendsto (fun z : ℂ => z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ))) (𝓝 0) (𝓝 0) := hj.tendsto_mul.comp tendsto_pow32
  have ht' := ht.norm
  rw [norm_zero] at ht'
  filter_upwards [hχ, hev, mem_nhdsWithin_of_mem_nhds (ht'.eventually (gt_mem_nhds (show 0 < ϱ / 4 by positivity))),
    mem_nhdsWithin_of_mem_nhds (tendsto_pow32.eventually hj.upper), self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
  have h6 := h4 (pow32_upper h5).1
  unfold HeadRing.Phi
  rw [h1, iotaD_cay (add_I_ne (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h6)), iota_near hϱ hI.sep (i := i)]
  · have e : (p.1 i : ℂ) + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)) + ((H.x₀ ξ i - p.1 i : ℝ) : ℂ)
        = (ξ (H.s i) : ℂ) + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)) := by
      unfold HeadRing.x₀; push_cast; ring
    rw [e, h2, hjJ]; ring
  · have e : (p.1 i : ℂ) + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)) - H.x₀ ξ i
        = ((p.1 i - H.x₀ ξ i : ℝ) : ℂ) + z ^ ((3 / 2 : ℝ) : ℂ) * j (z ^ ((3 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hI.close i]

theorem dirOut_ne (H : HeadRing ε τ K) {k : ℕ} : dirOut H.v k ≠ 0 := by
  intro h
  have h1 := H.star.left k
  have h2 : H.v (k + 1) = H.v k := sub_eq_zero.1 h
  rw [h2] at h1
  simp [cross] at h1
  linarith

theorem good_wedge {Λ : ℕ → ℂ} {c : LocalChart p} {i : Fin (K + 6 + 1)} (hk : c.kind = .wedge i) (hΛ : Λ i ≠ 0) {E : ℂ → ℂ}
    (hE : AnalyticAt ℂ E 0) (hE0 : E 0 = 0) (hform : ∀ᶠ z in 𝓝[closure wedgeM] 0, H.Phi f ξ ϱ p (c.χ z)
      = H.v (H.s i) + Λ i * z ^ (9 / 10 : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ)))) : ChartGood H f ξ ϱ p Λ c := by
  obtain ⟨ρ, hρ, hall⟩ := corner_good hΛ hE hE0 hform
  refine ⟨ρ, hρ, fun δ y T hT hδ hy hin => ?_⟩
  rw [hk] at hT hy
  obtain ⟨c', hc', rfl⟩ := hT
  have hy : y = 0 := hy
  have e : ∀ z, c.put δ y z = (δ : ℂ) * z := fun z => by unfold LocalChart.put; rw [hk, hy, sub_zero]; rfl
  have hno : c.kind.cornerNo = i := by rw [hk]; rfl
  have h1 := hall c' hc' δ hδ fun u hu ht => by
    rw [← e]
    refine hin _ (List.mem_map.2 ⟨u, hu, ?_⟩)
    unfold cornerPV; rw [ite_eq_right ht]
  rw [List.map_map, List.map_map]
  convert h1 using 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp]
  by_cases ht : u.Tabulated
  · unfold cornerPV
    rw [ite_eq_left ht, ite_eq_left ht]
    simp only [LocalChart.place, HeadRing.V, Sum.elim_inr, hno]
  · unfold cornerPV
    rw [ite_eq_right ht, ite_eq_right ht]
    simp only [LocalChart.place, HeadRing.V, Sum.elim_inl, e]

theorem lam_form {Λ : ℂ} (hΛ : Λ ≠ 0) {Ψ E : ℂ → ℂ} {v : ℂ} (hE : AnalyticAt ℂ E 0) (hE0 : E 0 = 0)
    (hform : ∀ᶠ z in 𝓝[closure wedgeM] 0, Ψ z = v + Λ * z ^ (9 / 10 : ℂ) * (1 + E (z ^ ((3 / 2 : ℝ) : ℂ)))) :
    Tendsto (fun z => (Ψ z - v) / (Λ * z ^ (9 / 10 : ℂ))) (𝓝[closure wedgeM \ {0}] 0) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ => 1 + E (z ^ ((3 / 2 : ℝ) : ℂ))) (𝓝 0) (𝓝 1) := by
    have h2 := hE.continuousAt.tendsto
    rw [hE0] at h2
    have h3 := (tendsto_const_nhds (x := (1:ℂ))).add (h2.comp tendsto_pow32)
    rwa [add_zero] at h3
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hform.filter_mono (nhdsWithin_mono _ Set.sdiff_subset), self_mem_nhdsWithin] with z h2 h3
  have h4 : z ≠ 0 := h3.2
  have h5 : z ^ (9 / 10 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h4]; exact Complex.exp_ne_zero _
  rw [h2, add_sub_cancel_left, mul_div_cancel_left₀ _ (mul_ne_zero hΛ h5)]

/-- the cells of the mesh have good images (from the statement about the region `Q`) -/
theorem cellGood_of_region (hR : RegionStmt) : CellGoodStmt := by
  intro ε τ K H f ξ ϱ p hτ hB hp hI
  choose r hr hform using fun i => exists_factor hR hB hp hI (H := H) i
  set Λ : ℕ → ℂ := fun k => if h : k < K + 6 + 1 then (r ⟨k, h⟩ : ℂ) * dirOut H.v (H.s k) else 0 with hΛ
  have hΛi : ∀ i : Fin (K + 6 + 1), Λ i = (r i : ℂ) * dirOut H.v (H.s i) := fun i => by rw [hΛ]; simp only [dite_eq_left i.2]
  have hΛ0 : ∀ i : Fin (K + 6 + 1), Λ i ≠ 0 := fun i => by
    rw [hΛi]; exact mul_ne_zero (by exact_mod_cast (hr i).ne') (dirOut_ne H)
  refine ⟨Λ, ⟨fun j hj => ⟨r ⟨j, hj⟩, hr _, hΛi ⟨j, hj⟩⟩, fun c i hc => ?_⟩, fun c => ?_⟩
  · obtain ⟨E, hE, hE0, hf⟩ := hform i c hc
    rw [← hΛi] at hf
    exact lam_form (hΛ0 i) hE hE0 hf
  · show ChartGood H f ξ ϱ p Λ c
    rcases hk : c.kind with _ | _ | i | l
    · exact good_plane hB hI Λ hk
    · exact good_half hR hτ hB hI Λ hk
    · obtain ⟨E, hE, hE0, hf⟩ := hform i c hk
      rw [← hΛi] at hf
      exact good_wedge hk (hΛ0 i) hE hE0 hf
    · exact good_cone hB hI Λ hk

/-- **the cells of the mesh have good images** (`CellGoodStmt`) -/
theorem cellGood : CellGoodStmt := cellGood_of_region regionStmt

end RoundLean.Assembly
