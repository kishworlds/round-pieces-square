/-
The new boundary piece is a weakly convex polygon with ratio less than `γ* + ε`.
-/
import RoundLean.BoundaryPieces.NewPiece
import RoundLean.Polygon.Turning

open Metric Set Filter Topology

namespace RoundLean.Assembly.Heads

variable {K : ℕ} {ε τ : ℝ}

/-- the vertices of the new piece: `b, mid, b'`, then the new head from the right to the left -/
def pcV (b m b' : ℂ) (W : ℕ → ℂ) (N : ℕ) : ℕ → ℂ
  | 0 => b
  | 1 => m
  | 2 => b'
  | k + 3 => W (N + 1 - k)

/-- the directions of its edges -/
def pcA (A A' U α β D : ℝ) (X : ℕ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => A
  | 1 => A'
  | 2 => U
  | 3 => α
  | k + 4 => if k + 1 < N then X (N - 1 - k) else if k + 1 = N then β else D

/-- the new head: points `W 1, …, W N` in this order on the old head (parameters `t k`), and the two points `W 0`, `W (N+1)` near the
valleys, from which the head starts with a bend of less than 10° -/
structure NewHead (H : HeadRing ε τ K) (j : ℕ) (ν e₁ : ℝ) (N : ℕ) (W : ℕ → ℂ) (t : ℕ → ℝ) : Prop where
  one : 1 ≤ N
  low : (H.s j : ℝ) < t 1
  high : t N < H.s (j + 1)
  mono : ∀ k, 1 ≤ k → k < N → t k < t (k + 1)
  step : ∀ k, 1 ≤ k → k < N → t (k + 1) - t k < e₁
  first : t 1 - H.s j < e₁
  last : H.s (j + 1) - t N < e₁
  on : ∀ k, 1 ≤ k → k ≤ N → W k = pl H.v (t k)
  tip₁ : ‖W 0 - H.v (H.s j)‖ < ν
  tip₂ : ‖W (N + 1) - H.v (H.s (j + 1))‖ < ν
  dir₁ : ∃ κ, 0 < κ ∧ κ < Real.pi / 18 ∧ W 0 - W 1 = ‖W 0 - W 1‖ * Complex.exp ((H.ψ (H.s j) + κ : ℝ) * Complex.I)
  dir₂ : ∃ κ, 0 < κ ∧ κ < Real.pi / 18 ∧ W N - W (N + 1) = ‖W N - W (N + 1)‖ * Complex.exp ((H.ψ (H.s (j + 1) - 1) - κ : ℝ) * Complex.I)

/-- the parameters of the new head increase -/
theorem NewHead.t_mono {H : HeadRing ε τ K} {j : ℕ} {ν e₁ : ℝ} {N : ℕ} {W : ℕ → ℂ} {t : ℕ → ℝ} (h : NewHead H j ν e₁ N W t) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) : t a ≤ t b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (h.mono b (by omega) (by omega)).le

theorem NewHead.t_mem {H : HeadRing ε τ K} {j : ℕ} {ν e₁ : ℝ} {N : ℕ} {W : ℕ → ℂ} {t : ℕ → ℝ} (h : NewHead H j ν e₁ N W t) {k : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ N) : (H.s j : ℝ) < t k ∧ t k < H.s (j + 1) :=
  ⟨h.low.trans_le (h.t_mono le_rfl h1 h2), (h.t_mono h1 h2 le_rfl).trans_lt h.high⟩

/-- **the new piece is weakly convex** -/
theorem piece_weak (H : HeadRing ε τ K) (hτ : τ ≤ 1 / 2000) (j : ℕ) : ∃ ν₀ > 0, ∀ (ν e₁ : ℝ) (N : ℕ) (W : ℕ → ℂ) (t : ℕ → ℝ),
    ν ≤ ν₀ → e₁ ≤ 1 → NewHead H j ν e₁ N W t →
    WeakPoly (N + 5) (fun k => pcV (H.b j) (H.mid j) (H.b (j + 1)) W N (k % (N + 5))) := by
  have hpi := Real.pi_gt_three
  have r1 := H.A_le j
  have r2 := H.A'_lt j
  have r3 := H.U_lt j
  have r4 := H.right28 j
  have r5 := H.left28 j
  have r6 := H.D_lt j
  have hsj := s_succ H j
  -- how much the two sides may turn
  set e₀ := min (Real.pi / 20) (min (H.U j - H.A' j) (min (H.A j + Real.pi - H.U j) (H.A j + 2 * Real.pi - H.D j))) with he₀
  have he : 0 < e₀ := lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have e1 : e₀ ≤ Real.pi / 20 := min_le_left _ _
  have e2 : e₀ ≤ H.U j - H.A' j := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e₀ ≤ H.A j + Real.pi - H.U j := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : e₀ ≤ H.A j + 2 * Real.pi - H.D j := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ν₁, hν₁, n1⟩ := nudge (sub_ne_zero.2 (H.stalk_ne (j + 1))) (H.dir_U j) he
  obtain ⟨ν₂, hν₂, n2⟩ := nudge (sub_ne_zero.2 (H.stalk_ne j).symm) (H.dir_D j) he
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, fun ν e₁ N W t hν he₁ h => ?_⟩
  have hN := h.one
  obtain ⟨hU0, U', hU1, hU2⟩ := n1 (W (N + 1) - H.b (j + 1)) (by
    rw [sub_sub_sub_cancel_right]; exact h.tip₂.trans_le (hν.trans (min_le_left _ _)))
  obtain ⟨hD0, D', hD1, hD2⟩ := n2 (H.b j - W 0) (by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact h.tip₁.trans_le (hν.trans (min_le_right _ _)))
  obtain ⟨κ₁, k1, k2, k3⟩ := h.dir₁
  obtain ⟨κ₂, k4, k5, k6⟩ := h.dir₂
  have hU1 := abs_lt.1 hU1
  have hD1 := abs_lt.1 hD1
  -- the chords
  have hch : ∀ i, ∃ χ, 1 ≤ i → i < N → H.ψ (⌈t (i + 1)⌉₊ - 1) ≤ χ ∧ χ ≤ H.ψ ⌊t i⌋₊ ∧
      W i - W (i + 1) = ‖W i - W (i + 1)‖ * Complex.exp (χ * Complex.I) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i < N
    · obtain ⟨χ, c1, c2, c3⟩ := chord H hτ j (h.t_mem hi.1 hi.2.le).1.le (h.mono i hi.1 hi.2) (h.t_mem (by omega) hi.2).2.le
        ((h.step i hi.1 hi.2).le.trans he₁)
      refine ⟨χ, fun _ _ => ⟨c1, c2, ?_⟩⟩
      rw [h.on i hi.1 hi.2.le, h.on (i + 1) (by omega) hi.2]; exact c3
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hi⟩
  choose X hX using hch
  have hXr : ∀ i, 1 ≤ i → i < N → H.ψ (H.s (j + 1) - 1) ≤ X i ∧ X i ≤ H.ψ (H.s j) := by
    intro i a b
    obtain ⟨c1, c2, -⟩ := hX i a b
    obtain ⟨m1, m2⟩ := h.t_mem a b.le
    obtain ⟨m3, m4⟩ := h.t_mem (show 1 ≤ i + 1 by omega) b
    have f1 := ψ_floor_ceil H j m1 m2
    have f2 := ψ_floor_ceil H j m3 m4
    constructor
    · exact (ψ_antitone H j (show H.s j ≤ ⌈t (i + 1)⌉₊ - 1 from f2.2.1) (by omega) (by omega)).trans c1
    · exact c2.trans (ψ_antitone H j le_rfl (by omega) f1.2.2.2)
  have hXm : ∀ i, 1 ≤ i → i + 1 < N → X (i + 1) ≤ X i := by
    intro i a b
    obtain ⟨c1, -, -⟩ := hX i a (by omega)
    obtain ⟨-, c2, -⟩ := hX (i + 1) (by omega) b
    obtain ⟨m3, m4⟩ := h.t_mem (show 1 ≤ i + 1 by omega) (by omega)
    exact c2.trans ((ψ_floor_ceil H j m3 m4).1.trans c1)
  set u₀ := pcV (H.b j) (H.mid j) (H.b (j + 1)) W N with hu₀
  set u : ℕ → ℂ := fun k => u₀ (k % (N + 5)) with hu
  set φ := pcA (H.A j) (H.A' j) U' (H.ψ (H.s (j + 1) - 1) - κ₂) (H.ψ (H.s j) + κ₁) D' X N with hφ
  have hu_lt : ∀ k, k < N + 5 → u k = u₀ k := fun k hk => by simp only [hu, Nat.mod_eq_of_lt hk]
  have hu_last : u (N + 5) = H.b j := by simp only [hu, Nat.mod_self]; rfl
  -- the table of the directions
  have φ4 : ∀ k, k + 1 < N → φ (k + 4) = X (N - 1 - k) := fun k hk => by
    show (if k + 1 < N then _ else _) = _; rw [ite_eq_left hk]
  have φN : φ (N - 1 + 4) = H.ψ (H.s j) + κ₁ := by
    show (if N - 1 + 1 < N then _ else if N - 1 + 1 = N then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have φD : φ (N + 4) = D' := by
    show (if N + 1 < N then _ else if N + 1 = N then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have uW : ∀ k, k ≤ N + 1 → u (k + 3) = W (N + 1 - k) := fun k hk => by rw [hu_lt _ (by omega)]; rfl
  have hturn : Turning (N + 5) u (fun k => ‖u (k + 1) - u k‖) φ := by
    refine ⟨by omega, fun k => by simp only [hu, Nat.add_mod_right], fun k hk => ?_, fun _ _ => norm_nonneg _, fun k hk => ?_, ?_⟩
    · -- the edges
      show u (k + 1) - u k = ‖u (k + 1) - u k‖ * Complex.exp (φ k * Complex.I)
      rcases k with _ | _ | _ | k
      · rw [hu_lt 0 (by omega), hu_lt 1 (by omega)]; exact H.dir_A j
      · rw [hu_lt 1 (by omega), hu_lt 2 (by omega)]; exact H.dir_A' j
      · rw [hu_lt 2 (by omega), uW 0 (by omega)]; exact hU2
      · rcases k with _ | k
        · rw [uW 0 (by omega), uW 1 (by omega)]; exact k6
        · rw [show k + 1 + 1 + 1 + 1 = (k + 1) + 3 by ring, uW (k + 1) (by omega)]
          by_cases c1 : k + 1 < N
          · rw [show (k + 1) + 3 = k + 4 by ring, φ4 k c1, show k + 4 + 1 = (k + 2) + 3 by ring, uW (k + 2) (by omega)]
            have c2 := (hX (N - 1 - k) (by omega) (by omega)).2.2
            rw [show N - 1 - k + 1 = N + 1 - (k + 1) by omega] at c2
            rw [show N + 1 - (k + 2) = N - 1 - k by omega]
            exact c2
          · by_cases c2 : k + 1 = N
            · obtain rfl : k = N - 1 := by omega
              rw [show N - 1 + 1 + 3 = N - 1 + 4 by ring, φN, show N - 1 + 4 + 1 = (N + 1) + 3 by omega, uW (N + 1) (by omega),
                show N + 1 - (N - 1 + 1) = 1 by omega, Nat.sub_self]
              exact k3
            · obtain rfl : k = N := by omega
              rw [show k + 1 + 3 = k + 4 by ring, φD, show k + 4 + 1 = k + 5 by ring, hu_last, Nat.sub_self]
              exact hD2
    · -- the directions increase
      rcases k with _ | _ | _ | k
      · exact r1
      · show H.A' j ≤ U'; linarith [hU1.1]
      · show U' ≤ H.ψ (H.s (j + 1) - 1) - κ₂; linarith [hU1.2]
      · rcases k with _ | k
        · show H.ψ (H.s (j + 1) - 1) - κ₂ ≤ φ (0 + 4)
          by_cases c1 : 0 + 1 < N
          · rw [φ4 0 c1]; linarith [(hXr (N - 1 - 0) (by omega) (by omega)).1]
          · have hN1 : N = 1 := by omega
            have : φ (0 + 4) = H.ψ (H.s j) + κ₁ := by rw [← φN, hN1]
            rw [this]
            linarith [ψ_antitone H j le_rfl (show H.s j ≤ H.s (j + 1) - 1 by omega) (by omega)]
        · show φ (k + 4) ≤ φ (k + 1 + 4)
          by_cases c1 : k + 2 < N
          · rw [φ4 k (by omega), φ4 (k + 1) (by omega)]
            have := hXm (N - 1 - (k + 1)) (by omega) (by omega)
            rwa [show N - 1 - (k + 1) + 1 = N - 1 - k by omega] at this
          · by_cases c2 : k + 2 = N
            · have : φ (k + 1 + 4) = H.ψ (H.s j) + κ₁ := by rw [← φN]; congr 1; omega
              rw [φ4 k (by omega), this]
              linarith [(hXr (N - 1 - k) (by omega) (by omega)).2]
            · have a1 : φ (k + 4) = H.ψ (H.s j) + κ₁ := by rw [← φN]; congr 1; omega
              have a2 : φ (k + 1 + 4) = D' := by rw [← φD]; congr 1; omega
              rw [a1, a2]; linarith [hD1.1]
    · show φ (N + 5 - 1) ≤ H.A j + 2 * Real.pi
      rw [show N + 5 - 1 = N + 4 by omega, φD]; linarith [hD1.2]
  -- two edges that are not parallel: `b → mid` and `b' → W (N+1)`
  refine hturn.weakPoly (a := 0) (b := 2) (by omega) (by omega) ?_ ?_ ?_
  · show 0 < ‖u 1 - u 0‖
    rw [hu_lt 0 (by omega), hu_lt 1 (by omega)]
    exact norm_pos_iff.2 (sub_ne_zero.2 (H.base_ne j).symm)
  · show 0 < ‖u 3 - u 2‖
    rw [hu_lt 2 (by omega), uW 0 (by omega)]
    exact norm_pos_iff.2 hU0
  · show Real.sin (U' - H.A j) ≠ 0
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hU1.1]) (by linarith [hU1.2])).ne'

/-- **the ratio of the new piece** -/
theorem piece_ratio (H : HeadRing ε τ K) (hε : 0 < ε) (j : ℕ) : ∃ ν₀ > 0, ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ e₀ > 0, ∀ (e₁ : ℝ) (N : ℕ) (W : ℕ → ℂ)
    (t : ℕ → ℝ), e₁ ≤ e₀ → NewHead H j ν e₁ N W t →
    WeakPoly (N + 5) (fun k => pcV (H.b j) (H.mid j) (H.b (j + 1)) W N (k % (N + 5))) →
    aspect (hull (fun k => pcV (H.b j) (H.mid j) (H.b (j + 1)) W N (k % (N + 5)))) < gammaStar + ε := by
  have hγ := gammaStar_mem.1
  have hr := H.r_pos j
  have hsj := s_succ H j
  set γ := gammaStar + 3 / 4 * ε with hγd
  have hγ1 : 0 < 1 + γ := by linarith
  refine ⟨min (H.r j / 2) (ε * H.r j / (4 * (1 + γ))), lt_min (by positivity) (by positivity), fun ν hν0 hν => ?_⟩
  have v1 : ν ≤ H.r j / 2 := hν.trans (min_le_left _ _)
  have v2 : ν * (1 + γ) ≤ ε * H.r j / 4 := by
    have := mul_le_mul_of_nonneg_right (hν.trans (min_le_right _ _)) hγ1.le
    refine this.trans (le_of_eq ?_)
    field_simp
  -- a bound for the edges of the head
  set M := ∑ k ∈ Finset.range (H.s (j + 1)), ‖dirOut H.v k‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMk : ∀ k < H.s (j + 1), ‖dirOut H.v k‖ ≤ M := fun k hk =>
    Finset.single_le_sum (f := fun k => ‖dirOut H.v k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hk)
  refine ⟨min 1 (ν / (M + 1)), lt_min one_pos (by positivity), fun e₁ N W t he₁ h hW => ?_⟩
  have q1 : e₁ ≤ 1 := he₁.trans (min_le_left _ _)
  have q2 : e₁ * M ≤ ν := by
    have h1 := mul_le_mul_of_nonneg_right (he₁.trans (min_le_right _ _)) (show 0 ≤ M + 1 by linarith)
    rw [div_mul_cancel₀ _ (by positivity : M + 1 ≠ 0)] at h1
    have hN := h.one
    have h2 : 0 < e₁ := by linarith [h.first, h.low]
    nlinarith
  have hN := h.one
  set u : ℕ → ℂ := fun k => pcV (H.b j) (H.mid j) (H.b (j + 1)) W N (k % (N + 5)) with hu
  have hu_lt : ∀ k, k < N + 5 → u k = pcV (H.b j) (H.mid j) (H.b (j + 1)) W N k := fun k hk => by simp only [hu, Nat.mod_eq_of_lt hk]
  have mW : ∀ k ≤ N + 1, W k ∈ hull u := by
    intro k hk
    have : u (N + 1 - k + 3) = W k := by
      rw [hu_lt _ (by omega)]; show W (N + 1 - (N + 1 - k)) = W k; congr 1; omega
    rw [← this]; exact mem_hull u _
  obtain ⟨o1, o2, o3, o4⟩ := H.outer j
  set R := (gammaStar + ε / 2) * H.r j with hR
  -- the outer disk
  have hout : hull u ⊆ closedBall (H.c j) (R + ν) := by
    apply hull_subset_closedBall
    have big : ∀ z ∈ closedBall (H.c j) R, ‖z - H.c j‖ ≤ R + ν := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz; linarith
    have far : ∀ z z' : ℂ, z' ∈ closedBall (H.c j) R → ‖z - z'‖ < ν → ‖z - H.c j‖ ≤ R + ν := fun z z' hz' h1 => by
      rw [mem_closedBall, dist_eq_norm] at hz'
      have := norm_add_le (z - z') (z' - H.c j)
      rw [sub_add_sub_cancel] at this
      linarith
    have hWk : ∀ k ≤ N + 1, ‖W k - H.c j‖ ≤ R + ν := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact far _ _ (o4 _ le_rfl hsj.le) h.tip₁
      rcases hk.eq_or_lt with rfl | hk1
      · exact far _ _ (o4 _ hsj.le le_rfl) h.tip₂
      -- on an edge of the head
      obtain ⟨m1, m2⟩ := h.t_mem hk0 (by omega)
      have t0 : 0 ≤ t k := (Nat.cast_nonneg _).trans m1.le
      have f1 := Nat.floor_le t0
      have f2 := Nat.lt_floor_add_one (t k)
      have f3 : H.s j ≤ ⌊t k⌋₊ := Nat.le_floor m1.le
      have f4 : ⌊t k⌋₊ < H.s (j + 1) := (Nat.floor_lt t0).2 m2
      apply big
      have e : W k = (1 - (t k - ⌊t k⌋₊) : ℝ) • H.v ⌊t k⌋₊ + (t k - ⌊t k⌋₊ : ℝ) • H.v (⌊t k⌋₊ + 1) := by
        rw [h.on k hk0 (by omega), pl_lin _ _ f1 f2.le, Complex.real_smul, Complex.real_smul]
        unfold dirOut; push_cast; ring
      rw [e]
      exact convex_closedBall _ _ (o4 _ f3 f4.le) (o4 _ (by omega) f4) (by linarith) (by linarith) (by ring)
    intro k
    have hk : k % (N + 5) < N + 5 := Nat.mod_lt _ (by omega)
    show ‖pcV (H.b j) (H.mid j) (H.b (j + 1)) W N (k % (N + 5)) - H.c j‖ ≤ R + ν
    generalize k % (N + 5) = i at hk
    rcases i with _ | _ | _ | i
    · exact big _ o1
    · exact big _ o2
    · exact big _ o3
    · exact hWk _ (by omega)
  -- the inner disk
  have hin : closedBall (H.d j) (H.r j - ν) ⊆ hull u := by
    refine ball_subset_of_near hW.isClosed hν0.le ?_ (H.inner j)
    have same : ∀ k < N + 5, ∃ b ∈ hull u, ‖b - pcV (H.b j) (H.mid j) (H.b (j + 1)) W N k‖ ≤ ν := fun k hk =>
      ⟨u k, mem_hull u k, by rw [hu_lt k hk, sub_self, norm_zero]; exact hν0.le⟩
    rintro a (ha | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
    · simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact same 0 (by omega)
      · exact same 1 (by omega)
      · exact same 2 (by omega)
    rcases hi1.eq_or_lt with rfl | hi1
    · exact ⟨W 0, mW 0 (by omega), h.tip₁.le⟩
    rcases hi2.eq_or_lt with rfl | hi2
    · exact ⟨W (N + 1), mW _ le_rfl, h.tip₂.le⟩
    -- the last point of the new head before the vertex `i`
    have hi1' : (H.s j : ℝ) + 1 ≤ i := by exact_mod_cast hi1
    have hi2' : (i : ℝ) + 1 ≤ H.s (j + 1) := by exact_mod_cast hi2
    have ht1 : t 1 ≤ i := by linarith [h.first]
    have htN : (i : ℝ) < t N := by linarith [h.last]
    classical
    have hex : ∃ k, 1 ≤ k ∧ (i : ℝ) < t (k + 1) ∧ k + 1 ≤ N := by
      have : 1 < N := by
        by_contra hcon
        have : N = 1 := by omega
        rw [this] at htN; linarith
      exact ⟨N - 1, by omega, by rwa [Nat.sub_add_cancel hN], by omega⟩
    obtain ⟨g1, g2, g3⟩ := Nat.find_spec hex
    set k := Nat.find hex
    have g4 : t k ≤ i := by
      by_contra hcon
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · refine Nat.find_min hex (m := k - 1) (by omega) ⟨by omega, ?_, by omega⟩
        rw [Nat.sub_add_cancel g1]; exact not_le.1 hcon
      · have : k = 1 := by omega
        rw [this] at hcon; exact hcon ht1
    have g5 := h.step k g1 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    refine ⟨W k, mW k (by omega), ?_⟩
    push_cast at g2 g4
    rw [h.on k g1 (by omega), pl_lin _ m (by linarith) g4]
    have e : H.v m + ((t k - m : ℝ) : ℂ) * dirOut H.v m - H.v (m + 1) = ((t k - (m + 1) : ℝ) : ℂ) * dirOut H.v m := by
      unfold dirOut; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    refine le_trans ?_ q2
    exact mul_le_mul (by linarith) (hMk m (by omega)) (norm_nonneg _) (by linarith)
  have := aspect_le_of_disks (γ := γ) (show 0 < H.r j - ν by linarith) hin hout (by
    have : R + ν + ν * γ ≤ γ * H.r j := by
      have e : γ * H.r j = R + ε * H.r j / 4 := by rw [hR, hγd]; ring
      rw [e]; linarith
    linarith)
  linarith

/-- the boundary of the new piece as a sum of edges -/
theorem piece_bdry (b m b' : ℂ) (W : ℕ → ℂ) (N : ℕ) : bdry (N + 5) (fun k => pcV b m b' W N (k % (N + 5)))
    = edge b m + edge m b' + edge b' (W (N + 1)) - ∑ k ∈ Finset.range (N + 1), edge (W k) (W (k + 1)) + edge (W 0) b := by
  have h : ∀ k < N + 4, edge (pcV b m b' W N (k % (N + 5))) (pcV b m b' W N ((k + 1) % (N + 5))) = edge (pcV b m b' W N k) (pcV b m b' W N (k + 1)) :=
    fun k hk => by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold bdry
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk => h k (Finset.mem_range.1 hk)]
  rw [show N + 4 = (N + 1) + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have e1 : ∑ k ∈ Finset.range (N + 1), edge (pcV b m b' W N (k + 1 + 1 + 1)) (pcV b m b' W N (k + 1 + 1 + 1 + 1))
      = -∑ k ∈ Finset.range (N + 1), edge (W k) (W (k + 1)) := by
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    show edge (W (N + 1 - (N + 1 - 1 - k))) (W (N + 1 - (N + 1 - 1 - k + 1))) = _
    rw [show N + 1 - (N + 1 - 1 - k) = k + 1 by omega, show N + 1 - (N + 1 - 1 - k + 1) = k by omega]
    exact edge_swap _ _
  beta_reduce
  rw [e1, Nat.mod_eq_of_lt (show N + 1 + 3 < N + 5 by omega), show N + 1 + 3 + 1 = N + 5 by ring, Nat.mod_self]
  have e2 : pcV b m b' W N (N + 1 + 3) = W 0 := by show W (N + 1 - (N + 1)) = W 0; rw [Nat.sub_self]
  rw [e2]
  show -_ + edge b' (W (N + 1 - 0)) + edge m b' + edge b m + edge (W 0) b = _
  rw [Nat.sub_zero]; abel

end RoundLean.Assembly.Heads
