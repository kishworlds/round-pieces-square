/-
The Riemann map of the region inside a star-shaped polygon, with its boundary values: `RegionStmt → BdryMapStmt` (the statements are in
`Assembly/Steps.lean`).
-/
import Mathlib.Topology.Algebra.Order.Floor
import RoundLean.Assembly.Steps
import RoundLean.ConformalMap.RiemannMapping

open Metric Set Filter Topology

namespace RoundLean.Assembly

/-! ### the polygon as a curve -/

theorem pl_add (v : ℕ → ℂ) (k : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : pl v (k + s) = v k + (s : ℂ) * dirOut v k := by
  have hf : ⌊(k : ℝ) + s⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  unfold pl
  rw [hf, add_sub_cancel_left]

theorem pl_nat (v : ℕ → ℂ) (k : ℕ) : pl v k = v k := by
  have := pl_add v k le_rfl one_pos
  simpa using this

/-- the part of the edge `k` that has been run through at the time `t`, between 0 and 1 -/
noncomputable def part (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t - k))

/-- `pl v` on `[0, N)` as a sum of continuous functions -/
theorem pl_eq_sum (v : ℕ → ℂ) {N : ℕ} {t : ℝ} (h0 : 0 ≤ t) (hN : t < N) :
    pl v t = v 0 + ∑ k ∈ Finset.range N, (part k t : ℂ) * dirOut v k := by
  set m := ⌊t⌋₊ with hm
  have h1 : (m : ℝ) ≤ t := Nat.floor_le h0
  have h2 : t < m + 1 := Nat.lt_floor_add_one t
  have hmN : m < N := by
    have : (m : ℝ) < N := h1.trans_lt hN
    exact_mod_cast this
  obtain ⟨r, rfl⟩ : ∃ r, N = m + 1 + r := ⟨N - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have e1 : ∑ k ∈ Finset.range m, (part k t : ℂ) * dirOut v k = v m - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h3 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hk
    have h4 : part k t = 1 := by unfold part; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [h4, Complex.ofReal_one, one_mul, dirOut]
  have e2 : part m t = t - m := by unfold part; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have e3 : ∑ k ∈ Finset.range r, (part (m + 1 + k) t : ℂ) * dirOut v (m + 1 + k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h4 : part (m + 1 + k) t = 0 := by
      unfold part
      have h5 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [h4, Complex.ofReal_zero, zero_mul]
  rw [e1, e2, e3]
  unfold pl
  rw [← hm]
  ring

theorem pl_continuousOn (v : ℕ → ℂ) (n : ℕ) : ContinuousOn (pl v) (Icc 0 (n : ℝ)) := by
  have h : ContinuousOn (fun t => v 0 + ∑ k ∈ Finset.range (n + 1), (part k t : ℂ) * dirOut v k) (Icc 0 (n : ℝ)) := by
    refine Continuous.continuousOn (continuous_const.add (continuous_finsetSum _ fun k _ => ?_))
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    unfold part
    fun_prop
  refine h.congr fun t ht => pl_eq_sum v ht.1 ?_
  push_cast
  linarith [ht.2]

/-- the closed polygon as a periodic curve on the whole line -/
noncomputable def plPer (n : ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ := pl v (n * Int.fract (t / n))

theorem plPer_add {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) (t : ℝ) : plPer n v (t + n) = plPer n v t := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold plPer
  rw [add_div, div_self h, Int.fract_add_one]

theorem plPer_eq {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) n) : plPer n v t = pl v t := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  unfold plPer
  rw [Int.fract_eq_self.2 ⟨div_nonneg ht.1 h.le, (div_lt_one h).2 ht.2⟩, mul_div_cancel₀ _ h.ne']

/-- the polygon is a `BoundaryLoop` of its region -/
theorem loop_of_region (hR : RegionStmt) {n : ℕ} {v : ℕ → ℂ} (hv : StarPoly n v) : BoundaryLoop (region n v) (plPer n v) n := by
  obtain ⟨-, -, -, -, -, hfr, hinj, -, hside⟩ := hR n v hv
  have hn : 0 < n := by have := hv.three; omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hv.three
  have hfract : ∀ t : ℝ, (n : ℝ) * Int.fract (t / n) ∈ Ico (0:ℝ) n := fun t =>
    ⟨mul_nonneg hnR.le (Int.fract_nonneg _), by
      have := mul_lt_mul_of_pos_left (Int.fract_lt_one (t / n)) hnR
      rwa [mul_one] at this⟩
  refine ⟨hnR, ?_, plPer_add hn v, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun u : ℝ => pl v (n * u)) (Icc 0 1) := by
      refine (pl_continuousOn v n).comp (by fun_prop) fun u hu => ⟨mul_nonneg hnR.le hu.1, ?_⟩
      have := mul_le_mul_of_nonneg_left hu.2 hnR.le
      rwa [mul_one] at this
    have h2 : (fun u : ℝ => pl v (n * u)) 0 = (fun u : ℝ => pl v (n * u)) 1 := by
      have a := pl_nat v 0
      have b := pl_nat v n
      have c := hv.per 0
      rw [zero_add] at c
      simp only [mul_zero, mul_one]
      rw [Nat.cast_zero] at a
      rw [a, b, c]
    exact (h1.comp_fract'' h2).comp (continuous_id.div_const (n : ℝ))
  · intro t ht t' ht' heq
    rw [plPer_eq hn v ht, plPer_eq hn v ht'] at heq
    exact hinj ht ht' heq
  · intro t
    rw [hfr]
    exact mem_image_of_mem _ (hfract t)
  · -- at the middle of the first edge
    obtain ⟨ρ, hs⟩ := hside 0 hn (1 / 2) (by norm_num) (by norm_num)
    have e0 : plPer n v (1 / 2) = pl v ((0:ℕ) + 1 / 2) := by
      rw [plPer_eq hn v ⟨by norm_num, by linarith⟩]; simp
    refine ⟨1 / 2, dirOut v 0, 1, ρ, by rw [e0]; exact hs, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    refine ⟨t - 1 / 2, by linarith [ht.1], ?_⟩
    have e1 : plPer n v t = v 0 + (t : ℂ) * dirOut v 0 := by
      rw [plPer_eq hn v ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have := pl_add v 0 (s := t) (by linarith [ht.1]) ht.2
      simpa using this
    have e2 := pl_add v 0 (s := 1 / 2) (by norm_num) (by norm_num)
    rw [e0, e1, e2]
    unfold sec
    rw [Complex.ofReal_one, Complex.cpow_one]
    push_cast; ring

/-! ### the output -/

theorem cay_eq_circ (x : ℝ) : cay x = circ (ang x) := by
  have h := RoundLean.DiskBij.cay_tan (ψ := Real.arctan x) (Real.cos_arctan_pos x).ne'
  rw [Real.tan_arctan] at h
  rw [h, circ, ang]
  have : ((Real.pi + 2 * Real.arctan x : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + ((2 * Real.arctan x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

theorem ang_tan {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) : ang (Real.tan ((φ - Real.pi) / 2)) = φ := by
  unfold ang
  rw [Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- `BdryMapStmt`, from `RegionStmt` -/
theorem bdryMap_of_region (hR : RegionStmt) : BdryMapStmt := by
  intro n v hv
  have hpi := Real.pi_pos
  have hn : 0 < n := by have := hv.three; omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hγ := loop_of_region hR hv
  obtain ⟨h1, h2, h3, h4, hD, -⟩ := hR n v hv
  set Q := region n v with hQ
  set γ := plPer n v with hγdef
  -- the map, turned so that the middle of the last edge goes to 1
  obtain ⟨f₀, f1, f2, -⟩ := riemann_starConvex h1 h2 h3 ⟨0, h4⟩
  set t₁ : ℝ := n - 1 / 2 with ht₁
  obtain ⟨f, hf, hf1⟩ := (DiskBij.mk h1 f1 f2).exists_normalized hD (hγ.mem t₁)
  obtain ⟨θ, hθc, hθ, hper, hθγ⟩ := hf.exists_angle hD hγ
  -- the angle, counted from the point 1
  set φ : ℝ → ℝ := fun t => θ t - θ t₁ with hφ
  have hφm : StrictMono φ := fun a b hab => by simp only [hφ]; linarith [hθ hab]
  have hφc : Continuous φ := hθc.sub continuous_const
  have hφ0 : φ t₁ = 0 := by simp only [hφ, sub_self]
  have hφn : ∀ t, φ (t + n) = φ t + 2 * Real.pi := fun t => by simp only [hφ]; rw [hper]; ring
  have hval : ∀ t, bext Q f (γ t) = circ (φ t) := by
    intro t
    have e : ((φ t : ℝ) : ℂ) * Complex.I = θ t * Complex.I - θ t₁ * Complex.I := by simp only [hφ]; push_cast; ring
    rw [circ, e, Complex.exp_sub, ← hθγ, ← hθγ, hf1, div_one]
  -- the vertices, one period later
  have hvert : ∀ k < n, γ ((k : ℝ) + n) = v k := by
    intro k hk
    have hk' : (k : ℝ) < n := by exact_mod_cast hk
    rw [hγdef, plPer_add hn, plPer_eq hn v ⟨Nat.cast_nonneg k, hk'⟩, pl_nat]
  have hrange : ∀ k < n, 0 < φ ((k : ℝ) + n) ∧ φ ((k : ℝ) + n) < 2 * Real.pi := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have a1 := hφm (show t₁ < (k : ℝ) + n by rw [ht₁]; linarith)
    have a2 := hφm (show (k : ℝ) + n < t₁ + n by rw [ht₁]; linarith)
    rw [hφ0] at a1
    rw [hφn t₁, hφ0, zero_add] at a2
    exact ⟨a1, a2⟩
  set ξ : ℕ → ℝ := fun k => Real.tan ((φ ((k : ℝ) + n) - Real.pi) / 2) with hξ
  have hang : ∀ k < n, ang (ξ k) = φ ((k : ℝ) + n) := fun k hk => ang_tan (hrange k hk).1 (hrange k hk).2
  have hang0 : ang (ξ 0) = φ n := by rw [hang 0 hn, Nat.cast_zero, zero_add]
  -- the inverse of the angle on one period
  have hsurj : ∀ y ∈ Icc (φ n) (φ n + 2 * Real.pi), ∃ t ∈ Icc (n : ℝ) (n + n), φ t = y := by
    intro y hy
    rw [← hφn] at hy
    exact intermediate_value_Icc (by linarith) hφc.continuousOn hy
  choose! g hg hgφ using hsurj
  have hgval : ∀ t ∈ Icc (n : ℝ) (n + n), g (φ t) = t := by
    intro t ht
    have hm : φ t ∈ Icc (φ n) (φ n + 2 * Real.pi) := ⟨hφm.monotone ht.1, by rw [← hφn]; exact hφm.monotone ht.2⟩
    exact hφm.injective (hgφ _ hm)
  refine ⟨f, ξ, hf, hD, fun k hk => ?_, fun k hk => ?_, ⟨1 / 2, by norm_num, by norm_num, ?_⟩,
    fun y => g y - n, ?_, fun k hk => ?_, ?_, ?_⟩
  · have a1 : ang (ξ k) < ang (ξ (k + 1)) := by
      rw [hang k (by omega), hang (k + 1) hk]
      apply hφm; push_cast; linarith
    unfold ang at a1
    exact Real.arctan_strictMono.lt_iff_lt.1 (by linarith)
  · rw [cay_eq_circ, hang k hk, ← hval, hvert k hk]
  · have e : pl v (((n - 1 : ℕ) : ℝ) + 1 / 2) = γ t₁ := by
      have e1 : ((n - 1 : ℕ) : ℝ) + 1 / 2 = t₁ := by rw [Nat.cast_sub hn, ht₁]; push_cast; ring
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [e1, hγdef, plPer_eq hn v ⟨by rw [ht₁]; linarith, by rw [ht₁]; linarith⟩]
    rw [e, hf1]
  · rw [hang0]
    intro y hy y' hy' hlt
    have : g y < g y' := by
      rw [← hgφ y hy, ← hgφ y' hy'] at hlt
      exact hφm.lt_iff_lt.1 hlt
    show g y - n < g y' - n
    linarith
  · have hk' : (k : ℝ) < n := by exact_mod_cast hk
    show g (ang (ξ k)) - n = k
    rw [hang k hk, hgval _ ⟨by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)], by linarith⟩]
    ring
  · show g (ang (ξ 0) + 2 * Real.pi) - n = n
    rw [hang0, ← hφn, hgval _ ⟨by linarith, le_rfl⟩]
    ring
  · rw [hang0]
    intro y hy
    show binv Q f (circ y) = pl v (g y - n)
    have hm := hg y hy
    have e1 : binv Q f (circ y) = γ (g y) := by
      conv_lhs => rw [← hgφ y hy]
      rw [← hval, hf.binv_bext hD (hγ.mem _).1]
    have e2 : γ (g y) = γ (g y - n) := by
      have := hγ.per (g y - n)
      rwa [sub_add_cancel] at this
    rw [e1, e2]
    rcases hm.2.lt_or_eq with h5 | h5
    · exact plPer_eq hn v ⟨by linarith [hm.1], by linarith⟩
    · have e3 : g y - n = 0 + n := by rw [h5]; ring
      have a := pl_nat v 0
      have b := pl_nat v n
      have c := hv.per 0
      rw [Nat.cast_zero] at a
      rw [zero_add] at c
      rw [e3, hγdef, plPer_add hn, plPer_eq hn v ⟨le_rfl, hnR⟩, zero_add, a, b, c]

end RoundLean.Assembly
