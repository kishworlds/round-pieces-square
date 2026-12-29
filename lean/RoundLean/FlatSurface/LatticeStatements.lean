/-
The statements `DevelStmt`, `ClosingStmt`, `LatticeStmt` of `Assembly/Steps.lean`, proved.
-/
import RoundLean.Assembly.Steps
import RoundLean.FlatSurface.Development
import RoundLean.FlatSurface.LatticePoint

open Set Filter Topology ComplexConjugate MeasureTheory

namespace RoundLean.Assembly

variable {K : ℕ} {p : Par K}

theorem nodeA_eq (p : Par K) (k : ℕ) : nodeA p k = Surface.vert p k := by cases k <;> rfl

theorem band_eq (hp : Surface.IsParam p) {k : ℕ} (hk : k ≤ K + 1) : band (nodeA p) (K + 1) k = Surface.stripT p k := by
  have hs : ∀ l, (h : l < K + 1) → nodeA p (l + 1) = p.2.1 ⟨l, h⟩ := fun l h => dite_eq_left h
  have h0 : (nodeA p 0).im = 0 := Complex.ofReal_im _
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases k with _ | k
      · rwa [h0] at h1
      · rw [hs k (by omega)] at h1; exact (hp.pos _).le.trans h1
    · rcases k with _ | k
      · exact absurd h (Nat.not_lt_zero _)
      · rw [hs k (by omega)] at h1
        exact (hp.a.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 h))).trans h1
    · have hkK : k < K + 1 := lt_of_le_of_lt h l.2
      have h3 := h2 hkK
      rw [hs k hkK] at h3
      exact h3.trans (hp.a.monotone (Fin.le_def.2 h))
  · intro h
    refine ⟨?_, fun hkK => ?_⟩
    · rcases k with _ | k
      · rw [h0]; exact h.1
      · rw [hs k (by omega)]; exact (h.2 ⟨k, by omega⟩).1 (Nat.lt_succ_self k)
    · rw [hs k hkK]; exact (h.2 ⟨k, hkK⟩).2 le_rfl

theorem Gk_step (p : Par K) {k : ℕ} (hk : k ≤ K) : Gk p k (nodeA p (k + 1)) = Surface.stepN p k := by
  rcases k with _ | k
  · rfl
  · have h1 : k < K := by omega
    have h2 : k < K + 1 := by omega
    have h3 : k + 1 < K + 1 := by omega
    simp only [Gk, nodeA, Surface.stepN, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, Surface.stepJ]
    rfl

theorem wallInf_eq (p : Par K) : wallInf p = Surface.wallInf p := by
  rw [wallInf, Surface.wallInf, integral_Iic_eq_integral_Iio]

/-- **the functions `f_k` form a development** (`DevelStmt`) -/
theorem devel : DevelStmt := by
  intro K p hp
  have hs : ∀ l, (h : l < K + 1) → nodeA p (l + 1) = p.2.1 ⟨l, h⟩ := fun l h => dite_eq_left h
  have mem : ∀ k ≤ K + 1, nodeA p k ∈ Surface.stripT p k := fun k hk => by rw [nodeA_eq]; exact Surface.vert_mem hp hk
  refine ⟨Complex.ofReal_im _, fun k hk => ?_, fun k hk => ?_, fun k hk z hz hz0 => ?_, fun k hk z hz hre => ?_, fun k hk z hz hre => ?_,
    fun k hk z hz w hw => ?_, fun k _ => ?_⟩
  · rcases k with _ | k
    · rw [hs 0 hk, show (nodeA p 0).im = 0 from Complex.ofReal_im _]; exact hp.pos _
    · rw [hs k (by omega), hs (k + 1) hk]; exact hp.a (Fin.lt_def.2 (Nat.lt_succ_self k))
  · rw [band_eq hp hk]
    rintro z ⟨hz, hz0⟩
    exact (Surface.fk_continuousWithinAt hp hz (Surface.ne_corner_of_im (ne_of_gt hz0))).mono inter_subset_left
  · exact Surface.fk_six p k z
  · rw [hs k hk] at hz hre
    exact Surface.fk_line_right ⟨k, hk⟩ hz hre
  · rw [hs k hk] at hz hre
    rcases hre.lt_or_eq with h | h
    · exact Surface.fk_line_left ⟨k, hk⟩ hz h
    · have hza : z = p.2.1 ⟨k, hk⟩ := Complex.ext h hz
      have h1 : Surface.fk p k z = 0 := by
        rw [Surface.fk_eq, Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (Sum.inl ⟨k, hk⟩))), mul_zero]
        simp only [Surface.fac, Surface.node, hza, sub_self, lt_irrefl, ite_false]
        rw [Surface.powDn, map_zero, Complex.zero_cpow (by norm_num), map_zero]
      have h2 := Surface.fk_line_right (p := p) ⟨k, hk⟩ hz h.ge
      rw [show Surface.fk p (k + 1) z = Surface.fk p k z from h2, h1, mul_zero]
  · rw [band_eq hp hk] at hz hw
    obtain ⟨Φ, hΦ⟩ := Surface.exists_prim hp k (g := fun _ => 1) (differentiable_const _)
    have h1 : ∀ y ∈ Surface.stripT p k, Gk p k y = Φ y - Φ (nodeA p k) := fun y hy => hΦ.segment_all hp (mem k hk) hy
    rw [h1 w hw, h1 z hz, hΦ.segment_all hp hz hw]
    ring
  · simp [Gk]

/-- **the closing relation** (`ClosingStmt`) -/
theorem closing : ClosingStmt := by
  intro K p hp
  obtain ⟨h1, h2, h3⟩ := Surface.closing hp
  refine ⟨h1, h2.mono_set Iio_subset_Iic_self, ?_⟩
  rw [wallInf_eq, h3]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Gk_step p (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- **lattice parameters near every parameter** (`LatticeStmt`) -/
theorem lattice : LatticeStmt := by
  intro K p₀ hp₀ κ hκ
  obtain ⟨δ, hδ, h⟩ := Surface.exists_lattice_param hp₀ hκ
  obtain ⟨p, hp, hd, -, h1, h2, h3⟩ := h δ hδ le_rfl
  refine ⟨p, δ, hp, ⟨hδ, fun k hk => ?_, h2, by rw [wallInf_eq]; exact h3⟩, fun j => ?_, fun l => ?_⟩
  · rw [Gk_step p (Nat.lt_succ_iff.1 hk)]; exact h1 k (Nat.lt_succ_iff.1 hk)
  · rw [← Real.dist_eq]
    exact (dist_le_pi_dist p.1 p₀.1 j).trans ((le_max_left _ _).trans hd)
  · rw [← dist_eq_norm]
    exact (dist_le_pi_dist p.2.1 p₀.2.1 l).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hd))

end RoundLean.Assembly
