/-
Complements to the main statement, for the reader who wants to be sure that the definitions of `Statement.lean` say what they should:
the two radii are a true minimum and a true maximum; `γ*` is determined by its two equations, its first digits, and its relation to the
formulas of Damian and O'Rourke; and an equivalent form of the main statement for every square, without `⨆` and `sInf`.
-/
import RoundLean.Main

open Metric Set
namespace RoundLean

/-! ### 1. the radii are a true minimum and a true maximum -/

/-- For a convex piece, `outRadius` is the smallest radius of a disk that contains it, `inRadius` is the largest radius of a disk that it
contains, and `inRadius` is positive (so the quotient `aspect` is not a division by zero). -/
theorem radii {P : Set ℂ} (h : IsConvexPiece P) :
    0 < inRadius P ∧ IsLeast {R : ℝ | ∃ o, P ⊆ closedBall o R} (outRadius P) ∧
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ P} (inRadius P) := by
  obtain ⟨c₀, o₀, r₀, R₀, hr₀, h1, h2⟩ := h.disks
  refine ⟨h.inRadius_pos, ⟨h.exists_outer, ?_⟩, ⟨⟨h.inRadius_pos.le, h.exists_inner⟩, ?_⟩⟩
  · rintro R ⟨o, ho⟩
    exact (radii_of_disks hr₀ h1 ho).2
  · rintro r ⟨hr, c, hc⟩
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]; exact h.inRadius_pos.le
    · exact (radii_of_disks h0 hc h2).1

/-- there is no partition of the unit square into 0 pieces -/
theorem no_zero (P : Fin 0 → Set ℂ) : ¬ IsConvexPartition P unitSquare := by
  intro h
  have h0 : (0 : ℂ) ∈ unitSquare := by simp [unitSquare]
  rw [← h.cover] at h0
  simp at h0

/-! ### 2. the constant -/

/-- `γ*` is the only number `γ` that satisfies `γ = (1 + tan (θ/2)) / √2 = 1/4 + 1/sin² θ` for some `θ` in `(0, π/2]` -/
theorem gammaStar_unique {γ θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) (h2 : γ = (1 + Real.tan (θ / 2)) / √2)
    (h3 : γ = 1 / 4 + 1 / Real.sin θ ^ 2) : γ = gammaStar := by
  have h := existsUnique_thetaStar.unique ⟨⟨h0, h1⟩, by rw [← h2, h3]; rfl⟩ thetaStar_spec
  rw [h3, h]; rfl

/-- the first digits of `γ*` -/
theorem gammaStar_digits : gammaStar ∈ Ioo (1.28868 : ℝ) 1.28869 := by
  have a2 : √2 < (1.41421357:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a3 : (1.41421356:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 := gammaStar_eq'
  have h3 := gammaStar_eq
  have hsq := sStar_sq
  have hs := sStar_pos
  have hk := kStar_nonneg
  have hg := gammaStar_mem
  have e : sStar = gammaStar * √2 - 1 + kStar := by linarith
  constructor
  · by_contra h
    have h := not_lt.1 h
    have k1 : kStar ≤ 0.196673 := by
      by_contra h9; have h9 := not_le.1 h9; nlinarith
    have m : gammaStar * √2 ≤ 1.28868 * 1.41421357 :=
      mul_le_mul h a2.le (by positivity) (by norm_num)
    nlinarith
  · by_contra h
    have h := not_lt.1 h
    have k1 : (0.19669:ℝ) ≤ kStar := by
      by_contra h9; have h9 := not_le.1 h9; nlinarith
    have m : 1.28869 * 1.41421356 ≤ gammaStar * √2 :=
      mul_le_mul h a3.le (by norm_num) (by linarith [hg.1])
    nlinarith

/-- `F θ` is the number `R_B` of Lemma 14 of Damian and O'Rourke: with `x = xₒ`, `y = yₒ` and inner radius 1, `√(x² + y²) = F θ` -/
theorem damian_orourke_radius {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) :
    let x := (1 / Real.tan (θ / 2) + Real.tan (θ / 2)) / 2
    let y := (4 * x ^ 2 - 1) / 4
    √(x ^ 2 + y ^ 2) = F θ := by
  intro x y
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hx : x = 1 / Real.sin θ := by
    simp only [x]; rw [Real.tan_eq_sin_div_cos, e]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hF : F θ = 1 / 4 + x ^ 2 := by unfold F; rw [hx]; ring
  rw [hF, show x ^ 2 + y ^ 2 = (1 / 4 + x ^ 2) ^ 2 by simp only [y]; ring]
  exact Real.sqrt_sq (by positivity)

/-! ### 3. every square, without `⨆` and `sInf` -/

/-- the largest ratios of the finite convex partitions of `S`; `IsGreatest` = the maximum over the pieces, so no default values -/
def ratios (S : Set ℂ) : Set ℝ :=
  {γ | ∃ (n : ℕ) (P : Fin n → Set ℂ), IsConvexPartition P S ∧ IsGreatest (range fun i => aspect (P i)) γ}

/-- the square with the corner `b` and the side vector `a` (any size, any direction) -/
def square (a b : ℂ) : Set ℂ := (fun z => a * z + b) '' unitSquare

open Assembly in
/-- the possible ratios are the same for all squares -/
theorem ratios_square {a : ℂ} (ha : a ≠ 0) (b : ℂ) : ratios (square a b) = ratios unitSquare := by
  have key : ∀ (S : Set ℂ) (α β : ℂ), α ≠ 0 → ratios S ⊆ ratios ((fun z => α * z + β) '' S) := by
    rintro S α β hα γ ⟨n, P, h, hγ⟩
    refine ⟨n, _, image_partition h hα β, ?_⟩
    simpa only [(sim_affine hα).aspect] using hγ
  refine subset_antisymm ?_ (key _ _ _ ha)
  have h := key (square a b) a⁻¹ (-(a⁻¹ * b)) (inv_ne_zero ha)
  have e : (fun z => a⁻¹ * z + -(a⁻¹ * b)) '' square a b = unitSquare := by
    unfold square
    rw [image_image]
    convert image_id _ using 2
    ext z; simp only [id]; field_simp; ring
  rwa [e] at h

/-- `MainStatement` gives, for every square: `γ*` is the greatest lower bound of the ratios and is not one of them -/
theorem every_square (hM : MainStatement) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsGLB (ratios (square a b)) gammaStar ∧ gammaStar ∉ ratios (square a b) := by
  rw [ratios_square ha]
  obtain ⟨h1, h2, -⟩ := hM
  have low : ∀ γ ∈ ratios unitSquare, gammaStar < γ := by
    rintro γ ⟨n, P, hP, hγ⟩
    have := h1 n P hP
    rwa [show ⨆ i, aspect (P i) = γ from hγ.csSup_eq] at this
  refine ⟨⟨fun γ hγ => (low γ hγ).le, fun g hg => le_of_forall_pos_lt_add fun ε hε => ?_⟩, fun h => (low _ h).false⟩
  obtain ⟨n, P, hP, hlt⟩ := h2 ε hε
  have hn : Nonempty (Fin n) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact (no_zero P hP).elim
    · exact ⟨⟨0, h0⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => aspect (P i))
  rw [← hi] at hlt
  refine (hg ⟨n, P, hP, ⟨i, rfl⟩, ?_⟩).trans_lt hlt
  rintro _ ⟨j, rfl⟩
  show aspect (P j) ≤ aspect (P i)
  rw [hi]
  exact le_ciSup (Set.finite_range fun i => aspect (P i)).bddAbove j

/-- and nothing is lost: it is equivalent -/
theorem every_square_iff : MainStatement ↔
    ∀ a b : ℂ, a ≠ 0 → IsGLB (ratios (square a b)) gammaStar ∧ gammaStar ∉ ratios (square a b) := by
  refine ⟨fun h a b ha => every_square h ha b, fun h => Assembly.main_of fun ε hε => ?_⟩
  have h := (h 1 0 one_ne_zero).1
  rw [ratios_square one_ne_zero] at h
  obtain ⟨γ, ⟨n, P, hP, hγ⟩, -, hlt⟩ := h.exists_between (show gammaStar < gammaStar + ε by linarith)
  exact ⟨n, P, hP, fun i => (hγ.2 ⟨i, rfl⟩).trans_lt hlt⟩

/-- **Theorem 1 for every square**: `γ*` is the greatest lower bound of the largest ratios of the finite convex partitions, and no finite
convex partition attains it -/
theorem main_every_square {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsGLB (ratios (square a b)) gammaStar ∧ gammaStar ∉ ratios (square a b) :=
  every_square main ha b

end RoundLean
