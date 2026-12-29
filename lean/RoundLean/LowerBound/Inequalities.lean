/-
The inequalities between real numbers behind the three lemmas of the lower bound (Section 2 of the paper).
The inscribed disk has radius 1; `k = cot θ`, `S = csc θ`.
-/
import RoundLean.LowerBound.Constant

open Real

namespace RoundLean

theorem cs_le {a b c d A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h1 : a ^ 2 + b ^ 2 ≤ A ^ 2)
    (h2 : c ^ 2 + d ^ 2 = C ^ 2) : a * c + b * d ≤ A * C := by
  apply le_of_sq _ (mul_nonneg hA hC)
  have h3 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rw [mul_pow, ← h2]
  exact h3.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

theorem cs_lt {a b c d A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (h1 : a ^ 2 + b ^ 2 < A ^ 2)
    (h2 : c ^ 2 + d ^ 2 = C ^ 2) : a * c + b * d < A * C := by
  have h3 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have h4 : (a * c + b * d) ^ 2 < (A * C) ^ 2 := by
    rw [mul_pow]
    rw [h2] at h3
    exact h3.trans_lt (mul_lt_mul_of_pos_right h1 (by positivity))
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hA hC.le) h4

theorem lt_root {k S : ℝ} (hS : 0 < S) (hS2 : S ^ 2 = 1 + k ^ 2) : k < S := by
  by_contra h
  nlinarith [not_lt.1 h]

/-- `√(1+λ²) - λ y` decreases in `λ` for `y ≥ 1` -/
theorem sqrt_sub_strictMono {l k y S T : ℝ} (hS : 0 < S) (hS2 : S ^ 2 = 1 + k ^ 2) (hT : 0 < T)
    (hT2 : T ^ 2 = 1 + l ^ 2) (hy : 1 ≤ y) (hl : l < k) : S - k * y < T - l * y := by
  have h3 := lt_root hS hS2
  have h4 := lt_root hT hT2
  have h1 : S - T < k - l := by
    by_contra h
    have h := not_lt.1 h
    have h2 : (S - T) * (S + T) = (k - l) * (k + l) := by linear_combination hS2 - hT2
    have h5 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ S + T)
    have h6 := mul_pos (sub_pos.2 hl) (by linarith : 0 < (S + T) - (k + l))
    linarith
  linarith [mul_nonneg (sub_nonneg.2 hl.le) (sub_nonneg.2 hy)]

theorem sqrt_sub_mono {l k y S T : ℝ} (hS : 0 < S) (hS2 : S ^ 2 = 1 + k ^ 2) (hT : 0 < T)
    (hT2 : T ^ 2 = 1 + l ^ 2) (hy : 1 ≤ y) (hl : l ≤ k) : S - k * y ≤ T - l * y := by
  rcases hl.lt_or_eq with h | rfl
  · exact (sqrt_sub_strictMono hS hS2 hT hT2 hy h).le
  · have : S ≤ T := le_of_sq (by rw [hS2, hT2]) hT.le
    linarith

/-- Lemma "side piece" of the paper (its core), with a strict third inequality -/
theorem side_core {k S l T x y w ξ h R : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 0.205) (hS : 0 < S)
    (hS2 : S ^ 2 = 1 + k ^ 2) (hT : 0 < T) (hT2 : T ^ 2 = 1 + l ^ 2) (hl : l ≤ k) (hy : 1 ≤ y)
    (hx : k * y + S ≤ x) (hw : T - l * y ≤ w - x) (hR : 1 ≤ R)
    (h1 : ξ ^ 2 + h ^ 2 ≤ R ^ 2) (h2 : (w - ξ) ^ 2 + h ^ 2 ≤ R ^ 2)
    (h3 : (x - ξ) ^ 2 + (y - h) ^ 2 < (R - 1) ^ 2) : 5 / 4 + k ^ 2 < R := by
  have hw2 : 2 * S ≤ w := by linarith [sqrt_sub_mono hS hS2 hT hT2 hy hl]
  have hS1 : 1 ≤ S := le_of_sq (by nlinarith) hS.le
  have hkk : k ^ 2 ≤ 0.0421 := by nlinarith
  -- the three supporting inequalities
  have c1 := cs_le (c := S) (d := k ^ 2 + 3 / 4) (C := k ^ 2 + 5 / 4) (by linarith) (by positivity) h1
    (by rw [hS2]; ring)
  have c2 := cs_le (c := S) (d := k ^ 2 + 3 / 4) (C := k ^ 2 + 5 / 4) (by linarith) (by positivity) h2
    (by rw [hS2]; ring)
  have c3 := cs_lt (c := k) (d := 1 / 4 - k ^ 2) (C := k ^ 2 + 1 / 4) (by linarith) (by positivity) h3
    (by ring)
  -- the multipliers
  obtain ⟨u, hu⟩ : ∃ u, u * S = k := ⟨k / S, by field_simp⟩
  have hu0 : 0 ≤ u := by
    by_contra h; nlinarith [not_le.1 h]
  have huk : u ≤ k := by nlinarith
  obtain ⟨L1, hL1⟩ : ∃ L, L = (1 / 4 - k ^ 2) + (k ^ 2 + 3 / 4) * u := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L, L = (1 / 4 - k ^ 2) - (k ^ 2 + 3 / 4) * u := ⟨_, rfl⟩
  have p1 : 0 ≤ L1 := by rw [hL1]; nlinarith [mul_nonneg (by positivity : 0 ≤ k ^ 2 + 3 / 4) hu0]
  have p2 : 0 ≤ L2 := by
    have : (k ^ 2 + 3 / 4) * u ≤ 0.7921 * 0.205 := mul_le_mul (by linarith) (by linarith) hu0 (by norm_num)
    rw [hL2]; norm_num at this hkk ⊢; linarith
  have q1 := mul_le_mul_of_nonneg_left c1 p1
  have q2 := mul_le_mul_of_nonneg_left c2 p2
  have q3 := mul_lt_mul_of_pos_left c3 (by positivity : 0 < 2 * (k ^ 2 + 3 / 4))
  -- the coefficients of `ξ` and `h` vanish
  have e1 : L1 * (ξ * S + h * (k ^ 2 + 3 / 4)) + L2 * ((w - ξ) * S + h * (k ^ 2 + 3 / 4))
      + 2 * (k ^ 2 + 3 / 4) * ((x - ξ) * k + (y - h) * (1 / 4 - k ^ 2))
      = L2 * S * w + 2 * (k ^ 2 + 3 / 4) * (x * k + y * (1 / 4 - k ^ 2)) := by
    have : (L1 - L2) * S = 2 * (k ^ 2 + 3 / 4) * k := by
      rw [hL1, hL2]; linear_combination 2 * (k ^ 2 + 3 / 4) * hu
    have h5 : L1 + L2 = 2 * (1 / 4 - k ^ 2) := by rw [hL1, hL2]; ring
    linear_combination ξ * this + h * (k ^ 2 + 3 / 4) * h5
  have e2 : L1 * (R * (k ^ 2 + 5 / 4)) + L2 * (R * (k ^ 2 + 5 / 4))
      + 2 * (k ^ 2 + 3 / 4) * ((R - 1) * (k ^ 2 + 1 / 4)) = R - 2 * (k ^ 2 + 3 / 4) * (k ^ 2 + 1 / 4) := by
    rw [hL1, hL2]; ring
  -- insert the smallest values of `w`, `x`, `y`
  have r1 : L2 * S * (2 * S) ≤ L2 * S * w := mul_le_mul_of_nonneg_left hw2 (by positivity)
  have r2 : k * (k + S) ≤ k * x := mul_le_mul_of_nonneg_left (by nlinarith) hk0
  have r3 : 1 / 4 - k ^ 2 ≤ y * (1 / 4 - k ^ 2) := by nlinarith
  have r4 : 2 * (k ^ 2 + 3 / 4) * (k * (k + S) + (1 / 4 - k ^ 2))
      ≤ 2 * (k ^ 2 + 3 / 4) * (x * k + y * (1 / 4 - k ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : L2 * S * (2 * S) + 2 * (k ^ 2 + 3 / 4) * (k * (k + S) + (1 / 4 - k ^ 2))
      = 5 / 4 + k ^ 2 - 2 * (k ^ 2 + 3 / 4) * (k ^ 2 + 1 / 4) := by
    rw [hL2]
    linear_combination (2 * (1 / 4 - k ^ 2)) * hS2 - 2 * (k ^ 2 + 3 / 4) * S * hu
  linarith

/-- Lemma "one angle" of the paper, for an angle with cotangent at least 0.205 -/
theorem angle_core {k S x y R : ℝ} (hk1 : 0.205 ≤ k) (hS : 0 < S)
    (hS2 : S ^ 2 = 1 + k ^ 2) (hy : 1 ≤ y) (hx : k * y + S ≤ x)
    (h1 : √(x ^ 2 + y ^ 2) + 1 ≤ 2 * R) : (1.2887 : ℝ) < R := by
  have hS1 : (1.0205:ℝ) ≤ S := le_of_sq (by nlinarith) hS.le
  have hx1 : (1.2255:ℝ) ≤ x := by nlinarith
  have h2 : (1.581:ℝ) ≤ √(x ^ 2 + y ^ 2) := by
    apply le_sqrt_of_sq_le
    nlinarith
  linarith

/-- Lemma "corner piece" of the paper, for the cotangent `kStar` -/
theorem corner_core {l T l' T' x y β β' R : ℝ} (hT : 0 < T) (hT2 : T ^ 2 = 1 + l ^ 2) (hl : l < kStar)
    (hT' : 0 < T') (hT2' : T' ^ 2 = 1 + l' ^ 2) (hl' : l' < kStar) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h1 : T - l * y ≤ β - x) (h2 : T' - l' * x ≤ β' - y) (hR : 0 ≤ R)
    (h3 : β ^ 2 + β' ^ 2 ≤ (2 * R) ^ 2) : gammaStar < R := by
  have a1 := sqrt_sub_strictMono sStar_pos sStar_sq hT hT2 hy hl
  have a2 := sqrt_sub_strictMono sStar_pos sStar_sq hT' hT2' hx hl'
  have hk := kStar_lt
  have a3 : 2 * (1 + (sStar - kStar)) < β + β' := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - kStar) (by linarith : 0 ≤ x + y - 2)]
  have h2' : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have a4 : β + β' ≤ 2 * R * √2 := by
    apply le_of_sq _ (by positivity)
    rw [mul_pow, h2']
    nlinarith [sq_nonneg (β - β')]
  rw [← gammaStar_eq'] at a3
  have h0 : 0 < √2 := by positivity
  by_contra h
  nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) h0.le]

end RoundLean
