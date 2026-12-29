/-
Integer checks for the gadgets.  Points are pairs of integers in units of 10⁻⁹.

`Shape.ok g d s S` : for *every* polygon whose vertices are within `s·10⁻⁹` of those of `S`, strict convexity and `ratio ≤ g/d`.
`powOk` : a certified approximation of `z^((q-1)/q)` for `z = (X + Y √m i)/N`, `m ∈ {1, 3}`.
-/
import RoundLean.Polygon.Cells
import RoundLean.Gadgets.Power
import RoundLean.Gadgets.Distortion

open Metric Set

namespace RoundLean

/-! ### polygons -/

/-- a polygon with integer vertices, an inner circle `c, r`, an outer circle `o, R`, and a bound `D` of the diameter -/
structure Shape where
  p : List (ℤ × ℤ)
  c : ℤ × ℤ
  r : ℤ
  o : ℤ × ℤ
  R : ℤ
  D : ℤ

def icr (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
def id2 (a b : ℤ × ℤ) : ℤ := (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)

/-- the `i`-th vertex, cyclically -/
def Shape.v (S : Shape) (i : ℕ) : ℤ × ℤ := cg S.p (0, 0) i

def Shape.ok (g d s : ℤ) (S : Shape) : Bool :=
  Nat.ble 3 S.p.length && decide (0 ≤ s) && decide (s < S.r) && decide (0 ≤ S.D) && decide (0 ≤ S.R) && decide (0 < d)
  && decide ((S.R + s) * d ≤ g * (S.r - s))
  && (List.range S.p.length).all (fun i =>
      (List.range S.p.length).all (fun j => decide (id2 (S.v i) (S.v j) ≤ S.D * S.D)
        && (Nat.beq j i || Nat.beq j ((i + 1) % S.p.length)
          || decide (4 * s * S.D + 4 * s * s < icr (S.v i) (S.v (i + 1)) (S.v j))))
      && decide (0 ≤ icr (S.v i) (S.v (i + 1)) S.c)
      && decide (S.r * S.r * id2 (S.v (i + 1)) (S.v i) ≤ icr (S.v i) (S.v (i + 1)) S.c * icr (S.v i) (S.v (i + 1)) S.c)
      && decide (id2 (S.v i) S.o ≤ S.R * S.R))

/-- the point `(x·10⁻⁹, y·10⁻⁹)` -/
noncomputable def ipt (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / 10 ^ 9, (p.2 : ℝ) / 10 ^ 9⟩

noncomputable def Shape.pts (S : Shape) : List ℂ := S.p.map ipt

theorem cross_ipt (a b c : ℤ × ℤ) : cross (ipt a) (ipt b) (ipt c) = (icr a b c : ℝ) / (10 ^ 9) ^ 2 := by
  unfold cross ipt icr; push_cast; field_simp

theorem norm_sq_ipt (a b : ℤ × ℤ) : ‖ipt a - ipt b‖ ^ 2 = (id2 a b : ℝ) / (10 ^ 9) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, ipt, id2]
  push_cast; field_simp

theorem cg_map {α β : Type} {L : List α} (hL : 0 < L.length) (f : α → β) (d : α) (d' : β) (k : ℕ) :
    cg (L.map f) d' k = f (cg L d k) := by
  have h1 : k % L.length < L.length := Nat.mod_lt _ hL
  unfold cg
  rw [List.length_map, List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h1, List.getElem_map]

theorem Shape.poly_pts {S : Shape} (hL : 0 < S.p.length) (i : ℕ) : poly S.pts i = ipt (S.v i) := by
  unfold poly Shape.pts Shape.v; rw [cg_map hL ipt (0, 0)]

theorem norm_le_of_sq {a : ℝ} {z : ℂ} (ha : 0 ≤ a) (h : ‖z‖ ^ 2 ≤ a ^ 2) : ‖z‖ ≤ a :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).1 h

theorem Shape.ok_sound {g d s : ℤ} {S : Shape} (h : S.ok g d s = true) :
    0 < S.p.length ∧ (∀ i, ‖poly S.pts i - ipt S.o‖ ≤ (S.R : ℝ) / 10 ^ 9) ∧
    ∀ M, Close ((s : ℝ) / 10 ^ 9) S.pts M → StrictCCW M ∧ aspect (cell M) ≤ (g : ℝ) / d := by
  unfold Shape.ok at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq, List.mem_range,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hs⟩, hsr⟩, hD⟩, hR⟩, hd⟩, hγ⟩, hall⟩ := h
  have hp : 0 < S.p.length := by omega
  have hlen : S.pts.length = S.p.length := by unfold Shape.pts; simp
  have hvm : ∀ i, S.v (i % S.p.length) = S.v i := fun i => by unfold Shape.v cg; rw [Nat.mod_mod]
  have hvs : ∀ i, S.v (i % S.p.length + 1) = S.v (i + 1) := fun i => cg_mod_succ _ _ _
  have hs' : (0:ℝ) ≤ s := by exact_mod_cast hs
  have hsr' : (s:ℝ) < S.r := by exact_mod_cast hsr
  have hD' : (0:ℝ) ≤ S.D := by exact_mod_cast hD
  have hR' : (0:ℝ) ≤ S.R := by exact_mod_cast hR
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hout : ∀ i, ‖poly S.pts i - ipt S.o‖ ≤ (S.R : ℝ) / 10 ^ 9 := by
    intro i
    have h1 := (hall (i % S.p.length) (Nat.mod_lt _ hp)).2
    rw [hvm] at h1
    rw [Shape.poly_pts hp]
    apply norm_le_of_sq (by positivity)
    rw [norm_sq_ipt, div_pow]
    have h2 : (id2 (S.v i) S.o : ℝ) ≤ (S.R : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast h1
    gcongr
  refine ⟨hp, hout, fun M hM => ?_⟩
  -- the cross products
  have hΞ : ∀ i j, j % S.pts.length ≠ i % S.pts.length → j % S.pts.length ≠ (i + 1) % S.pts.length →
      ((4 * s * S.D + 4 * s * s + 1 : ℤ) : ℝ) / (10 ^ 9) ^ 2
        ≤ cross (poly S.pts i) (poly S.pts (i + 1)) (poly S.pts j) := by
    intro i j h1 h2
    rw [hlen] at h1 h2
    have h4 := ((hall (i % S.p.length) (Nat.mod_lt _ hp)).1.1.1 (j % S.p.length) (Nat.mod_lt _ hp)).2
    rw [Nat.mod_add_mod] at h4
    have h5 := h4.resolve_left (by rintro (h6 | h6); exacts [h1 h6, h2 h6])
    rw [hvm, hvs, hvm] at h5
    rw [Shape.poly_pts hp, Shape.poly_pts hp, Shape.poly_pts hp, cross_ipt]
    have h6 : ((4 * s * S.D + 4 * s * s + 1 : ℤ) : ℝ) ≤ icr (S.v i) (S.v (i + 1)) (S.v j) := by exact_mod_cast h5
    gcongr
  have hS : StrictCCW S.pts := by
    refine ⟨by rw [hlen]; exact h3, fun i j h1 h2 => lt_of_lt_of_le ?_ (hΞ i j h1 h2)⟩
    have : (0:ℝ) < ((4 * s * S.D + 4 * s * s + 1 : ℤ) : ℝ) := by push_cast; positivity
    positivity
  have hin : ∀ i, (S.r : ℝ) / 10 ^ 9 * ‖poly S.pts (i + 1) - poly S.pts i‖
      ≤ cross (poly S.pts i) (poly S.pts (i + 1)) (ipt S.c) := by
    intro i
    obtain ⟨⟨⟨_, h1⟩, h2⟩, _⟩ := hall (i % S.p.length) (Nat.mod_lt _ hp)
    rw [hvm, hvs] at h1 h2
    rw [Shape.poly_pts hp, Shape.poly_pts hp, cross_ipt]
    have hr0 : (0:ℝ) ≤ S.r := by linarith
    have h1' : (0:ℝ) ≤ icr (S.v i) (S.v (i + 1)) S.c := by exact_mod_cast h1
    have h2' : (S.r : ℝ) ^ 2 * id2 (S.v (i + 1)) (S.v i) ≤ (icr (S.v i) (S.v (i + 1)) S.c : ℝ) ^ 2 := by
      rw [pow_two, pow_two]; exact_mod_cast h2
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
    rw [mul_pow, norm_sq_ipt, div_pow, div_pow, div_mul_div_comm, ← pow_two]
    gcongr
  have hDd : ∀ i j, ‖poly S.pts i - poly S.pts j‖ ≤ (S.D : ℝ) / 10 ^ 9 := by
    intro i j
    have h1 := ((hall (i % S.p.length) (Nat.mod_lt _ hp)).1.1.1 (j % S.p.length) (Nat.mod_lt _ hp)).1
    rw [hvm, hvm] at h1
    rw [Shape.poly_pts hp, Shape.poly_pts hp]
    apply norm_le_of_sq (by positivity)
    rw [norm_sq_ipt, div_pow]
    have h2 : (id2 (S.v i) (S.v j) : ℝ) ≤ (S.D : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast h1
    gcongr
  obtain ⟨k1, k2⟩ := robust hS hM (r := (S.r : ℝ) / 10 ^ 9) (by gcongr) hin hout hDd hΞ (by
    push_cast
    rw [show 4 * ((s:ℝ) / 10 ^ 9) * ((S.D : ℝ) / 10 ^ 9) + 4 * ((s:ℝ) / 10 ^ 9) ^ 2
      = (4 * s * S.D + 4 * s * s) / (10 ^ 9) ^ 2 by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity))
  refine ⟨k1, k2.trans ?_⟩
  have h1 : (0:ℝ) < S.r - s := by linarith
  have h2 : ((S.R : ℝ) + s) * d ≤ g * (S.r - s) := by exact_mod_cast hγ
  rw [← add_div, ← sub_div, div_div_div_cancel_right₀ (by positivity), div_le_div_iff₀ h1 hd']
  exact h2

theorem close_refl {s : ℝ} (hs : 0 ≤ s) (L : List ℂ) : Close s L L := ⟨rfl, fun i => by simpa⟩

theorem Close.trans {s t : ℝ} {L M N : List ℂ} (h1 : Close s L M) (h2 : Close t M N) : Close (s + t) L N := by
  refine ⟨h2.1.trans h1.1, fun i => ?_⟩
  calc ‖poly N i - poly L i‖ = ‖(poly N i - poly M i) + (poly M i - poly L i)‖ := by congr 1; ring
    _ ≤ s + t := (norm_add_le _ _).trans (by linarith [h1.2 i, h2.2 i])

theorem Close.mono {s t : ℝ} {L M : List ℂ} (h1 : Close s L M) (h : s ≤ t) : Close t L M :=
  ⟨h1.1, fun i => (h1.2 i).trans h⟩

theorem outRadius_le {L : List ℂ} {o : ℂ} {R : ℝ} (hL : 0 < L.length) (h : ∀ i, ‖poly L i - o‖ ≤ R) :
    outRadius (cell L) ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (h 0)
  unfold outRadius
  apply csInf_le ⟨0, by rintro R' ⟨h, _⟩; exact h⟩
  refine ⟨hR, o, ?_⟩
  rw [cell_eq hL]
  exact hull_subset_closedBall h

/-- from the integer check to the margin of a polygon that is `δ`-close to the integer one -/
theorem Shape.margin {g d s : ℤ} {S : Shape} (h : S.ok g d s = true) {μ δ : ℝ} (hμ : 0 ≤ μ) {L : List ℂ}
    (hL : Close δ S.pts L) (hs : δ + μ * ((S.R : ℝ) / 10 ^ 9 + δ) ≤ (s : ℝ) / 10 ^ 9) : Margin μ ((g : ℝ) / d) L := by
  obtain ⟨hp, hout, hM⟩ := Shape.ok_sound h
  have hLp : 0 < L.length := by rw [hL.1]; unfold Shape.pts; simpa using hp
  intro M hLM
  apply hM M
  refine (hL.trans hLM).mono (le_trans ?_ hs)
  have h1 : outRadius (cell L) ≤ (S.R : ℝ) / 10 ^ 9 + δ := by
    refine outRadius_le hLp (o := ipt S.o) fun i => ?_
    calc ‖poly L i - ipt S.o‖ = ‖(poly L i - poly S.pts i) + (poly S.pts i - ipt S.o)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hL.2 i, hout i])
  linarith [mul_le_mul_of_nonneg_left h1 hμ]

/-- **Far cells**: the image under `z ↦ β z^e` of a polygon that is, up to the translation by `t`, `δ`-close to `S`. -/
theorem Shape.margin_pow {g d s : ℤ} {S : Shape} (h : S.ok g d s = true) {μ δ η e ρ₀ Rf κ : ℝ} {q : ℕ} (hμ : 0 ≤ μ)
    {L : List ℂ} {t : ℂ} (hL : Close δ S.pts (L.map fun z => z - t))
    (he0 : 0 < e) (hq : 0 < q) (hqe : 1 - e = 1 / q)
    (hRf : (S.R : ℝ) / 10 ^ 9 + δ ≤ Rf) (hRρ : Rf < ρ₀) (hρ : ρ₀ ≤ ‖t + ipt S.o‖)
    (hslit : closedBall (t + ipt S.o) Rf ⊆ Complex.slitPlane)
    (hκ0 : 0 ≤ κ) (hκ : ρ₀ ≤ κ ^ q * (ρ₀ - Rf)) (hη : (1 - e) / 2 * Rf ^ 2 * κ / (ρ₀ - Rf) ≤ η)
    (hs : δ + η + μ * ((S.R : ℝ) / 10 ^ 9 + (δ + η)) ≤ (s : ℝ) / 10 ^ 9) {β : ℂ} (hβ : β ≠ 0) :
    Margin μ ((g : ℝ) / d) (L.map fun z => β * z ^ (e : ℂ)) := by
  obtain ⟨hp, hout, _⟩ := Shape.ok_sound h
  set c := t + ipt S.o with hc
  have hLp : 0 < L.length := by
    have := hL.1; rw [List.length_map] at this; rw [this]; unfold Shape.pts; simpa using hp
  have hR0 : 0 ≤ Rf := by
    have h1 := (norm_nonneg _).trans (hL.2 0)
    have h2 := (norm_nonneg _).trans (hout 0)
    linarith
  have he1 : e < 1 := by
    have : (0:ℝ) < 1 / q := by positivity
    linarith
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hρ; linarith
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have hD : c ^ ((e : ℂ) - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hc0 h.1
  -- the normalized image
  set W : List ℂ := L.map (fun z => (z ^ (e : ℂ) / e - c ^ (e : ℂ) / e) / c ^ ((e : ℂ) - 1) + ipt S.o) with hW
  have hdist : ∀ i, ‖poly L i - c‖ ≤ Rf := by
    intro i
    have h1 := hL.2 i
    rw [poly_map hLp] at h1
    calc ‖poly L i - c‖ = ‖(poly L i - t - poly S.pts i) + (poly S.pts i - ipt S.o)‖ := by
          congr 1; rw [hc]; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hout i])
  have hWc : Close (δ + η) S.pts W := by
    refine ⟨?_, fun i => ?_⟩
    · have := hL.1; simp only [List.length_map] at this ⊢; rw [hW, List.length_map]; exact this
    · rw [hW, poly_map hLp]
      have h1 := hL.2 i
      rw [poly_map hLp] at h1
      have h2 := distortion he0 he1 (ρ := ‖c‖) rfl (hRρ.trans_le hρ) (hdist i) hslit
      have h3 := (distortion_bound hq hqe hR0 hRρ hρ hκ0 hκ).trans hη
      calc _ = ‖((poly L i ^ (e : ℂ) / e - c ^ (e : ℂ) / e) / c ^ ((e : ℂ) - 1) - (poly L i - c))
              + (poly L i - t - poly S.pts i)‖ := by congr 1; rw [hc]; ring
        _ ≤ δ + η := (norm_add_le _ _).trans (by linarith [h2.trans h3])
  have hWm : Margin μ ((g : ℝ) / d) W := Shape.margin h hμ hWc hs
  -- the image is similar to the normalized one
  have hα : β * (e * c ^ ((e : ℂ) - 1)) ≠ 0 := mul_ne_zero hβ (mul_ne_zero hec hD)
  have := hWm.affine hμ hα (β * (c ^ (e : ℂ) - e * c ^ ((e : ℂ) - 1) * ipt S.o))
  convert this using 1
  rw [hW, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp]
  field_simp
  ring

/-! ### certified powers with integers -/

/-- multiplication of `x + y √m i` -/
def imul (m : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - m * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)
def ipow (m : ℤ) (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => imul m (ipow m a n) a

/-- `⌊10²⁰ √m⌋` for `m = 1, 3` -/
def rt (m : ℤ) : ℤ := if m = 3 then 173205080756887729352 else 100000000000000000000

/-- `z = (X + Y √m i)/N`, `w = k p / l`, `K` times the residual is at most `|w|^q` -/
def powOk (q : ℕ) (m X Y N k l K : ℤ) (p : ℤ × ℤ) : Bool :=
  let Z := ipow m (X, Y) (q - 1)
  let W := ipow 1 p q
  let A := l ^ q
  let B := k ^ q * N ^ (q - 1)
  (decide (m = 1) || decide (m = 3)) && decide (0 < X) && decide (0 ≤ Y) && decide (0 < N) && decide (0 < k) && decide (0 < l)
  && decide (2 ≤ K)
  && decide (0 < p.1) && decide (0 ≤ p.2)
  && decide (X * p.2 * 100000000000000000000 ≤ Y * p.1 * rt m)
  && decide (10 * (Y * p.1 * (rt m + 1) - X * p.2 * 100000000000000000000)
      ≤ 3 * (X * p.1 * 100000000000000000000 + Y * p.2 * rt m))
  && decide (K * (100000000000000000000 * (Z.1 * A - W.1 * B).natAbs
      + (Z.2 * A * rt m - W.2 * B * 100000000000000000000).natAbs + (Z.2 * A).natAbs)
      ≤ 100000000000000000000 * B * ((p.1 * p.1 + p.2 * p.2) ^ (q / 2) * (if q % 2 = 0 then 1 else p.1)))

theorem rt_bounds {m : ℤ} (hm : m = 1 ∨ m = 3) :
    (rt m : ℝ) ≤ 10 ^ 20 * √(m : ℝ) ∧ 10 ^ 20 * √(m : ℝ) ≤ rt m + 1 := by
  rcases hm with rfl | rfl
  · unfold rt; norm_num
  · unfold rt
    rw [ite_eq_left rfl]
    push_cast
    constructor
    · rw [← div_le_iff₀' (by positivity)]
      apply Real.le_sqrt_of_sq_le; norm_num
    · rw [← le_div_iff₀' (by positivity)]
      apply Real.sqrt_le_iff.2; norm_num

/-- the complex number `x + y √m i` -/
noncomputable def val (m : ℤ) (a : ℤ × ℤ) : ℂ := ⟨a.1, a.2 * √(m : ℝ)⟩

theorem val_imul {m : ℤ} (hm : 0 ≤ m) (a b : ℤ × ℤ) : val m (imul m a b) = val m a * val m b := by
  have h : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (by exact_mod_cast hm)
  apply Complex.ext
  · simp only [val, imul, Complex.mul_re]
    push_cast
    linear_combination (a.2 * b.2 : ℝ) * h
  · simp only [val, imul, Complex.mul_im]
    push_cast; ring

theorem val_ipow {m : ℤ} (hm : 0 ≤ m) (a : ℤ × ℤ) (n : ℕ) : val m (ipow m a n) = val m a ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [val, ipow]
  | succ n ih => rw [ipow, val_imul hm, ih, pow_succ]

theorem powOk_sound {q : ℕ} (hq : q = 7 ∨ q = 10) {m X Y N k l K : ℤ} {p : ℤ × ℤ}
    (h : powOk q m X Y N k l K p = true) :
    ‖((⟨X / N, Y * √(m : ℝ) / N⟩ : ℂ) ^ (((q : ℂ) - 1) / q)) - ((k / l : ℝ) : ℂ) * ⟨p.1, p.2⟩‖
      ≤ 1 / K * ((k / l : ℝ) * ‖(⟨p.1, p.2⟩ : ℂ)‖) := by
  unfold powOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hX⟩, hY⟩, hN⟩, hk⟩, hl⟩, hK⟩, hp1⟩, hp2⟩, ha⟩, hb⟩, hres⟩ := h
  have hm0 : 0 ≤ m := by omega
  obtain ⟨r1, r2⟩ := rt_bounds hm
  set σ := √(m : ℝ) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hYr : (0:ℝ) ≤ Y := by exact_mod_cast hY
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hp1r : (0:ℝ) < p.1 := by exact_mod_cast hp1
  have hp2r : (0:ℝ) ≤ p.2 := by exact_mod_cast hp2
  set P : ℂ := ⟨p.1, p.2⟩ with hP
  have hPval : P = val 1 p := by apply Complex.ext <;> simp [val, hP]
  have hP0 : P ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp only [hP, Complex.zero_re] at this; linarith
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP0
  set z : ℂ := ⟨X / N, Y * σ / N⟩ with hz
  set w : ℂ := ((k / l : ℝ) : ℂ) * P with hw
  have hkl : (0:ℝ) < k / l := by positivity
  have hw0 : w ≠ 0 := mul_ne_zero (by exact_mod_cast hkl.ne') hP0
  have hwn : ‖w‖ = (k / l : ℝ) * ‖P‖ := by rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkl]
  have hzval : z = ((1 / N : ℝ) : ℂ) * val m (X, Y) := by
    apply Complex.ext
    · simp [val, hz]; ring
    · simp [val, hz]; ring
  -- the quotient z / w
  have hq1 : z / w = ((l / (k * N) / ‖P‖ ^ 2 : ℝ) : ℂ) * ⟨X * p.1 + Y * σ * p.2, Y * σ * p.1 - X * p.2⟩ := by
    rw [div_eq_iff hw0]
    have h5 : ‖P‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h6 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 := by positivity
    rw [h5]
    apply Complex.ext
    · simp only [hz, hw, hP, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp; ring
    · simp only [hz, hw, hP, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp; ring
  have hf : (0:ℝ) < l / (k * N) / ‖P‖ ^ 2 := by positivity
  have ha' : (X * p.2 * 10 ^ 20 : ℝ) ≤ Y * p.1 * rt m := by exact_mod_cast ha
  have hb' : 10 * (Y * p.1 * (rt m + 1) - X * p.2 * 10 ^ 20 : ℝ) ≤ 3 * (X * p.1 * 10 ^ 20 + Y * p.2 * rt m) := by
    exact_mod_cast hb
  have c1 : 0 ≤ Y * σ * p.1 - X * p.2 := by
    have := mul_le_mul_of_nonneg_left r1 (mul_nonneg hYr hp1r.le)
    nlinarith
  have c2 : 0 < X * p.1 + Y * σ * p.2 := by positivity
  have c3 : Y * σ * p.1 - X * p.2 ≤ 3 / 10 * (X * p.1 + Y * σ * p.2) := by
    have h1 := mul_le_mul_of_nonneg_left r2 (mul_nonneg hYr hp1r.le)
    have h2 := mul_le_mul_of_nonneg_left r1 (mul_nonneg hYr hp2r)
    nlinarith
  -- the residual
  have hres' : ‖z ^ (q - 1) - w ^ q‖ ≤ 1 / K * ‖w‖ ^ q := by
    set Z := ipow m (X, Y) (q - 1) with hZ
    set W := ipow 1 p q with hW
    have e1 : z ^ (q - 1) - w ^ q = ((1 / (N ^ (q - 1) * l ^ q) : ℝ) : ℂ)
        * (val m Z * ((l : ℝ) ^ q : ℝ) - val 1 W * ((k : ℝ) ^ q * (N : ℝ) ^ (q - 1) : ℝ)) := by
      rw [hzval, hw, mul_pow, mul_pow, hZ, hW, val_ipow hm0, val_ipow zero_le_one, ← hPval]
      have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have n2 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      push_cast
      rw [div_pow, div_pow, one_pow]
      field_simp
    have hNq : (0:ℝ) < N ^ (q - 1) * l ^ q := by positivity
    have e2 : ‖val m Z * ((l : ℝ) ^ q : ℝ) - val 1 W * ((k : ℝ) ^ q * (N : ℝ) ^ (q - 1) : ℝ)‖
        ≤ |(Z.1 * l ^ q - W.1 * (k ^ q * N ^ (q - 1)) : ℝ)| + |(Z.2 * l ^ q * σ - W.2 * (k ^ q * N ^ (q - 1)) : ℝ)| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
      congr 2
      · simp only [val, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      · simp only [val, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          Int.cast_one, Real.sqrt_one, mul_one]
        ring
    have e3 : 10 ^ 20 * |(Z.2 * l ^ q * σ - W.2 * (k ^ q * N ^ (q - 1)) : ℝ)|
        ≤ |(Z.2 * l ^ q * rt m - W.2 * (k ^ q * N ^ (q - 1)) * 10 ^ 20 : ℝ)| + |(Z.2 * l ^ q : ℝ)| := by
      rw [← abs_of_pos (show (0:ℝ) < 10 ^ 20 by positivity), ← abs_mul, abs_of_pos (show (0:ℝ) < 10 ^ 20 by positivity)]
      have h1 : (10 ^ 20 * (Z.2 * l ^ q * σ - W.2 * (k ^ q * N ^ (q - 1))) : ℝ)
          = (Z.2 * l ^ q * rt m - W.2 * (k ^ q * N ^ (q - 1)) * 10 ^ 20) + (Z.2 * l ^ q) * (10 ^ 20 * σ - rt m) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      have h2 : |(10 ^ 20 * σ - rt m : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul (Z.2 * l ^ q : ℝ)]
      nlinarith [abs_nonneg (Z.2 * l ^ q : ℝ)]
    have e4 : (K : ℝ) * (10 ^ 20 * |(Z.1 * l ^ q - W.1 * (k ^ q * N ^ (q - 1)) : ℝ)|
        + |(Z.2 * l ^ q * rt m - W.2 * (k ^ q * N ^ (q - 1)) * 10 ^ 20 : ℝ)| + |(Z.2 * l ^ q : ℝ)|)
        ≤ 10 ^ 20 * (k ^ q * N ^ (q - 1)) * ((p.1 * p.1 + p.2 * p.2) ^ (q / 2) * (if q % 2 = 0 then 1 else (p.1 : ℝ))) := by
      have := (Int.cast_le (R := ℝ)).2 hres
      push_cast [Int.natCast_natAbs] at this
      convert this using 2
      all_goals norm_num
    have e5 : ((p.1 * p.1 + p.2 * p.2 : ℝ)) ^ (q / 2) * (if q % 2 = 0 then 1 else (p.1 : ℝ)) ≤ ‖P‖ ^ q := by
      have h5 : (p.1 * p.1 + p.2 * p.2 : ℝ) = ‖P‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]
      have h6 : (p.1 : ℝ) ≤ ‖P‖ := (le_abs_self _).trans (Complex.abs_re_le_norm P)
      rw [h5, ← pow_mul]
      rcases hq with rfl | rfl
      · norm_num
        calc ‖P‖ ^ 6 * (p.1 : ℝ) ≤ ‖P‖ ^ 6 * ‖P‖ := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = ‖P‖ ^ 7 := by ring
      · norm_num
    have hB : (0:ℝ) < k ^ q * N ^ (q - 1) := by positivity
    have e6 := e4.trans (mul_le_mul_of_nonneg_left e5 (by positivity))
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_pow, div_pow]
    have e7 : (K : ℝ) * ‖val m Z * ((l : ℝ) ^ q : ℝ) - val 1 W * ((k : ℝ) ^ q * (N : ℝ) ^ (q - 1) : ℝ)‖
        ≤ k ^ q * N ^ (q - 1) * ‖P‖ ^ q := by
      have h8 := mul_le_mul_of_nonneg_left e2 (show (0:ℝ) ≤ K by linarith)
      have h9 := mul_le_mul_of_nonneg_left e3 (show (0:ℝ) ≤ K by linarith)
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNq]
    have hK0 : (0:ℝ) < K := by linarith
    calc _ ≤ (k ^ q * N ^ (q - 1) * ‖P‖ ^ q) / K := by rw [le_div_iff₀ hK0]; linarith
      _ = _ := by field_simp
  rw [← hwn]
  refine cpow_near (by omega) (by omega) ?_ hw0 ?_ ?_ ?_ ?_ ?_ hres'
  · exact Or.inl (by simp only [hz]; positivity)
  · simp only [hz]; positivity
  · rw [hq1, Complex.im_ofReal_mul]; exact mul_nonneg hf.le c1
  · rw [hq1, Complex.re_ofReal_mul]; exact mul_pos hf c2
  · rw [hq1, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left c3 hf.le
    linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

end RoundLean
