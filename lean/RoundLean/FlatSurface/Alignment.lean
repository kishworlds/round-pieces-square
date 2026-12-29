/-
The lattice and the feet are at their places in every chart (`AlignStmt` in `Assembly/Steps.lean`).
The offset of the lattice in a chart is read off at one point: at a point of the wall (from its distance to the corner), at the corner
itself, or in the limit at the cone point.  The direction of the walls is not computed: it follows from `WallCoordStmt`.
-/
import RoundLean.FlatSurface.WallCoordinate
import RoundLean.FlatSurface.WallStatement
import RoundLean.FlatSurface.LatticeStatements
import RoundLean.Mesh.CommonCells

open Metric Set Filter Topology MeasureTheory

namespace RoundLean.Assembly.Alignment

variable {K : ℕ} {p : Par K} {δ : ℝ}

/-! ### 1. the lattice is discrete -/

theorem latt_small (hδ : 0 < δ) {w : ℂ} (hw : w ∈ latt δ) (h : ‖w‖ < δ / 2) : w = 0 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  obtain ⟨a, b, rfl⟩ := hw
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (Complex.abs_im_le_norm _).trans_lt h
  have e2 : ((a:ℂ) + b * zeta).im = b * (√3 / 2) := by simp [zeta]
  rw [Complex.re_ofReal_mul, lattice_re, abs_mul, abs_of_pos hδ] at h1
  rw [Complex.im_ofReal_mul, e2, abs_mul, abs_of_pos hδ, abs_mul, abs_of_pos (show 0 < √3 / 2 by linarith)] at h2
  have h2' : |(b:ℝ)| * (√3 / 2) < 1 / 2 := by
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    linarith
  have h3 : |(b:ℝ)| < 1 := by nlinarith [abs_nonneg (b:ℝ)]
  have hb : b = 0 := by
    have : |b| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  subst hb
  simp only [Int.cast_zero, zero_div, add_zero] at h1
  have h1' : |(a:ℝ)| < 1 / 2 := by
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    linarith
  have h4 : |(a:ℝ)| < 1 := by linarith
  have ha : a = 0 := by
    have : |a| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  subst ha; simp

theorem latt_closed (hδ : 0 < δ) {c : ℂ} (h : ∀ η > 0, ∃ w ∈ latt δ, ‖w - c‖ < η) : c ∈ latt δ := by
  obtain ⟨w₀, hw₀, h0⟩ := h (δ / 4) (by positivity)
  suffices e : w₀ = c by rwa [← e]
  by_contra hne
  have hpos : 0 < ‖w₀ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨w₁, hw₁, h1⟩ := h _ (lt_min (show 0 < δ / 4 by positivity) hpos)
  have h2 : ‖w₁ - w₀‖ < δ / 2 := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub w₁ c w₀
    rw [norm_sub_rev c w₀] at h3
    linarith [min_le_left (δ / 4) ‖w₀ - c‖]
  have h3 := sub_eq_zero.1 (latt_small hδ (sub_mem hw₁ hw₀) h2)
  rw [h3] at h1
  linarith [min_le_right (δ / 4) ‖w₀ - c‖]

theorem real_mem_latt (m : ℤ) : ((δ * m : ℝ) : ℂ) ∈ latt δ := ⟨m, 0, by push_cast; ring⟩

/-! ### 2. the development along the real axis -/

/-- the increments of `G_0` along the axis -/
theorem gk_increment (hp : Surface.IsParam p) {r s : ℝ} (hrs : r ≤ s) (hx : ∀ t ∈ Ioo r s, ∀ j, t ≠ p.1 j) (n : ℕ)
    (hn : ∀ t ∈ Ioo r s, (Finset.univ.filter fun j => t < p.1 j).card = n) :
    Gk p 0 s - Gk p 0 r = zeta⁻¹ ^ n * ((∫ t in r..s, ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) := by
  obtain ⟨Φ, hΦ⟩ := Surface.exists_prim hp 0 (g := fun _ => 1) (differentiable_const _)
  have h0 : nodeA p 0 ∈ Surface.stripT p 0 := Surface.real_mem hp _
  have h1 : ∀ x : ℝ, Gk p 0 x = Φ x - Φ (nodeA p 0) := fun x => hΦ.segment_all hp h0 (Surface.real_mem hp x)
  rw [h1, h1, ← (Surface.real_increment hp hΦ hrs hx n hn).2]; ring

theorem gk_cont (hp : Surface.IsParam p) {k : ℕ} (hk : k ≤ K + 1) : ContinuousOn (Gk p k) (band (nodeA p) (K + 1) k) := by
  rw [band_eq hp hk]
  obtain ⟨Φ, hΦ⟩ := Surface.exists_prim hp k (g := fun _ => 1) (differentiable_const _)
  have h0 : nodeA p k ∈ Surface.stripT p k := by rw [nodeA_eq]; exact Surface.vert_mem hp hk
  refine (hΦ.cont.sub (continuousOn_const (c := Φ (nodeA p k)))).congr fun z hz => ?_
  exact hΦ.segment_all hp h0 hz

theorem unit_inv (n : ℕ) : (zeta⁻¹ ^ n) ^ 6 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, zeta_primitive.pow_eq_one, inv_one, one_pow]

/-- the wall `j`, `j < K+6`, between the corners `j` and `j+1` -/
theorem gk_wall (hp : Surface.IsParam p) (j : Fin (K + 6)) {x : ℝ} (h1 : p.1 j.castSucc ≤ x) (h2 : x ≤ p.1 j.succ) :
    Gk p 0 x - Gk p 0 (p.1 j.castSucc) = zeta⁻¹ ^ (K + 6 - (j:ℕ)) * ((∫ t in (p.1 j.castSucc)..x, ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) :=
  gk_increment hp h1 (fun t ht i => Surface.wall_no_corner hp.x j ⟨ht.1, ht.2.trans_le h2⟩ i) _
    fun t ht => Surface.card_wall hp.x j ⟨ht.1, ht.2.trans_le h2⟩

theorem gk_right (hp : Surface.IsParam p) {x : ℝ} (h1 : p.1 (Fin.last (K + 6)) ≤ x) :
    Gk p 0 x = ((∫ t in (p.1 (Fin.last (K + 6)))..x, ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) := by
  have h := gk_increment hp h1 (fun t ht j h => absurd (hp.x.monotone (Fin.le_last j)) (not_le.2 (h ▸ ht.1))) 0 (by
    intro t ht
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => not_lt.2 ((hp.x.monotone (Fin.le_last j)).trans ht.1.le))
  have h0 : Gk p 0 (p.1 (Fin.last (K + 6)) : ℂ) = 0 := (devel K p hp).base 0 (Nat.zero_le _)
  rwa [h0, sub_zero, pow_zero, one_mul] at h

theorem gk_left (hp : Surface.IsParam p) {x : ℝ} (h1 : x ≤ p.1 0) :
    Gk p 0 (p.1 0) - Gk p 0 x = zeta⁻¹ ^ (K + 7) * ((∫ t in x..(p.1 0), ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) := by
  refine gk_increment hp h1 (fun t ht j h => absurd (hp.x.monotone (Fin.zero_le j)) (not_le.2 (h ▸ ht.2))) (K + 7) ?_
  intro t ht
  rw [Finset.filter_true_of_mem fun j _ => ht.2.trans_le (hp.x.monotone (Fin.zero_le j)), Finset.card_univ, Fintype.card_fin]

/-- **the corners are lattice points of the development** -/
theorem gk_corner (hp : Surface.IsParam p) (hL : IsLattice δ p) (j : Fin (K + 6 + 1)) : Gk p 0 (p.1 j) ∈ latt δ := by
  induction j using Fin.reverseInduction with
  | last =>
    have h0 : Gk p 0 (p.1 (Fin.last (K + 6)) : ℂ) = 0 := (devel K p hp).base 0 (Nat.zero_le _)
    rw [h0]; exact zero_mem _
  | cast j ih =>
    have h := gk_wall hp j (hp.x (Fin.castSucc_lt_succ (i := j))).le le_rfl
    obtain ⟨i, hi⟩ := hL.wall j
    have h1 : ((∫ t in (p.1 j.castSucc)..(p.1 j.succ), ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) ∈ latt δ := by
      have h2 : (∫ t in (p.1 j.castSucc)..(p.1 j.succ), ‖Surface.fk p 0 (t : ℂ)‖) = δ * ((2 * i + 1 : ℤ) : ℝ) := by
        push_cast; exact hi
      rw [h2]; exact real_mem_latt _
    have h3 : Gk p 0 (p.1 j.castSucc) = Gk p 0 (p.1 j.succ) - zeta⁻¹ ^ (K + 6 - (j:ℕ)) *
        ((∫ t in (p.1 j.castSucc)..(p.1 j.succ), ‖Surface.fk p 0 (t : ℂ)‖ : ℝ) : ℂ) := by rw [← h]; ring
    rw [h3]
    exact sub_mem ih (latt_unit (unit_inv _) h1)

/-! ### 3. points of the walls -/

theorem cay_ne_one (z : ℂ) : cay z ≠ 1 := by
  intro h
  unfold cay at h
  by_cases h0 : z + Complex.I = 0
  · rw [h0, div_zero] at h; exact zero_ne_one h
  · rw [div_eq_one_iff_eq h0] at h
    have h2 : (2:ℂ) * Complex.I = 0 := by linear_combination -h
    simp at h2

theorem cayInv_cay {z : ℂ} (hz : 0 ≤ z.im) : cayInv (cay z) = z := PlaneExample.cayInv_cay (PlaneExample.add_I_ne hz)

theorem cay_real_inj {x y : ℝ} (h : cay x = cay y) : x = y := by
  have h1 := congrArg cayInv h
  rw [cayInv_cay (by simp), cayInv_cay (by simp)] at h1
  exact_mod_cast h1

/-- a point of a wall, not the point `∞` -/
theorem onWall_real {j : ℕ} {w : ℂ} {s : ℝ} (hp : Surface.IsParam p) (h : OnWall p j w s) (hw : w ≠ 1) :
    ∃ x : ℝ, w = cay x ∧ ∀ i, x ≠ p.1 i := by
  rcases h with ⟨hj, x, h1, h2, rfl, -⟩ | ⟨-, ⟨x, h1, rfl, -⟩ | ⟨rfl, -⟩ | ⟨x, h1, rfl, -⟩⟩
  · exact ⟨x, rfl, fun i => Surface.wall_no_corner hp.x ⟨j, hj⟩ ⟨h1, h2⟩ i⟩
  · exact ⟨x, rfl, fun i h => absurd (hp.x.monotone (Fin.le_last i)) (not_le.2 (h ▸ h1))⟩
  · exact absurd rfl hw
  · exact ⟨x, rfl, fun i h => absurd (hp.x.monotone (Fin.zero_le i)) (not_le.2 (h ▸ h1))⟩

/-- **the development near a point of a wall**: a lattice point plus a fixed unit times the distance from the corner -/
theorem dev_wall (hp : Surface.IsParam p) (hL : IsLattice δ p) {x₀ : ℝ} (hx₀ : ∀ i, x₀ ≠ p.1 i) : ∃ κ ∈ latt δ, ∃ n : ℕ, ∃ r > 0,
    ∀ x : ℝ, |x - x₀| < r → ∀ j s, OnWall p j (cay x) s → Gk p 0 x = κ + zeta⁻¹ ^ n * (s : ℂ) := by
  have hmono := hp.x.monotone
  rcases lt_or_gt_of_ne (hx₀ (Fin.last (K + 6))) with hl | hl
  · rcases lt_or_gt_of_ne (hx₀ 0) with h0 | h0
    · -- left of all corners
      obtain ⟨i, hi⟩ := hL.wall_inf
      have hwl : (wallInf p : ℂ) ∈ latt δ := by
        have : wallInf p = δ * ((2 * i + 1 : ℤ) : ℝ) := by push_cast; exact hi
        rw [this]; exact real_mem_latt _
      refine ⟨Gk p 0 (p.1 0) - zeta⁻¹ ^ (K + 7) * wallInf p, sub_mem (gk_corner hp hL 0) (latt_unit (unit_inv _) hwl), K + 7,
        p.1 0 - x₀, by linarith, fun x hx j s h => ?_⟩
      have hx1 : x < p.1 0 := by linarith [(abs_lt.1 hx).2]
      have h1 := gk_left hp hx1.le
      suffices hs : s = wallInf p - ∫ r in x..(p.1 0), ‖Surface.fk p 0 (r : ℂ)‖ by
        rw [hs]; push_cast; linear_combination -h1
      rcases h with ⟨hj, y, h2, h3, e, -⟩ | ⟨-, ⟨y, h2, e, -⟩ | ⟨e, -⟩ | ⟨y, h2, e, h3⟩⟩
      · obtain rfl := cay_real_inj e
        exact absurd (hmono (Fin.zero_le (Fin.castSucc ⟨j, hj⟩))) (not_le.2 (h2.trans hx1))
      · obtain rfl := cay_real_inj e
        exact absurd (hmono (Fin.zero_le (Fin.last (K + 6)))) (not_le.2 (h2.trans hx1))
      · exact absurd e (cay_ne_one _)
      · obtain rfl := cay_real_inj e; exact h3
    · -- between two corners
      obtain ⟨j₀, h1, h2⟩ : ∃ j₀ : Fin (K + 6), p.1 j₀.castSucc < x₀ ∧ x₀ < p.1 j₀.succ := by
        by_contra hcon
        push Not at hcon
        have : ∀ i : Fin (K + 6 + 1), p.1 i < x₀ := by
          intro i
          induction i using Fin.induction with
          | zero => exact h0
          | succ i ih => exact lt_of_le_of_ne (hcon i ih) (hx₀ _).symm
        exact absurd (this (Fin.last _)) (not_lt.2 hl.le)
      refine ⟨Gk p 0 (p.1 j₀.castSucc), gk_corner hp hL _, K + 6 - (j₀:ℕ), min (x₀ - p.1 j₀.castSucc) (p.1 j₀.succ - x₀),
        lt_min (by linarith) (by linarith), fun x hx j s h => ?_⟩
      have hx1 : p.1 j₀.castSucc < x := by linarith [(abs_lt.1 (hx.trans_le (min_le_left _ _))).1]
      have hx2 : x < p.1 j₀.succ := by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).2]
      have h3 := gk_wall hp j₀ hx1.le hx2.le
      suffices hs : s = ∫ r in (p.1 j₀.castSucc)..x, ‖Surface.fk p 0 (r : ℂ)‖ by rw [hs, ← h3]; ring
      rcases h with ⟨hj, y, h4, h5, e, h6⟩ | ⟨-, ⟨y, h4, e, -⟩ | ⟨e, -⟩ | ⟨y, h4, e, h5⟩⟩
      · obtain rfl := cay_real_inj e
        have hjj : (⟨j, hj⟩ : Fin (K + 6)) = j₀ := by
          have a1 := hp.x.lt_iff_lt.1 (h4.trans hx2)
          have a2 := hp.x.lt_iff_lt.1 (hx1.trans h5)
          rw [Fin.lt_def] at a1 a2
          simp only [Fin.val_castSucc, Fin.val_succ] at a1 a2
          exact Fin.ext (by simp only; omega)
        rw [h6, hjj]
      · obtain rfl := cay_real_inj e
        exact absurd (hmono (Fin.le_last j₀.succ)) (not_le.2 (h4.trans hx2))
      · exact absurd e (cay_ne_one _)
      · obtain rfl := cay_real_inj e
        exact absurd (hmono (Fin.zero_le j₀.castSucc)) (not_le.2 (hx1.trans h4))
  · -- right of all corners
    refine ⟨0, zero_mem _, 0, x₀ - p.1 (Fin.last (K + 6)), by linarith, fun x hx j s h => ?_⟩
    have hx1 : p.1 (Fin.last (K + 6)) < x := by linarith [(abs_lt.1 hx).1]
    have h1 := gk_right hp hx1.le
    suffices hs : s = ∫ r in (p.1 (Fin.last (K + 6)))..x, ‖Surface.fk p 0 (r : ℂ)‖ by rw [h1, hs, pow_zero, one_mul, zero_add]
    rcases h with ⟨hj, y, h2, h3, e, -⟩ | ⟨-, ⟨y, h2, e, h3⟩ | ⟨e, -⟩ | ⟨y, h2, e, -⟩⟩
    · obtain rfl := cay_real_inj e
      exact absurd (hmono (Fin.le_last (Fin.succ ⟨j, hj⟩))) (not_le.2 (hx1.trans h3))
    · obtain rfl := cay_real_inj e; exact h3
    · exact absurd e (cay_ne_one _)
    · obtain rfl := cay_real_inj e
      exact absurd (hmono (Fin.zero_le (Fin.last (K + 6)))) (not_le.2 (hx1.trans h2))

/-- the distance from the corner is determined by the point -/
theorem onWall_dist (hp : Surface.IsParam p) (hL : IsLattice δ p) {w : ℂ} {j j' : ℕ} {s s' : ℝ} (h : OnWall p j w s) (h' : OnWall p j' w s') :
    s = s' := by
  by_cases hw : w = 1
  · have key : ∀ {j : ℕ} {s : ℝ}, OnWall p j w s → s = ∫ r in Ioi (p.1 (Fin.last (K + 6))), ‖Surface.fk p 0 (r : ℂ)‖ := by
      intro j s h
      rcases h with ⟨hj, y, h2, h3, e, -⟩ | ⟨-, ⟨y, h2, e, h3⟩ | ⟨-, h3⟩ | ⟨y, h2, e, -⟩⟩
      · exact absurd (e.symm.trans hw) (cay_ne_one _)
      · exact absurd (e.symm.trans hw) (cay_ne_one _)
      · exact h3
      · exact absurd (e.symm.trans hw) (cay_ne_one _)
    rw [key h, key h']
  · obtain ⟨x, rfl, hx⟩ := onWall_real hp h hw
    obtain ⟨κ, -, n, r, hr, hd⟩ := dev_wall hp hL hx
    have h1 := hd x (by simpa using hr) j s h
    rw [hd x (by simpa using hr) j' s' h'] at h1
    have h2 : (s' : ℂ) = s := mul_left_cancel₀ (sixth_ne (unit_inv n)) (add_left_cancel h1)
    exact_mod_cast h2.symm

/-! ### 4. the offset of a chart, read off at a point with a real image -/

theorem anchor (hp : Surface.IsParam p) (hL : IsLattice δ p) {M : Set ℂ} {rad : ℝ} {χ : ℂ → ℂ}
    (h : ModelChart (diskR (sextic p)) M (ball 0 rad) χ) {s : ℂ} (hs : s ∈ closure M) (hsr : ‖s‖ < rad) {x₀ : ℝ} (e : χ s = cay x₀) :
    ∃ u : ℂ, u ^ 6 = 1 ∧ (∀ η > 0, ∃ r > 0, ∀ z ∈ closure M, ‖z - s‖ < r →
        χ z ≠ 1 ∧ ‖cayInv (χ z) - x₀‖ < η ∧ z - s = u * (Gk p 0 (cayInv (χ z)) - Gk p 0 x₀)) ∧
      ∀ z ∈ M ∩ ball 0 rad, (χ z ∈ lattSet δ p ↔ z - (s - u * Gk p 0 x₀) ∈ latt δ) := by
  have D := devel K p hp
  have hsb : s ∈ closure M ∩ ball 0 rad := ⟨hs, mem_ball_zero_iff.2 hsr⟩
  set ξ : ℂ → ℂ := fun z => cayInv (χ z) with hξ
  have hξs : ξ s = x₀ := by simp only [hξ, e]; exact cayInv_cay (by simp)
  have hFall : FlatMap (sextic p) (M ∩ ball 0 rad) ξ := h.flatMap.cayley h.inner
  have him : ∀ z ∈ M ∩ ball 0 rad, 0 < (ξ z).im := fun z hz => cayInv_im (h.inner z hz)
  -- the inverse Cayley map is continuous away from 1, and maps the closed disk to the closed half plane
  have hcI : ∀ w : ℂ, w ≠ 1 → ContinuousAt cayInv w := by
    intro w hw
    have h1 : ContinuousAt (fun w : ℂ => Complex.I * (1 + w)) w := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => 1 - w) w := by fun_prop
    exact h1.div h2 (sub_ne_zero.2 hw.symm)
  have hcs : ContinuousWithinAt ξ (closure M ∩ ball 0 rad) s :=
    (hcI _ (by rw [e]; exact cay_ne_one _)).comp_continuousWithinAt (h.cont s hsb)
  have h01 : 0 < (nodeA p 1).im := by have := D.mono 0 (Nat.succ_pos K); rwa [D.im0] at this
  -- a small half disk around `s`
  have hev : ∀ᶠ z in 𝓝[closure M ∩ ball 0 rad] s, χ z ≠ 1 ∧ (ξ z).im < (nodeA p 1).im := by
    refine ((h.cont s hsb).eventually_ne (by rw [e]; exact cay_ne_one _)).and ?_
    have h1 : ∀ᶠ w in 𝓝 (ξ s), w.im < (nodeA p 1).im :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by rw [hξs]; simpa using h01)
    exact hcs.eventually h1
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r₁ := min r₀ (rad - ‖s‖) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr₀ (by linarith)
  have hB : ball s r₁ ⊆ ball 0 rad := by
    intro z hz
    have h1 := mem_ball_iff_norm.1 hz
    have h2 : ‖z‖ ≤ ‖s‖ + ‖z - s‖ := by simpa using norm_add_le s (z - s)
    exact mem_ball_zero_iff.2 (by linarith [min_le_right r₀ (rad - ‖s‖)])
  have hgood : ∀ z ∈ closure M ∩ ball s r₁, χ z ≠ 1 ∧ ξ z ∈ band (nodeA p) (K + 1) 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hr₀' ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1, hB hz.2⟩
    refine ⟨h1, ?_, fun _ => h2.le⟩
    rw [D.im0]
    -- limit of inside points
    have hcz : ContinuousWithinAt ξ (closure M ∩ ball 0 rad) z := (hcI _ h1).comp_continuousWithinAt (h.cont z ⟨hz.1, hB hz.2⟩)
    have h3 : z ∈ closure (M ∩ ball 0 rad) := isOpen_ball.closure_inter ⟨hz.1, hB hz.2⟩
    have h4 := (hcz.mono (inter_subset_inter_left _ subset_closure : M ∩ ball 0 rad ⊆ _)).mem_closure h3 (t := {w : ℂ | 0 ≤ w.im})
      fun w hw => (him w hw).le
    rwa [(isClosed_le continuous_const Complex.continuous_im).closure_eq] at h4
  set U := M ∩ ball s r₁ with hU
  have hUo : IsOpen U := h.openM.inter isOpen_ball
  have hUsub : U ⊆ M ∩ ball 0 rad := fun z hz => ⟨hz.1, hB hz.2⟩
  have hF : FlatMap (sextic p) U ξ := hFall.mono hUo hUsub
  have hUc : IsPreconnected U := (h.convM.inter (convex_ball _ _)).isPreconnected
  have hUb : ∀ z ∈ U, ξ z ∈ band (nodeA p) (K + 1) 0 := fun z hz => (hgood z ⟨subset_closure hz.1, hz.2⟩).2
  have hclU : closure M ∩ ball s r₁ ⊆ closure U := isOpen_ball.closure_inter
  obtain ⟨z₁, hz₁⟩ : U.Nonempty := closure_nonempty_iff.1 ⟨s, hclU ⟨hs, mem_ball_self hr₁0⟩⟩
  -- the unit is constant
  set v : ℂ → ℂ := fun z => Surface.fk p 0 (ξ z) * deriv ξ z with hv
  have hvc : ContinuousOn v U := ((D.cont 0 (Nat.zero_le _)).comp hF.diff.continuousOn fun z hz =>
    ⟨hUb z hz, him z (hUsub hz)⟩).mul (hF.diff.deriv hUo).continuousOn
  have hv6 : ∀ z ∈ U, v z ^ 6 = 1 := fun z hz => unit_pow D hF hz (him z (hUsub hz)) (Nat.zero_le _) (hUb z hz)
  have hvv : ∀ z ∈ U, v z = v z₁ := fun z hz => sixth_const hUc hvc hv6 hz hz₁
  -- the offset is constant
  have hoff : ∀ z ∈ U, offset (Surface.fk p) (Gk p) ξ 0 z = offset (Surface.fk p) (Gk p) ξ 0 z₁ := by
    intro z hz
    refine hUc.induction₂ (fun x y => offset (Surface.fk p) (Gk p) ξ 0 x = offset (Surface.fk p) (Gk p) ξ 0 y) (fun x hx => ?_)
      (fun x y w _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h => h.symm) hz hz₁
    filter_upwards [nhdsWithin_le_nhds (offset_local D hF hx (him x (hUsub hx)) (Nat.zero_le _) (hUb x hx)), self_mem_nhdsWithin] with y h1 h2
    exact (h1 (hUb y h2)).symm
  set u := (v z₁)⁻¹ with hu
  have hu6 : u ^ 6 = 1 := by rw [hu, inv_pow, hv6 z₁ hz₁, inv_one]
  have hoffu : ∀ z ∈ U, offset (Surface.fk p) (Gk p) ξ 0 z = z - u * Gk p 0 (ξ z) := by
    intro z hz
    show z - (v z)⁻¹ * _ = _
    rw [hvv z hz]
  -- up to the boundary
  have hcont : ContinuousOn (fun z => z - u * Gk p 0 (ξ z)) (closure M ∩ ball s r₁) := by
    refine continuousOn_id.sub (continuousOn_const.mul ((gk_cont hp (Nat.zero_le _)).comp (fun z hz => ?_) fun z hz => (hgood z hz).2))
    exact ((hcI _ (hgood z hz).1).comp_continuousWithinAt (h.cont z ⟨hz.1, hB hz.2⟩)).mono fun w hw => ⟨hw.1, hB hw.2⟩
  have hall : ∀ z ∈ closure M ∩ ball s r₁, z - u * Gk p 0 (ξ z) = offset (Surface.fk p) (Gk p) ξ 0 z₁ := by
    have h1 : EqOn (fun z => z - u * Gk p 0 (ξ z)) (fun _ => offset (Surface.fk p) (Gk p) ξ 0 z₁) U := fun z hz => by
      simp only; rw [← hoffu z hz, hoff z hz]
    exact h1.of_subset_closure hcont continuousOn_const (fun z hz => ⟨subset_closure hz.1, hz.2⟩) hclU
  have hC := hall s ⟨hs, mem_ball_self hr₁0⟩
  rw [hξs] at hC
  refine ⟨u, hu6, fun η hη => ?_, fun z hz => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝[closure M ∩ ball 0 rad] s, ‖ξ z - x₀‖ < η := by
      have h2 : ∀ᶠ w : ℂ in 𝓝 (ξ s), ‖w - (x₀:ℂ)‖ < η := by
        rw [hξs]; filter_upwards [ball_mem_nhds (x₀ : ℂ) hη] with w hw using mem_ball_iff_norm.1 hw
      exact hcs.eventually h2
    obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min r₁ r₂, lt_min hr₁0 hr₂, fun z hz hzs => ?_⟩
    have hz1 : z ∈ ball s r₁ := mem_ball_iff_norm.2 (hzs.trans_le (min_le_left _ _))
    refine ⟨(hgood z ⟨hz, hz1⟩).1, hr₂' ⟨mem_ball_iff_norm.2 (hzs.trans_le (min_le_right _ _)), hz, hB hz1⟩, ?_⟩
    have h3 := hall z ⟨hz, hz1⟩
    rw [← hC] at h3
    linear_combination h3
  · -- the global offset
    obtain ⟨c, hc⟩ := offset_const D hL.step hFall (h.convM.inter h.convB).isPreconnected him
    have h1 := hc z₁ (hUsub hz₁) 0 (Nat.zero_le _) (hUb z₁ hz₁)
    rw [← hC] at h1
    obtain ⟨k, hk, hb⟩ := D.exists_band (him z hz).le
    have h2 := hc z hz k hk hb
    have hu' := unit_pow D hFall hz (him z hz) hk hb
    have hu'' : (Surface.fk p k (ξ z) * deriv ξ z)⁻¹ ^ 6 = 1 := by rw [inv_pow, hu', inv_one]
    -- `χ z` is a lattice point iff `G_k` is in the lattice, for this band
    have h3 : Gk p k (ξ z) ∈ latt δ ↔ z - (s - u * Gk p 0 x₀) ∈ latt δ := by
      rw [← latt_unit_iff hu'']
      have e1 : z - (s - u * Gk p 0 x₀) = ((offset (Surface.fk p) (Gk p) ξ k z - c) - ((s - u * Gk p 0 x₀) - c))
          + (Surface.fk p k (ξ z) * deriv ξ z)⁻¹ * Gk p k (ξ z) := by unfold offset; ring
      rw [e1, AddSubgroup.add_mem_cancel_left _ (sub_mem h2 h1)]
    have h4 : χ z ∈ lattSet δ p ↔ Gk p k (ξ z) ∈ latt δ := by
      constructor
      · rintro ⟨-, k', hk', hb', hG⟩
        have h5 := hc z hz k' hk' hb'
        have hv' := unit_pow D hFall hz (him z hz) hk' hb'
        have hv'' : (Surface.fk p k' (ξ z) * deriv ξ z)⁻¹ ^ 6 = 1 := by rw [inv_pow, hv', inv_one]
        rw [← latt_unit_iff hu'']
        have h6 := latt_unit hv'' hG
        have e1 : (Surface.fk p k (ξ z) * deriv ξ z)⁻¹ * Gk p k (ξ z) = (Surface.fk p k' (ξ z) * deriv ξ z)⁻¹ * Gk p k' (ξ z)
            + ((offset (Surface.fk p) (Gk p) ξ k' z - c) - (offset (Surface.fk p) (Gk p) ξ k z - c)) := by unfold offset; ring
        rw [e1]; exact add_mem h6 (sub_mem h5 h2)
      · intro hG; exact ⟨h.inner z hz, k, hk, hb, hG⟩
    rw [h4, h3]

/-! ### 5. shifting a chart -/

theorem shift {R : ℂ → ℂ} {M M' : Set ℂ} {rad : ℝ} {χ : ℂ → ℂ} (h : ModelChart R M (ball 0 rad) χ) (y : ℂ) (hM : ∀ z, z - y ∈ M ↔ z ∈ M') :
    ModelChart R M' (ball y rad) fun z => χ (z - y) := by
  have h1 := h.move (one_pow 6) (-y)
  have e0 : (fun z : ℂ => 1 * z + -y) = fun z => z - y := by ext z; ring
  rw [e0] at h1
  have e1 : (fun z : ℂ => z - y) ⁻¹' M = M' := by ext z; exact hM z
  have e2 : (fun z : ℂ => z - y) ⁻¹' ball 0 rad = ball y rad := by
    ext z; rw [mem_preimage, mem_ball_zero_iff, mem_ball_iff_norm]
  have e3 : (fun z : ℂ => χ (1 * z + -y)) = fun z => χ (z - y) := by ext z; congr 1; ring
  rw [e1, e2, e3] at h1; exact h1

/-! ### 6. the four kinds of charts -/

theorem align_plane (hp : Surface.IsParam p) (hL : IsLattice δ p) (c : LocalChart p) (hk : c.kind = .plane) : ∃ y, ‖y‖ ≤ 2 * δ ∧ Aligned δ c y := by
  have spec := c.spec
  obtain ⟨kind, χ, rad, rad_pos, spec', inj, near, corner, apex⟩ := c
  subst hk
  have hM : ModelChart (diskR (sextic p)) univ (ball 0 rad) χ := spec
  have h1 : FlatMap (diskR (sextic p)) (ball 0 rad) χ := hM.flatMap.mono isOpen_ball fun z hz => ⟨mem_univ z, hz⟩
  have hin : ∀ z ∈ ball (0:ℂ) rad, ‖χ z‖ < 1 := fun z hz => hM.inner z ⟨mem_univ z, hz⟩
  obtain ⟨c₀, hc₀⟩ := surfLatt_seen (devel K p hp) hL.step h1 (convex_ball _ _).isPreconnected hin
  obtain ⟨w, hw, hwn⟩ := Surface.near_latt hL.pos (-c₀)
  refine ⟨-c₀ - w, by rw [norm_sub_rev]; exact hwn, trivial, ?_⟩
  have hS := shift hM (M' := univ) (-c₀ - w) (fun z => by simp)
  show PlaneChart (diskR (sextic p)) (lattSet δ p) δ (-c₀ - w) rad fun z => χ (z - (-c₀ - w))
  refine ⟨hS.flatMap.mono isOpen_ball fun z hz => ⟨mem_univ z, hz⟩, fun z hz => hS.inner z ⟨mem_univ z, hz⟩, fun z hz => ?_⟩
  have hz' : z - (-c₀ - w) ∈ ball (0:ℂ) rad := by rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hz
  refine (hc₀ _ hz').trans ?_
  have e : z - (-c₀ - w) - c₀ = z + w := by ring
  rw [e]
  exact ⟨fun h => by simpa using sub_mem h hw, fun h => add_mem h hw⟩

theorem align_half (hW : WallCoordStmt) (hp : Surface.IsParam p) (hL : IsLattice δ p) (c : LocalChart p) (hk : c.kind = .half) :
    ∃ y, ‖y‖ ≤ 2 * δ ∧ Aligned δ c y := by
  have hδ := hL.pos
  obtain ⟨j, -, s₀, hwall⟩ := (hW K p hp c).2 hk
  have hcorner := c.corner
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  subst hk
  have hM : ModelChart (diskR (sextic p)) upH (ball 0 rad) χ := spec.1
  have hinj : InjOn χ (closure upH ∩ ball 0 rad) := inj
  have hwall : ∀ x : ℝ, |x| < rad → OnWall p j (χ x) (s₀ + x) := hwall
  have hcl : ∀ x : ℝ, (x:ℂ) ∈ closure upH := fun x => by rw [closure_upH]; simp
  have hnr : ∀ x : ℝ, ‖(x:ℂ)‖ = |x| := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]
  -- a point of the axis whose image is not `1`
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, |s| < rad ∧ χ s ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon 0 (by simpa using rad_pos)
    have h2 := hcon (rad / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h3 := hinj ⟨hcl 0, mem_ball_zero_iff.2 (by rw [hnr]; simpa using rad_pos)⟩
      ⟨hcl (rad / 2), mem_ball_zero_iff.2 (by rw [hnr, abs_of_pos (by linarith)]; linarith)⟩ (h1.trans h2.symm)
    have h4 : (0:ℝ) = rad / 2 := by exact_mod_cast h3
    linarith
  obtain ⟨x₀, hx₀, hx₀c⟩ := onWall_real hp (hwall s hs) hs1
  obtain ⟨κ, hκ, n, r, hr, hdev⟩ := dev_wall hp hL hx₀c
  obtain ⟨u, hu6, hnear, hlatt⟩ := anchor hp hL hM (hcl s) (by rw [hnr]; exact hs) hx₀
  obtain ⟨r', hr', hloc⟩ := hnear r hr
  have hG0 : Gk p 0 x₀ = κ + zeta⁻¹ ^ n * ((s₀ + s : ℝ) : ℂ) := hdev x₀ (by simpa using hr) j _ (by rw [← hx₀]; exact hwall s hs)
  -- the unit, from a second point
  have hunit : u * zeta⁻¹ ^ n = 1 := by
    set t := min (r' / 2) ((rad - |s|) / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have h1 : |s + t| < rad := by
      have := abs_add_le s t; rw [abs_of_pos ht0] at this; linarith [min_le_right (r' / 2) ((rad - |s|) / 2)]
    have h2 : ‖((s + t : ℝ) : ℂ) - s‖ < r' := by
      have e : ((s + t : ℝ) : ℂ) - s = (t : ℂ) := by push_cast; ring
      rw [e, hnr, abs_of_pos ht0]; linarith [min_le_left (r' / 2) ((rad - |s|) / 2)]
    obtain ⟨h5, h3, h4⟩ := hloc _ (hcl (s + t)) h2
    have hO := hwall (s + t) h1
    obtain ⟨x₁, hx₁, -⟩ := onWall_real hp hO h5
    rw [hx₁, cayInv_cay (by simp)] at h3 h4
    have h6 : |x₁ - x₀| < r := by
      have e : ((x₁:ℝ):ℂ) - x₀ = ((x₁ - x₀ : ℝ) : ℂ) := by push_cast; ring
      rwa [e, hnr] at h3
    have h7 := hdev x₁ h6 j _ (by rw [← hx₁]; exact hO)
    rw [h7, hG0] at h4
    have h8 : (t:ℂ) = u * zeta⁻¹ ^ n * t := by push_cast at h4 ⊢; linear_combination h4
    have ht0' : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    exact (mul_right_cancel₀ ht0' (by rw [one_mul]; exact h8)).symm
  -- the shift
  set m : ℤ := round (s₀ / (2 * δ)) with hm
  set y : ℝ := s₀ - 2 * δ * m with hy
  have hyn : |y| ≤ δ := by
    have h1 := abs_sub_round (s₀ / (2 * δ))
    rw [← hm] at h1
    have h2 : y = 2 * δ * (s₀ / (2 * δ) - m) := by rw [hy]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
    nlinarith
  have hS : ModelChart (diskR (sextic p)) upH (ball (y:ℂ) rad) fun z => χ (z - y) :=
    shift hM (y:ℂ) fun z => by show 0 < (z - (y:ℂ)).im ↔ 0 < z.im; simp
  refine ⟨(y:ℂ), by rw [hnr]; linarith, Complex.ofReal_im y, ?_⟩
  show HalfChart (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ (y:ℂ) rad fun z => χ (z - y)
  refine ⟨hS, fun z hz hz0 => ?_, fun x hx => ?_⟩
  · have hz' : z - (y:ℂ) ∈ upH ∩ ball 0 rad :=
      ⟨by show 0 < (z - (y:ℂ)).im; simpa using hz0, by rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.1 hz⟩
    rw [hlatt _ hz', hG0]
    have h1 : u * κ ∈ latt δ := latt_unit hu6 hκ
    have h2 : ((δ * ((2 * m : ℤ) : ℝ) : ℝ) : ℂ) ∈ latt δ := real_mem_latt _
    have e : z - (y:ℂ) - (s - u * (κ + zeta⁻¹ ^ n * ((s₀ + s : ℝ) : ℂ))) = (u * κ + ((δ * ((2 * m : ℤ) : ℝ) : ℝ) : ℂ)) + z := by
      rw [hy]; push_cast; linear_combination ((s₀:ℂ) + s) * hunit
    rw [e, AddSubgroup.add_mem_cancel_left _ (add_mem h1 h2)]
  · have hx' : |x - y| < rad := by
      have h1 := mem_ball_iff_norm.1 hx
      have e : (x:ℂ) - y = ((x - y : ℝ) : ℂ) := by push_cast; ring
      rwa [e, hnr] at h1
    have hO := hwall (x - y) hx'
    have e : ((x - y : ℝ) : ℂ) = (x:ℂ) - y := by push_cast; ring
    rw [e] at hO
    have e2 : s₀ + (x - y) = x + 2 * δ * m := by rw [hy]; ring
    rw [e2] at hO
    constructor
    · rintro ⟨j', s', h1, k, hk⟩
      have h2 := onWall_dist hp hL hO h1
      exact ⟨k - m, by push_cast; rw [hk] at h2; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨j, _, hO, k + m, by rw [hk]; push_cast; ring⟩

theorem align_wedge (hW : WallCoordStmt) (hp : Surface.IsParam p) (hL : IsLattice δ p) (c : LocalChart p) {i : Fin (K + 6 + 1)}
    (hk : c.kind = .wedge i) : ∃ y, ‖y‖ ≤ 2 * δ ∧ Aligned δ c y := by
  have hδ := hL.pos
  have hwall := (hW K p hp c).1 i hk
  have hc0 := c.center_corner hk
  have hz0 := c.zero_mem
  refine ⟨0, by rw [norm_zero]; positivity, ?_⟩
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  subst hk
  have hM : ModelChart (diskR (sextic p)) wedgeM (ball 0 rad) χ := spec.1
  have hwall : ∀ x : ℝ, 0 < x → x < rad → OnWall p i (χ x) x ∧ ∃ j < K + 7, (j + 1) % (K + 7) = i ∧
      OnWall p j (χ (omega * x)) ((if h : j < K + 6 then Surface.wallLen ⟨j, h⟩ p else wallInf p) - x) := hwall
  refine ⟨rfl, ?_⟩
  show (∀ z ∈ wedgeM ∩ ball 0 rad, (χ z ∈ lattSet δ p ↔ z ∈ latt δ)) ∧
      ∀ x : ℝ, 0 < x → x < rad → (χ x ∈ feetSet δ p ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2)) ∧
        (χ (omega * x) ∈ feetSet δ p ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2))
  constructor
  · obtain ⟨u, hu6, -, hlatt⟩ := anchor hp hL hM hz0 (by rw [norm_zero]; exact rad_pos) hc0
    intro z hz
    rw [hlatt z hz]
    have e : z - (0 - u * Gk p 0 (p.1 i)) = u * Gk p 0 (p.1 i) + z := by ring
    rw [e, AddSubgroup.add_mem_cancel_left _ (latt_unit hu6 (gk_corner hp hL i))]
  · intro x hx hx'
    obtain ⟨h1, j, hj, -, h2⟩ := hwall x hx hx'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (if h : j < K + 6 then Surface.wallLen ⟨j, h⟩ p else wallInf p) = δ * (2 * m + 1) := by
      split_ifs with h
      · exact hL.wall ⟨j, h⟩
      · exact hL.wall_inf
    rw [hm] at h2
    constructor
    · constructor
      · rintro ⟨j', s', h3, k, hk⟩; exact ⟨k, (onWall_dist hp hL h1 h3).trans hk⟩
      · rintro ⟨k, hk⟩; exact ⟨i, x, h1, k, hk⟩
    · constructor
      · rintro ⟨j', s', h3, k, hk⟩
        have h4 := onWall_dist hp hL h2 h3
        exact ⟨m - k - 1, by push_cast; rw [hk] at h4; linarith⟩
      · rintro ⟨k, hk⟩
        exact ⟨j, _, h2, m - k - 1, by rw [hk]; push_cast; ring⟩

/-- the developed position of a cone point is a lattice point, in both bands next to it -/
theorem gk_cone (hp : Surface.IsParam p) (hL : IsLattice δ p) (l : Fin (K + 1)) {k : ℕ} (hk : k ≤ K + 1)
    (hb : p.2.1 l ∈ band (nodeA p) (K + 1) k) : Gk p k (p.2.1 l) ∈ latt δ := by
  have D := devel K p hp
  have hn : nodeA p (l + 1) = p.2.1 l := by simp only [nodeA]; rw [dite_eq_left l.2]
  have hl := l.2
  rcases lt_trichotomy k (l + 1) with h | h | h
  · have hkl : k = l := by
      by_contra hne
      have h1 := hb.2 (by omega)
      have h2 := D.im_lt (show k + 1 < l + 1 by omega) (by omega)
      rw [hn] at h2; linarith
    subst hkl
    have := hL.step l l.2
    rwa [hn] at this
  · subst h
    have := D.base (l + 1) hk
    rw [hn] at this; rw [this]; exact zero_mem _
  · have h1 := hb.1
    have h2 := D.im_lt h hk
    rw [hn] at h2; linarith

theorem align_cone (hp : Surface.IsParam p) (hL : IsLattice δ p) (c : LocalChart p) {l : Fin (K + 1)} (hk : c.kind = .cone l) :
    ∃ y, ‖y‖ ≤ 2 * δ ∧ Aligned δ c y := by
  have hδ := hL.pos
  have D := devel K p hp
  refine ⟨0, by rw [norm_zero]; positivity, ?_⟩
  obtain ⟨kind, χ, rad, rad_pos, spec, inj, near, corner, apex⟩ := c
  subst hk
  have hd := spec.1
  have hin := spec.2.1
  have hc := spec.2.2.1
  have hf := spec.2.2.2.2
  refine ⟨rfl, ?_⟩
  show ∀ (s : ZMod 7) (z : ℂ), 0 < z.re → ‖z‖ ^ (6 / 7 : ℝ) < rad → (χ (e7 s * z ^ (6 / 7 : ℂ)) ∈ lattSet δ p ↔ z ∈ latt δ)
  intro s
  have hF := cone_flat rad_pos.le hd hf s
  have hconv : Convex ℝ (halfCone rad) := (convex_halfSpace_re_gt 0).inter (convex_ball _ _)
  have hinn : ∀ z ∈ halfCone rad, ‖χ (e7 s * z ^ (6 / 7 : ℂ))‖ < 1 := fun z hz => by
    refine mem_ball_zero_iff.1 (hin ?_)
    rw [mem_ball_zero_iff, norm_mul, norm_e7, one_mul, norm_pow67]
    exact ((mem_halfCone rad_pos.le).1 hz).2
  set ξ : ℂ → ℂ := fun z => cayInv (χ (e7 s * z ^ (6 / 7 : ℂ))) with hξ
  have hFξ : FlatMap (sextic p) (halfCone rad) ξ := hF.cayley hinn
  have him : ∀ z ∈ halfCone rad, 0 < (ξ z).im := fun z hz => cayInv_im (hinn z hz)
  obtain ⟨c₀, hc₀⟩ := offset_const D hL.step hFξ hconv.isPreconnected him
  -- `ξ` tends to the cone point at the apex
  have hξ0 : Tendsto (fun t : ℝ => ξ t) (𝓝[>] 0) (𝓝 (p.2.1 l)) := by
    have h1 : ContinuousAt (fun t : ℝ => e7 s * ((t ^ (6 / 7 : ℝ) : ℝ) : ℂ)) 0 := by
      have h2 : ContinuousAt (fun t : ℝ => t ^ (6 / 7 : ℝ)) 0 := Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
      exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2)
    have h3 : e7 s * (((0:ℝ) ^ (6 / 7 : ℝ) : ℝ) : ℂ) = 0 := by rw [Real.zero_rpow (by norm_num)]; simp
    have h4 : ContinuousAt χ (e7 s * (((0:ℝ) ^ (6 / 7 : ℝ) : ℝ) : ℂ)) := by
      rw [h3]; exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self rad_pos))).continuousAt
    have ha : 0 < (p.2.1 l).im := hp.pos l
    have h5 : ContinuousAt cayInv (χ (e7 s * (((0:ℝ) ^ (6 / 7 : ℝ) : ℝ) : ℂ))) := by
      rw [h3, hc]
      exact (cayInv_differentiableAt (norm_cay_lt ha)).continuousAt
    have h41 : ContinuousAt (fun t : ℝ => χ (e7 s * ((t ^ (6 / 7 : ℝ) : ℝ) : ℂ))) 0 :=
      ContinuousAt.comp (g := χ) (f := fun t : ℝ => e7 s * ((t ^ (6 / 7 : ℝ) : ℝ) : ℂ)) h4 h1
    have h6 := (ContinuousAt.comp (g := cayInv) (f := fun t : ℝ => χ (e7 s * ((t ^ (6 / 7 : ℝ) : ℝ) : ℂ))) h5 h41).tendsto
    simp only [Function.comp_def] at h6
    rw [h3, hc, cayInv_cay ha.le] at h6
    refine (h6.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [hξ]
    rw [Complex.ofReal_cpow ht'.le, ← r67]
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, (t:ℂ) ∈ halfCone rad := by
    have h1 : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1.eventually (ball_mem_nhds 0 (Real.rpow_pos_of_pos rad_pos (7 / 6 : ℝ)))] with t ht ht'
    exact ⟨by simpa using ht, ht'⟩
  -- the offset is a lattice point
  have hcl : c₀ ∈ latt δ := by
    refine latt_closed hδ fun η hη => ?_
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ Iic (K + 1), ξ t ∈ band (nodeA p) (K + 1) k →
        p.2.1 l ∈ band (nodeA p) (K + 1) k ∧ ‖Gk p k (ξ t) - Gk p k (p.2.1 l)‖ < η / 2 := by
      rw [Filter.eventually_all_finite (finite_Iic _)]
      intro k hk
      by_cases hb : p.2.1 l ∈ band (nodeA p) (K + 1) k
      · have h2 := (gk_cont hp hk) _ hb
        have h3 : ∀ᶠ w in 𝓝[band (nodeA p) (K + 1) k] (p.2.1 l), ‖Gk p k w - Gk p k (p.2.1 l)‖ < η / 2 := by
          filter_upwards [h2.eventually (ball_mem_nhds _ (half_pos hη))] with w hw using mem_ball_iff_norm.1 hw
        filter_upwards [hξ0.eventually (eventually_nhdsWithin_iff.1 h3)] with t ht htb
        exact ⟨hb, ht htb⟩
      · filter_upwards [hξ0.eventually ((Devel.isClosed_band _ _ k).isOpen_compl.mem_nhds hb)] with t ht htb
        exact absurd htb ht
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < η / 2 := nhdsWithin_le_nhds (gt_mem_nhds (half_pos hη))
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩ := ((h1.and h2).and hmem |>.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht4
    obtain ⟨k, hk, hb⟩ := D.exists_band (him _ ht3).le
    obtain ⟨h5, h6⟩ := ht1 k hk hb
    have h7 := hc₀ _ ht3 k hk hb
    have hu := unit_pow D hFξ ht3 (him _ ht3) hk hb
    set v := (Surface.fk p k (ξ t) * deriv ξ t)⁻¹ with hv
    have hv6 : v ^ 6 = 1 := by rw [hv, inv_pow, hu, inv_one]
    have h8 := gk_cone hp hL l hk h5
    -- `c₀` is near the lattice point `-(offset - c₀) - v G_k(a_l)`
    refine ⟨-(offset (Surface.fk p) (Gk p) ξ k t - c₀) - v * Gk p k (p.2.1 l), sub_mem (neg_mem h7) (latt_unit hv6 h8), ?_⟩
    have e : -(offset (Surface.fk p) (Gk p) ξ k t - c₀) - v * Gk p k (p.2.1 l) - c₀ = v * (Gk p k (ξ t) - Gk p k (p.2.1 l)) - t := by
      unfold offset; ring
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, sixth_norm hv6, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    linarith
  intro z hz hzr
  have hzm : z ∈ halfCone rad := (mem_halfCone rad_pos.le).2 ⟨hz, hzr⟩
  -- the lattice is seen at the offset `c₀`
  have key : ∀ k ≤ K + 1, ξ z ∈ band (nodeA p) (K + 1) k → (Gk p k (ξ z) ∈ latt δ ↔ z ∈ latt δ) := by
    intro k hk hb
    have h1 := add_mem (hc₀ z hzm k hk hb) hcl
    rw [sub_add_cancel] at h1
    have hu := unit_pow D hFξ hzm (him z hzm) hk hb
    have hv6 : (Surface.fk p k (ξ z) * deriv ξ z)⁻¹ ^ 6 = 1 := by rw [inv_pow, hu, inv_one]
    rw [← latt_unit_iff hv6]
    have e : z = offset (Surface.fk p) (Gk p) ξ k z + (Surface.fk p k (ξ z) * deriv ξ z)⁻¹ * Gk p k (ξ z) := by unfold offset; ring
    conv_rhs => rw [e]
    rw [AddSubgroup.add_mem_cancel_left _ h1]
  constructor
  · rintro ⟨-, k, hk, hb, hG⟩; exact (key k hk hb).1 hG
  · intro h
    obtain ⟨k, hk, hb⟩ := D.exists_band (him z hzm).le
    exact ⟨hinn z hzm, k, hk, hb, (key k hk hb).2 h⟩

end RoundLean.Assembly.Alignment

namespace RoundLean.Assembly

/-- `AlignStmt`, from the coordinate along the walls -/
theorem align_of (hW : WallCoordStmt) : AlignStmt := by
  intro K p δ hp hL c
  rcases hk : c.kind with _ | _ | i | l
  · exact Alignment.align_plane hp hL c hk
  · exact Alignment.align_half hW hp hL c hk
  · exact Alignment.align_wedge hW hp hL c hk
  · exact Alignment.align_cone hp hL c hk

/-- **the lattice and the feet are at their places in every chart** (`AlignStmt`) -/
theorem alignStmt : AlignStmt := align_of wallCoordStmt

end RoundLean.Assembly
