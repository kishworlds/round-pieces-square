/-
The finite mesh (`MeshStmt` in `Assembly/Steps.lean`).  The feet on the walls are numbered by the length along the wall
(`Mesh/Walls.lean`); the edges between consecutive feet are the edges on the walls of the mesh (`Mesh/EdgeSum.lean`).
-/
import RoundLean.Mesh.Walls
import RoundLean.Mesh.EdgeSum

open Metric Set Filter Topology

namespace RoundLean.Assembly.Walls

variable {K : ℕ}

/-! ### 1. the numbers -/

/-- the distance of the foot `k` from the corner `j`; `k = 0` and `k = N j + 1` are the two corners -/
noncomputable def ss (p : Par K) (δ : ℝ) (N : ℕ → ℕ) (j k : ℕ) : ℝ := if k = 0 then 0 else if k = N j + 1 then lw p j else δ * (2 * k - 1 / 2)
/-- the angle of the foot `k` of the wall `j` -/
noncomputable def tt (p : Par K) (δ : ℝ) (N : ℕ → ℕ) (Θ : ℝ → ℝ) (j k : ℕ) : ℝ := Θ (aw p j + ss p δ N j k)
/-- the vertex of the mesh at the foot `k` of the wall `j` -/
noncomputable def ww (p : Par K) (δ : ℝ) (N : ℕ → ℕ) (Θ : ℝ → ℝ) (j k : ℕ) : Vx :=
  if k = 0 then .inr (j, .tip) else if k = N j + 1 then .inr ((j + 1) % (K + 7), .tip) else if k ≤ 3 then .inr (j, .foot .one (k - 1))
    else if N j < k + 3 then .inr ((j + 1) % (K + 7), .foot .two (N j - k)) else .inl (circ (tt p δ N Θ j k))

/-- everything that is chosen before the mesh -/
structure Ctx (p : Par K) (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) (N : ℕ → ℕ) (Θ : ℝ → ℝ) : Prop where
  hp : Surface.IsParam p
  hG : Good A δ
  hA : ∀ i, Aligned δ (A.ch i) (y i)
  hW : WallCoordStmt
  mono : StrictMono Θ
  per : ∀ s, Θ (s + lenT p) = Θ s + 2 * Real.pi
  zero : Θ 0 = 0
  len : ∀ x, Θ (lenA p x) = ang x
  lat : ∀ j < K + 7, lw p j = δ * (2 * N j + 1)
  big : ∀ j < K + 7, 100 * δ ≤ lw p j
  small : ∀ i, 100 * δ ≤ A.rad i

theorem mod_inj {j j' : ℕ} (hj : j < K + 7) (hj' : j' < K + 7) (h : (j + 1) % (K + 7) = (j' + 1) % (K + 7)) : j = j' := by
  rcases (show j + 1 ≤ K + 7 from hj).lt_or_eq with h1 | h1 <;> rcases (show j' + 1 ≤ K + 7 from hj').lt_or_eq with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, h1, Nat.mod_self] at h; omega
  · omega

/-! ### 2. the names of the feet -/

theorem flat_one (k : ℕ) : (CV.foot .one k).flat = ((3 / 2 + 2 * k : ℝ) : ℂ) := by
  simp only [CV.flat, CV.strip, SV.pos]
  apply Complex.ext <;> simp

theorem flat_two (k : ℕ) : (CV.foot .two k).flat = omega * ((3 / 2 + 2 * k : ℝ) : ℂ) := by
  have h : (CV.foot .two k).flat = mir120 (CV.foot .one k).flat := rfl
  rw [h, flat_one, mir120, Complex.conj_ofReal]

theorem foot_tabulated {k : ℕ} (hk : k ≤ 2) (s : Wall) : (CV.foot s k).Tabulated := by
  have h : ∀ k ≤ 2, (CV.foot .one k).tab ≠ none := by decide +kernel
  cases s
  · exact Or.inr (Or.inl (h k hk))
  · exact Or.inr (Or.inr (h k hk))

theorem foot_flat {k : ℕ} (hk : 3 ≤ k) (s : Wall) : ¬ (CV.foot s k).Tabulated := by
  have h : ¬ (CV.foot .one k).Tabulated := ((house_far hk).1 _ (by simp [CC.verts])).not_tab
  cases s
  · exact h
  · have := CV.tabulated_mirror (v := .foot .one k)
    exact fun h2 => h (this.1 h2)

theorem ridge_flat (s : Wall) (k : ℕ) : ‖(CV.ridge s k).flat‖ ≤ 2 * k + 7 / 2 := by
  have h : ‖(CV.ridge .one k).flat‖ ≤ 2 * k + 7 / 2 := by
    have e : (CV.ridge .one k).flat = ((3 / 2 + 2 * k : ℝ) : ℂ) + ((1.543689013 : ℝ) : ℂ) * Complex.I := by
      simp only [CV.flat, CV.strip, SV.pos]
      apply Complex.ext <;> simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num)]
    norm_num
    linarith
  cases s
  · exact h
  · have e : (CV.ridge .two k).flat = mir120 (CV.ridge .one k).flat := rfl
    rw [e, norm_mir120]; exact h

theorem real_mem_wedge {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∈ closure wedgeM ∧ omega * (x : ℂ) ∈ closure wedgeM := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [wedge_closure]
  refine ⟨⟨by simp, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mir120_im]; simp; positivity
  · rw [Complex.im_mul_ofReal]; simp only [omega]; positivity
  · rw [mir120_im, Complex.im_mul_ofReal, Complex.re_mul_ofReal]; simp only [omega]
    apply le_of_eq; ring

section ctx
variable {p : Par K} {A : Atlas p} {δ : ℝ} {y : Fin A.num → ℂ} {N : ℕ → ℕ} {Θ : ℝ → ℝ} (C : Ctx p A δ y N Θ)
include C

theorem Ctx.pos : 0 < δ := C.hG.pos

theorem Ctx.N_big {j : ℕ} (hj : j < K + 7) : 49 ≤ N j := by
  have h1 := C.big j hj
  rw [C.lat j hj, mul_comm (100:ℝ)] at h1
  have h2 := le_of_mul_le_mul_left h1 C.pos
  have h3 : (49:ℝ) < N j + 1 := by linarith
  have : 49 < N j + 1 := by exact_mod_cast h3
  omega

theorem Ctx.ss_mid {j k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ N j) : ss p δ N j k = δ * (2 * k - 1 / 2) := by
  unfold ss; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Ctx.ss_mem {j k : ℕ} (hj : j < K + 7) (h1 : 1 ≤ k) (h2 : k ≤ N j) : 0 < ss p δ N j k ∧ ss p δ N j k < lw p j := by
  have hδ := C.pos
  rw [C.ss_mid h1 h2, C.lat j hj]
  have a : (1:ℝ) ≤ k := by exact_mod_cast h1
  have b : (k:ℝ) ≤ N j := by exact_mod_cast h2
  exact ⟨mul_pos hδ (by linarith), mul_lt_mul_of_pos_left (by linarith) hδ⟩

/-- the steps between the feet are positive and at most `2δ` -/
theorem Ctx.ss_step {j k : ℕ} (hj : j < K + 7) (hk : k ≤ N j) : ss p δ N j k < ss p δ N j (k + 1) ∧ ss p δ N j (k + 1) ≤ ss p δ N j k + 2 * δ := by
  have hδ := C.pos
  have hN := C.N_big hj
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [C.ss_mid (le_refl 1) (by omega)]
    unfold ss; rw [ite_eq_left rfl]; push_cast; constructor <;> linarith
  rcases hk.lt_or_eq with h1 | h1
  · rw [C.ss_mid h0 hk, C.ss_mid (show 1 ≤ k + 1 by omega) h1]; push_cast; constructor <;> linarith
  · have e : ss p δ N j (k + 1) = lw p j := by unfold ss; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e, C.ss_mid h0 hk, C.lat j hj, h1]; constructor <;> linarith

theorem Ctx.onWall {j k : ℕ} (hj : j < K + 7) (h1 : 1 ≤ k) (h2 : k ≤ N j) : OnWall p j (circ (tt p δ N Θ j k)) (ss p δ N j k) := by
  obtain ⟨a, b⟩ := C.ss_mem hj h1 h2
  exact onWall_theta C.per C.zero C.len C.hp hj a b

theorem Ctx.of_onWall {j : ℕ} {w : ℂ} {s : ℝ} (h : OnWall p j w s) : j < K + 7 ∧ 0 < s ∧ s < lw p j ∧ w = circ (Θ (aw p j + s)) :=
  Walls.of_onWall C.per C.zero C.len C.hp h

/-- a point of the wall `j` at the distance of the foot `k` -/
theorem Ctx.eq_foot {j k : ℕ} {w : ℂ} {s : ℝ} (h : OnWall p j w s) (h1 : 1 ≤ k) (h2 : k ≤ N j) (e : s = δ * (2 * k - 1 / 2)) :
    w = circ (tt p δ N Θ j k) := by
  rw [(C.of_onWall h).2.2.2]; unfold tt; rw [C.ss_mid h1 h2, e]

/-! ### 3. the boundary data -/

theorem Ctx.ww_zero (j : ℕ) : ww p δ N Θ j 0 = .inr (j, .tip) := by unfold ww; rw [ite_eq_left rfl]
theorem Ctx.ww_last (j : ℕ) : ww p δ N Θ j (N j + 1) = .inr ((j + 1) % (K + 7), .tip) := by
  unfold ww; rw [ite_eq_right (by omega), ite_eq_left rfl]
theorem Ctx.ww_one {j k : ℕ} (hj : j < K + 7) (hk : k < 3) : ww p δ N Θ j (k + 1) = .inr (j, .foot .one k) := by
  have hN := C.N_big hj
  unfold ww; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
theorem Ctx.ww_two {j k : ℕ} (hj : j < K + 7) (hk : k < 3) : ww p δ N Θ j (N j - k) = .inr ((j + 1) % (K + 7), .foot .two k) := by
  have hN := C.N_big hj
  unfold ww; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show N j - (N j - k) = k by omega]
theorem Ctx.ww_mid {j k : ℕ} (h1 : 4 ≤ k) (h2 : k + 3 ≤ N j) : ww p δ N Θ j k = .inl (circ (tt p δ N Θ j k)) := by
  unfold ww; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Ctx.kinds {j k : ℕ} (hj : j < K + 7) (hk : k ≤ N j) : k = 0 ∨ (∃ m < 3, k = m + 1) ∨ (∃ m < 3, k = N j - m) ∨ (4 ≤ k ∧ k + 3 ≤ N j) := by
  have hN := C.N_big hj
  rcases Nat.lt_or_ge k 4 with h | h
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨k - 1, by omega, by omega⟩)
  · rcases Nat.lt_or_ge (N j) (k + 3) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl ⟨N j - k, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

/-- different feet are different vertices -/
theorem Ctx.ww_inj {j k j' k' : ℕ} (hj : j < K + 7) (hj' : j' < K + 7) (hk : k ≤ N j) (hk' : k' ≤ N j')
    (h : ww p δ N Θ j k = ww p δ N Θ j' k') : j = j' ∧ k = k' := by
  rcases C.kinds hj hk with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨h1, h2⟩ <;>
    rcases C.kinds hj' hk' with rfl | ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩ | ⟨h1', h2'⟩
  · rw [C.ww_zero, C.ww_zero] at h; simp at h; exact ⟨h, rfl⟩
  · rw [C.ww_zero, C.ww_one hj' hm'] at h; simp at h
  · rw [C.ww_zero, C.ww_two hj' hm'] at h; simp at h
  · rw [C.ww_zero, C.ww_mid h1' h2'] at h; simp at h
  · rw [C.ww_one hj hm, C.ww_zero] at h; simp at h
  · rw [C.ww_one hj hm, C.ww_one hj' hm'] at h; simp at h; exact ⟨h.1, by omega⟩
  · rw [C.ww_one hj hm, C.ww_two hj' hm'] at h; simp at h
  · rw [C.ww_one hj hm, C.ww_mid h1' h2'] at h; simp at h
  · rw [C.ww_two hj hm, C.ww_zero] at h; simp at h
  · rw [C.ww_two hj hm, C.ww_one hj' hm'] at h; simp at h
  · rw [C.ww_two hj hm, C.ww_two hj' hm'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, CV.foot.injEq, true_and] at h
    obtain rfl := mod_inj hj hj' h.1
    exact ⟨rfl, by omega⟩
  · rw [C.ww_two hj hm, C.ww_mid h1' h2'] at h; simp at h
  · rw [C.ww_mid h1 h2, C.ww_zero] at h; simp at h
  · rw [C.ww_mid h1 h2, C.ww_one hj' hm'] at h; simp at h
  · rw [C.ww_mid h1 h2, C.ww_two hj' hm'] at h; simp at h
  · rw [C.ww_mid h1 h2, C.ww_mid h1' h2'] at h
    have a := C.onWall hj (show 1 ≤ k by omega) hk
    have b := C.onWall hj' (show 1 ≤ k' by omega) hk'
    rw [Sum.inl_injective h] at a
    obtain ⟨rfl, e⟩ := onWall_unique C.hp a b
    refine ⟨rfl, ?_⟩
    rw [C.ss_mid (by omega) hk, C.ss_mid (by omega) hk'] at e
    have := mul_left_cancel₀ C.pos.ne' e
    have : (k:ℝ) = k' := by linarith
    exact_mod_cast this

/-- wall 1 of a chart at a corner -/
theorem Ctx.wall_one {c : LocalChart p} {j : Fin (K + 6 + 1)} (hc : c.kind = .wedge j) {x : ℝ} (h0 : 0 < x) (h1 : x < c.rad) :
    OnWall p j (c.χ x) x := ((C.hW K p C.hp c).1 j hc x h0 h1).1

/-- wall 2 of a chart at a corner -/
theorem Ctx.wall_two {c : LocalChart p} {j₀ : Fin (K + 6 + 1)} (hc : c.kind = .wedge j₀) {j : ℕ} (hj : j < K + 7) (hj₀ : (j₀ : ℕ) = (j + 1) % (K + 7))
    {x : ℝ} (h0 : 0 < x) (h1 : x < c.rad) : OnWall p j (c.χ (omega * x)) (lw p j - x) := by
  obtain ⟨j', hj', e, h⟩ := ((C.hW K p C.hp c).1 j₀ hc x h0 h1).2
  obtain rfl := mod_inj hj' hj (e.trans hj₀)
  exact h

/-- **the boundary of the mesh** -/
theorem Ctx.bdry {η : ℝ} (hη : ∀ j < K + 7, ∀ k ≤ N j, tt p δ N Θ j (k + 1) - tt p δ N Θ j k < η) :
    MeshBdry p δ η N (tt p δ N Θ) (ww p δ N Θ) where
  large j hj := by have := C.N_big hj; omega
  first j _ := by unfold tt ss; rw [ite_eq_left rfl, add_zero]; exact theta_corner C.per C.len C.hp j
  last j hj := by
    unfold tt ss; rw [ite_eq_right (by omega), ite_eq_left rfl, ← aw_succ C.hp hj]; exact theta_corner C.per C.len C.hp (j + 1)
  mono j hj k hk := C.mono (by linarith [(C.ss_step hj hk).1])
  fine := hη
  tip₁ j _ := C.ww_zero j
  tip₂ j _ := C.ww_last j
  near₁ j hj k hk := C.ww_one hj hk
  near₂ j hj k hk := C.ww_two hj hk
  far j _ k h1 h2 := C.ww_mid h1 h2
  chart₁ j hj c hc k hk hx := by
    obtain ⟨i, hc, rfl⟩ := hc
    have hδ := C.pos
    exact (C.eq_foot (C.wall_one hc (by positivity) hx) (show 1 ≤ k + 1 by omega) hk (by push_cast; ring)).symm
  chart₂ j hj c hc k hk hx := by
    obtain ⟨i, hc, hi⟩ := hc
    have hδ := C.pos
    refine (C.eq_foot (C.wall_two hc hj hi (by positivity) hx) (show 1 ≤ N j - k by omega) (by omega) ?_).symm
    rw [C.lat j hj, Nat.cast_sub hk.le]; ring

/-! ### 4. the feet in the charts at the corners -/

theorem Ctx.y_zero {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) : y i = 0 := by
  have h := (C.hA i).1
  rw [hk] at h; exact h

theorem Ctx.put_wedge {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) (z : ℂ) : (A.ch i).put δ (y i) z = δ * z := by
  unfold LocalChart.put; rw [hk, C.y_zero hk, sub_zero]; rfl

omit C in
theorem place_inr {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {v : CV} (hv : v.Tabulated) :
    (A.ch i).place δ (y i) (cornerPV v) = .inr ((j₀ : ℕ), v) := by
  rw [show cornerPV v = .inr v from cornerPV_inr.2 ⟨hv, rfl⟩]
  show (Sum.inr ((A.ch i).kind.cornerNo, v) : Vx) = _
  rw [hk]; rfl

theorem Ctx.place_inl {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {v : CV} (hv : ¬ v.Tabulated) :
    (A.ch i).place δ (y i) (cornerPV v) = .inl ((A.ch i).χ (δ * v.flat)) := by
  rw [show cornerPV v = .inl v.flat from cornerPV_inl.2 ⟨hv, rfl⟩]
  show (Sum.inl ((A.ch i).χ ((A.ch i).put δ (y i) v.flat)) : Vx) = _
  rw [C.put_wedge hk]

theorem Ctx.norm_flat (z : ℂ) : ‖(δ:ℂ) * z‖ = δ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg C.pos.le]

theorem Ctx.in_flat {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {v : CV} (h : ¬ v.Tabulated → δ * ‖v.flat‖ < 3 / 4 * A.rad i) :
    In A δ y i (cornerPV v) := by
  intro z hz
  obtain ⟨h1, rfl⟩ := cornerPV_inl.1 hz
  rw [C.put_wedge hk, C.norm_flat]; exact h h1

omit C in
theorem norm_foot (s : Wall) (k : ℕ) : ‖(CV.foot s k).flat‖ = 3 / 2 + 2 * k := by
  cases s
  · rw [flat_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [flat_two, norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- the radius of a chart at a corner is at most the length of the walls -/
theorem Ctx.rad_le_lw {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) :
    A.rad i ≤ lw p j₀ ∧ ∀ j < K + 7, (j₀ : ℕ) = (j + 1) % (K + 7) → A.rad i ≤ lw p j := by
  have h0 := A.rad_le i
  have h1 := A.rad_pos i
  constructor
  · by_contra hc
    have hc := not_le.1 hc
    have h2 := lw_pos C.hp j₀.2
    have := (C.of_onWall (C.wall_one hk h2 (by linarith))).2.2.1
    exact lt_irrefl _ this
  · intro j hj e
    by_contra hc
    have hc := not_le.1 hc
    have h2 := lw_pos C.hp hj
    have := (C.of_onWall (C.wall_two hk hj e h2 (by linarith))).2.1
    linarith

/-- a foot that is seen inside three quarters of a chart at a corner is not near the other end of the wall -/
theorem Ctx.foot_index {i : Fin A.num} {j k : ℕ} (hj : j < K + 7) (hr : A.rad i ≤ lw p j) (h : k ≤ 2 ∨ δ * (3 / 2 + 2 * k) < 3 / 4 * A.rad i) :
    k + 4 ≤ N j := by
  have hN := C.N_big hj
  rcases h with h | h
  · omega
  · have h1 : δ * (3 / 2 + 2 * k) < δ * (3 / 4 * (2 * N j + 1)) := by have := C.lat j hj; nlinarith
    have h2 := lt_of_mul_lt_mul_left h1 C.pos.le
    have h3 : (49:ℝ) ≤ N j := by exact_mod_cast hN
    have h4 : (k:ℝ) + 4 < N j + 1 := by linarith
    have : k + 4 < N j + 1 := by exact_mod_cast h4
    omega

theorem Ctx.place_one {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {k : ℕ} (h : k ≤ 2 ∨ δ * (3 / 2 + 2 * k) < 3 / 4 * A.rad i) :
    (A.ch i).place δ (y i) (cornerPV (.foot .one k)) = ww p δ N Θ j₀ (k + 1) := by
  have hδ := C.pos
  have hi := C.foot_index j₀.2 (C.rad_le_lw hk).1 h
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · rw [place_inr hk (foot_tabulated (by omega) _), C.ww_one j₀.2 h3]
  · have h4 := h.resolve_left (by omega)
    rw [C.place_inl hk (foot_flat h3 _), C.ww_mid (by omega) (by omega), flat_one, ← Complex.ofReal_mul]
    exact congrArg Sum.inl (C.eq_foot (C.wall_one hk (by positivity) (by linarith [A.rad_le i, A.rad_pos i])) (show 1 ≤ k + 1 by omega) (by omega)
      (by push_cast; ring))

theorem Ctx.place_two {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {j : ℕ} (hj : j < K + 7) (hj₀ : (j₀ : ℕ) = (j + 1) % (K + 7))
    {k : ℕ} (h : k ≤ 2 ∨ δ * (3 / 2 + 2 * k) < 3 / 4 * A.rad i) :
    (A.ch i).place δ (y i) (cornerPV (.foot .two k)) = ww p δ N Θ j (N j - k) := by
  have hδ := C.pos
  have hi := C.foot_index hj ((C.rad_le_lw hk).2 j hj hj₀) h
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · rw [place_inr hk (foot_tabulated (by omega) _), C.ww_two hj h3, hj₀]
  · have h4 := h.resolve_left (by omega)
    have e : (δ : ℂ) * (omega * ((3 / 2 + 2 * k : ℝ) : ℂ)) = omega * ((δ * (3 / 2 + 2 * k) : ℝ) : ℂ) := by push_cast; ring
    rw [C.place_inl hk (foot_flat h3 _), C.ww_mid (by omega) (by omega), flat_two, e]
    refine congrArg Sum.inl (C.eq_foot (C.wall_two hk hj hj₀ (by positivity) (by linarith [A.rad_le i, A.rad_pos i])) (show 1 ≤ N j - k by omega) (by omega) ?_)
    rw [C.lat j hj, Nat.cast_sub (by omega)]; ring

theorem Ctx.place_tip {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) :
    (A.ch i).place δ (y i) (cornerPV .tip) = ww p δ N Θ j₀ 0 ∧
      ∀ j, (j₀ : ℕ) = (j + 1) % (K + 7) → (A.ch i).place δ (y i) (cornerPV .tip) = ww p δ N Θ j (N j + 1) := by
  rw [place_inr hk (Or.inl rfl), C.ww_zero]
  exact ⟨rfl, fun j e => by rw [C.ww_last, e]⟩

/-! ### 5. every step along a wall is an edge of the mesh -/

/-- the edge `(ww j k, ww j (k+1))` is an edge on a wall in some chart, in a cell with a vertex off the walls -/
def Shown (p : Par K) (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) (N : ℕ → ℕ) (Θ : ℝ → ℝ) (j k : ℕ) : Prop :=
  ∃ i, ∃ T ∈ (A.ch i).kind.pat, ∃ a b c, (a, b) ∈ cyc T ∧ In A δ y i a ∧ (A.ch i).kind.WallEdge a b ∧
    (ww p δ N Θ j k, ww p δ N Θ j (k + 1)) = ((A.ch i).place δ (y i) a, (A.ch i).place δ (y i) b) ∧ c ∈ T ∧ In A δ y i c ∧ (A.ch i).kind.OffWall c

/-- the ridges are off the walls -/
theorem Ctx.ridge_off {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) (s : Wall) (m : ℕ) (h : δ * (2 * m + 7 / 2) < 3 / 4 * A.rad i) :
    In A δ y i (cornerPV (.ridge s m)) ∧ (A.ch i).kind.OffWall (cornerPV (.ridge s m)) := by
  refine ⟨C.in_flat hk fun _ => (mul_le_mul_of_nonneg_left (ridge_flat s m) C.pos.le).trans_lt h, ?_⟩
  rw [hk]
  by_cases ht : (CV.ridge s m).Tabulated
  · rw [show cornerPV (.ridge s m) = .inr (.ridge s m) from cornerPV_inr.2 ⟨ht, rfl⟩]
    exact ⟨by simp, by simp⟩
  · rw [show cornerPV (.ridge s m) = .inl (CV.ridge s m).flat from cornerPV_inl.2 ⟨ht, rfl⟩]
    exact (flat_mem (v := .ridge s m) trivial ht).2 fun h => h

/-- the general form of a shown edge at a corner -/
theorem Ctx.shown_corner {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {c : CC} (hc : c.Valid) {u w : CV} {s : Wall} {m j k : ℕ}
    (h1 : (u, w) ∈ cyc c.verts) (h2 : CC.Bdry u w) (h3 : CV.ridge s m ∈ c.verts) (hm : δ * (2 * m + 7 / 2) < 3 / 4 * A.rad i)
    (hu : ¬ u.Tabulated → δ * ‖u.flat‖ < 3 / 4 * A.rad i) (e1 : ww p δ N Θ j k = (A.ch i).place δ (y i) (cornerPV u))
    (e2 : ww p δ N Θ j (k + 1) = (A.ch i).place δ (y i) (cornerPV w)) : Shown p A δ y N Θ j k := by
  obtain ⟨h4, h5⟩ := C.ridge_off hk s m hm
  refine ⟨i, c.verts.map cornerPV, by rw [hk]; exact ⟨c, hc, rfl⟩, cornerPV u, cornerPV w, cornerPV (.ridge s m), ?_, C.in_flat hk hu, ?_, ?_,
    List.mem_map_of_mem h3, h4, h5⟩
  · rw [cyc_map]; exact List.mem_map.2 ⟨_, h1, rfl⟩
  · rw [hk]; exact ⟨u, w, h2, rfl, rfl⟩
  · rw [e1, e2]

theorem Ctx.shown_one {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) (m : ℕ) (h : δ * (2 * m + 7 / 2) < 3 / 4 * A.rad i) :
    Shown p A δ y N Θ j₀ (m + 1) := by
  have hδ := C.pos
  refine C.shown_corner hk (c := .H .one m) trivial (u := .foot .one m) (w := .foot .one (m + 1)) (s := .one) (m := m) (by simp [CC.verts, cyc])
    (Or.inr (Or.inr (Or.inr ⟨m, rfl, rfl⟩))) (by simp [CC.verts]) h (fun _ => by rw [norm_foot]; nlinarith) (C.place_one hk (Or.inr (by nlinarith))).symm
    (C.place_one hk (Or.inr (by push_cast; nlinarith))).symm

theorem Ctx.shown_two {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {j : ℕ} (hj : j < K + 7) (hj₀ : (j₀ : ℕ) = (j + 1) % (K + 7))
    (m : ℕ) (h : δ * (2 * m + 7 / 2) < 3 / 4 * A.rad i) : Shown p A δ y N Θ j (N j - (m + 1)) := by
  have hδ := C.pos
  have h1 : δ * (3 / 2 + 2 * ((m + 1 : ℕ) : ℝ)) < 3 / 4 * A.rad i := by push_cast; nlinarith
  have hi := C.foot_index hj ((C.rad_le_lw hk).2 j hj hj₀) (Or.inr h1)
  refine C.shown_corner hk (c := .H .two m) trivial (u := .foot .two (m + 1)) (w := .foot .two m) (s := .two) (m := m) (by rw [CC.verts_H2]; simp [cyc])
    (Or.inl ⟨m, rfl, rfl⟩) (by rw [CC.verts_H2]; simp) h (fun _ => by rw [norm_foot]; exact h1) (C.place_two hk hj hj₀ (Or.inr h1)).symm ?_
  rw [C.place_two hk hj hj₀ (k := m) (Or.inr (by nlinarith)), show N j - (m + 1) + 1 = N j - m by omega]

theorem Ctx.shown_tip {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) : Shown p A δ y N Θ j₀ 0 ∧
    ∀ j < K + 7, (j₀ : ℕ) = (j + 1) % (K + 7) → Shown p A δ y N Θ j (N j) := by
  have hδ := C.pos
  have h : δ * (2 * ((0 : ℕ) : ℝ) + 7 / 2) < 3 / 4 * A.rad i := by have := C.small i; push_cast; linarith
  constructor
  · exact C.shown_corner hk (c := .K) trivial (u := .tip) (w := .foot .one 0) (s := .one) (m := 0) (by simp [CC.verts, cyc])
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by simp [CC.verts]) h (fun h => absurd (Or.inl rfl) h) (C.place_tip hk).1.symm
      (C.place_one hk (Or.inl (by omega))).symm
  · intro j hj hj₀
    have := C.place_two hk hj hj₀ (k := 0) (Or.inl (by omega))
    rw [Nat.sub_zero] at this
    exact C.shown_corner hk (c := .K) trivial (u := .foot .two 0) (w := .tip) (s := .one) (m := 0) (by simp [CC.verts, cyc])
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simp [CC.verts]) h (fun h => absurd (foot_tabulated (by omega) _) h) this.symm ((C.place_tip hk).2 j hj₀).symm

/-- the half-plane charts see the feet at their places -/
theorem Ctx.half_feet {i : Fin A.num} (hk : (A.ch i).kind = .half) : (y i).im = 0 ∧
    ∀ x : ℝ, ‖(x : ℂ) - y i‖ < (A.ch i).rad → ((A.ch i).χ (x - y i) ∈ feetSet δ p ↔ ∃ k : ℤ, x = δ * (2 * k + 3 / 2)) := by
  have h := C.hA i
  unfold Aligned at h
  rw [hk] at h
  refine ⟨h.1, fun x hx => ?_⟩
  have h2 : HalfChart (diskR (sextic p)) (lattSet δ p) (feetSet δ p) δ (y i) (A.ch i).rad ((A.ch i).al (y i)) := h.2
  exact h2.feet x (mem_ball_iff_norm.2 hx)

theorem Ctx.put_half {i : Fin A.num} (hk : (A.ch i).kind = .half) (z : ℂ) : (A.ch i).put δ (y i) z = δ * z - y i := by
  unfold LocalChart.put; rw [hk]; rfl

omit C in
theorem house_mem (m : ℤ) : ∃ T ∈ (Kind.half : Kind K).pat, ((.inl (3 / 2 + 2 * m), .inl (3 / 2 + 2 * (m + 1))) : PV × PV) ∈ cyc T ∧
    (.inl (3 / 2 + 2 * m + ((1.543689013 : ℝ) : ℂ) * Complex.I) : PV) ∈ T := by
  refine ⟨_, ⟨_, ⟨.house m, trivial, rfl⟩, rfl⟩, ?_, ?_⟩
  · have e1 : (3 / 2 + 2 * (m : ℂ)) = (SV.foot m).pos + 3 / 2 := by simp only [SV.pos]; apply Complex.ext <;> simp; ring
    have e2 : (3 / 2 + 2 * ((m : ℂ) + 1)) = (SV.foot (m + 1)).pos + 3 / 2 := by simp only [SV.pos]; apply Complex.ext <;> simp; ring
    rw [e1, e2]
    simp only [SC.poly, SC.verts, List.map, cyc]
    simp
  · have e1 : 3 / 2 + 2 * (m : ℂ) + ((1.543689013 : ℝ) : ℂ) * Complex.I = (SV.ridge m).pos + 3 / 2 := by
      simp only [SV.pos]; apply Complex.ext <;> simp; ring
    rw [e1]
    simp only [SC.poly, SC.verts, List.map]
    simp

/-- **every step along a wall is an edge of the mesh** -/
theorem Ctx.shown {j k : ℕ} (hj : j < K + 7) (hk : k ≤ N j) : Shown p A δ y N Θ j k := by
  have hδ := C.pos
  have hN := C.N_big hj
  have hj1 : (j + 1) % (K + 7) < K + 6 + 1 := Nat.mod_lt _ (by omega)
  obtain ⟨i₀, hi₀⟩ := exists_wedge A ⟨j, hj⟩
  obtain ⟨i₁, hi₁⟩ := exists_wedge A ⟨(j + 1) % (K + 7), hj1⟩
  have r₀ := C.small i₀
  have r₁ := C.small i₁
  -- near the two corners
  rcases Nat.lt_or_ge k 4 with h1 | h1
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact (C.shown_tip hi₀).1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
      exact C.shown_one hi₀ m (by nlinarith)
  rcases Nat.lt_or_ge (N j) (k + 4) with h2 | h2
  · rcases hk.eq_or_lt with rfl | h3
    · exact (C.shown_tip hi₁).2 j hj rfl
    · obtain ⟨m, hm, rfl⟩ : ∃ m, m ≤ 2 ∧ k = N j - (m + 1) := ⟨N j - k - 1, by omega, by omega⟩
      have hm : (m:ℝ) ≤ 2 := by exact_mod_cast hm
      exact C.shown_two hi₁ hj rfl m (by nlinarith)
  -- in the middle: a chart whose half ball contains the foot
  have hw := C.onWall hj (show 1 ≤ k by omega) hk
  have hs := C.ss_mid (p := p) (δ := δ) (j := j) (show 1 ≤ k by omega) hk
  have hcn : ‖circ (tt p δ N Θ j k)‖ = 1 := by unfold circ; exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨i, t, ⟨ht1, ht2⟩, ht3⟩ := mem_iUnion.1 (A.cover (mem_closedBall_zero_iff.2 hcn.le))
  have ht2 := mem_ball_zero_iff.1 ht2
  have hrp := A.rad_pos i
  have hrl := A.rad_le i
  have hrs := C.small i
  have htM : t ∉ (A.ch i).kind.M := fun h => by
    have := ((A.ch i).norm_lt_iff ht1 (by linarith)).2.2 h
    rw [ht3, hcn] at this; exact lt_irrefl _ this
  have ht3' : OnWall p j ((A.ch i).χ t) (δ * (2 * k - 1 / 2)) := by rw [ht3, ← hs]; exact hw
  rcases hkd : (A.ch i).kind with _ | _ | j₀ | l
  · rw [hkd] at htM; exact absurd (mem_univ _) htM
  · -- a half-plane chart
    rw [hkd] at ht1 htM
    have him : t.im = 0 := by
      have a : t ∈ closure upH := ht1
      rw [closure_upH] at a
      have b : ¬ 0 < t.im := htM
      exact le_antisymm (not_lt.1 b) a
    obtain ⟨hy, hfeet⟩ := C.half_feet hkd
    obtain ⟨j', hj', s₀, hcoord⟩ := (C.hW K p C.hp (A.ch i)).2 hkd
    have et : ((t.re : ℝ) : ℂ) = t := Complex.ext (by simp) (by simp [him])
    have ey : (((y i).re : ℝ) : ℂ) = y i := Complex.ext (by simp) (by simp [hy])
    have htre : |t.re| < A.rad i / 2 := (Complex.abs_re_le_norm t).trans_lt ht2
    have c1 := hcoord t.re (by linarith)
    rw [et] at c1
    obtain ⟨rfl, c2⟩ := onWall_unique C.hp c1 ht3'
    -- the number of the foot in the chart
    have ex : ((t.re + (y i).re : ℝ) : ℂ) - y i = t := by rw [Complex.ofReal_add, et, ey, add_sub_cancel_right]
    obtain ⟨m, hm⟩ := (hfeet (t.re + (y i).re) (by rw [ex]; linarith)).1 (by
      rw [ex]; exact ⟨j', _, ht3', (k : ℤ) - 1, by push_cast; ring⟩)
    obtain ⟨T, hT, hab, hc⟩ := house_mem (K := K) m
    have pa : (A.ch i).put δ (y i) (3 / 2 + 2 * m) = t := by
      rw [C.put_half hkd, ← ex, hm]; push_cast; ring
    have pb : (A.ch i).put δ (y i) (3 / 2 + 2 * (m + 1)) = ((t.re + 2 * δ : ℝ) : ℂ) := by
      rw [C.put_half hkd, Complex.ofReal_add, et, ← ex, hm]; push_cast; ring
    have pc : (A.ch i).put δ (y i) (3 / 2 + 2 * m + ((1.543689013 : ℝ) : ℂ) * Complex.I) = t + ((δ * 1.543689013 : ℝ) : ℂ) * Complex.I := by
      rw [C.put_half hkd, ← ex, hm]; push_cast; ring
    have c3 := hcoord (t.re + 2 * δ) (by
      have := abs_lt.1 htre; rw [abs_lt]; constructor <;> linarith)
    refine ⟨i, T, by rw [hkd]; exact hT, _, _, _, hab, ?_, ?_, ?_, hc, ?_, ?_⟩
    · intro z hz; cases hz; rw [pa]; linarith
    · rw [hkd]; exact ⟨m, rfl, rfl⟩
    · rw [C.ww_mid h1 (by omega), C.ww_mid (show 4 ≤ k + 1 by omega) (by omega)]
      show _ = ((Sum.inl ((A.ch i).χ ((A.ch i).put δ (y i) _)) : Vx), (Sum.inl ((A.ch i).χ ((A.ch i).put δ (y i) _)) : Vx))
      rw [pa, pb, ht3, C.eq_foot c3 (show 1 ≤ k + 1 by omega) (by omega) (by rw [← add_assoc, c2]; push_cast; ring)]
    · intro z hz; cases hz; rw [pc]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [hkd]
      show 0 < (3 / 2 + 2 * (m : ℂ) + ((1.543689013 : ℝ) : ℂ) * Complex.I).im
      simp; norm_num
  · -- a chart at a corner
    rw [hkd] at ht1 htM
    have a : t ∈ closure wedgeM := ht1
    rw [wedge_closure] at a
    obtain ⟨a1, a2⟩ := a
    have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have t0 : t ≠ 0 := by
      rintro rfl
      exact onWall_ne_corner C.hp ht3' j₀ ((A.ch i).center_corner hkd)
    have hor : t.im = 0 ∨ (mir120 t).im = 0 := by
      by_contra hcon
      push Not at hcon
      exact htM ⟨lt_of_le_of_ne a1 hcon.1.symm, lt_of_le_of_ne a2 hcon.2.symm⟩
    rw [mir120_im] at a2 hor
    rcases hor with h4 | h4
    · -- on wall 1
      have et : ((t.re : ℝ) : ℂ) = t := Complex.ext (by simp) (by simp [h4])
      have hx : 0 < t.re := by
        rw [h4, add_zero] at a2
        have h5 : 0 ≤ t.re := by by_contra hc; nlinarith [not_le.1 hc]
        refine lt_of_le_of_ne h5 fun h6 => t0 ?_
        rw [← et, ← h6]; simp
      have hxn : t.re = ‖t‖ := by rw [← et, Complex.norm_real, Real.norm_of_nonneg hx.le]; simp
      have c1 := C.wall_one hkd hx (by linarith)
      rw [et] at c1
      obtain ⟨e1, e2⟩ := onWall_unique C.hp c1 ht3'
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [← e1]
      refine C.shown_one hkd m ?_
      push_cast at e2; nlinarith
    · -- on wall 2
      set x : ℝ := 2 * t.im / √3 with hx
      have hre : t.re = -(1 / 2) * x := by rw [hx]; field_simp; linarith
      have him : t.im = √3 / 2 * x := by rw [hx]; field_simp
      have et : omega * (x : ℂ) = t := by
        apply Complex.ext
        · rw [Complex.re_mul_ofReal, hre]; simp only [omega]; ring
        · rw [Complex.im_mul_ofReal, him]; simp only [omega]
      have hx0 : 0 < x := by
        refine lt_of_le_of_ne (div_nonneg (by linarith) h3.le) fun h6 => t0 ?_
        rw [← et, ← h6]; simp
      have hxn : x = ‖t‖ := by rw [← et, norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      obtain ⟨j', hj', ej, c1⟩ := ((C.hW K p C.hp (A.ch i)).1 j₀ hkd x hx0 (by linarith)).2
      rw [et] at c1
      obtain ⟨rfl, e2⟩ := onWall_unique C.hp c1 ht3'
      have e3 : lw p j' - x = δ * (2 * k - 1 / 2) := e2
      rw [C.lat j' hj] at e3
      obtain ⟨m, rfl⟩ : ∃ m, k = N j' - (m + 1) := ⟨N j' - k - 1, by omega⟩
      refine C.shown_two hkd hj ej.symm m ?_
      rw [Nat.cast_sub (by omega)] at e3
      push_cast at e3; nlinarith
  · rw [hkd] at htM; exact absurd (mem_univ _) htM

/-! ### 6. every edge on a wall is a step -/

/-- the feet near the corners are not seen in a half-plane chart -/
theorem Ctx.half_far {i : Fin A.num} (hk : (A.ch i).kind = .half) {t : ℂ} (ht : t ∈ closure (A.ch i).kind.M) (htn : ‖t‖ < 3 / 4 * A.rad i) {j : ℕ} {s : ℝ}
    (h : OnWall p j ((A.ch i).χ t) s) : 50 * δ ≤ s ∧ 50 * δ ≤ lw p j - s := by
  have hδ := C.pos
  obtain ⟨hj, h0, h1, e⟩ := C.of_onWall h
  have hj1 : (j + 1) % (K + 7) < K + 6 + 1 := Nat.mod_lt _ (by omega)
  have hni : ¬ (A.ch i).kind.IsTip := by rw [hk]; exact fun h => h
  constructor
  · by_contra hc
    have hc := not_le.1 hc
    obtain ⟨i₀, hi₀⟩ := exists_wedge A ⟨j, hj⟩
    have r₀ := C.small i₀
    have r₂ := A.rad_le i₀
    have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h2 := (C.of_onWall (C.wall_one hi₀ h0 (by linarith))).2.2.2
    have h3 := C.hG.win_tip i₀ i (by rw [hi₀]; trivial) hni (s : ℂ) (by rw [hi₀]; exact (real_mem_wedge h0.le).1) (by rw [hsn]; linarith) t ht htn
      (h2.trans e.symm)
    unfold Win at h3
    rw [hi₀, hsn] at h3
    have h4 : 100 * δ ≤ s := h3.2
    linarith
  · by_contra hc
    have hc := not_le.1 hc
    obtain ⟨i₀, hi₀⟩ := exists_wedge A ⟨(j + 1) % (K + 7), hj1⟩
    have r₀ := C.small i₀
    have r₂ := A.rad_le i₀
    have h0' : 0 < lw p j - s := by linarith
    have hsn : ‖omega * ((lw p j - s : ℝ) : ℂ)‖ = lw p j - s := by
      rw [norm_mul, norm_omega, one_mul, Complex.norm_real, Real.norm_of_nonneg h0'.le]
    have h2 := (C.of_onWall (C.wall_two hi₀ hj rfl h0' (by linarith))).2.2.2
    rw [sub_sub_cancel] at h2
    have h3 := C.hG.win_tip i₀ i (by rw [hi₀]; trivial) hni (omega * ((lw p j - s : ℝ) : ℂ)) (by rw [hi₀]; exact (real_mem_wedge h0'.le).2)
      (by rw [hsn]; linarith) t ht htn (h2.trans e.symm)
    unfold Win at h3
    rw [hi₀, hsn] at h3
    have h4 : 100 * δ ≤ lw p j - s := h3.2
    linarith

theorem Ctx.foot_of_in {i : Fin A.num} {j₀ : Fin (K + 6 + 1)} (hk : (A.ch i).kind = .wedge j₀) {s : Wall} {k : ℕ}
    (h : In A δ y i (cornerPV (.foot s k))) : k ≤ 2 ∨ δ * (3 / 2 + 2 * k) < 3 / 4 * A.rad i := by
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · exact Or.inl (by omega)
  · have := h _ (cornerPV_inl.2 ⟨foot_flat h3 s, rfl⟩)
    rw [C.put_wedge hk, C.norm_flat, norm_foot] at this
    exact Or.inr this

/-- **every edge on a wall is a step** -/
theorem Ctx.steps {i : Fin A.num} {T : List PV} (hT : T ∈ (A.ch i).kind.pat) {a b : PV} (hab : (a, b) ∈ cyc T) (ha : In A δ y i a)
    (hb : In A δ y i b) (hW : (A.ch i).kind.WallEdge a b) : ∃ j < K + 7, ∃ k ≤ N j,
      (ww p δ N Θ j k, ww p δ N Θ j (k + 1)) = ((A.ch i).place δ (y i) a, (A.ch i).place δ (y i) b) := by
  have hδ := C.pos
  obtain ⟨maT, mbT⟩ := mem_of_cyc hab
  rcases hkd : (A.ch i).kind with _ | _ | j₀ | l
  · rw [hkd] at hW; exact hW.elim
  · -- a half-plane chart
    rw [hkd] at hW
    obtain ⟨m, rfl, rfl⟩ := hW
    have cl := put_mem hδ (C.hA i).1 hT maT
    have han := ha _ rfl
    have hbn := hb _ rfl
    obtain ⟨hy, hfeet⟩ := C.half_feet hkd
    obtain ⟨j', hj', s₀, hcoord⟩ := (C.hW K p C.hp (A.ch i)).2 hkd
    have hrl := A.rad_le i
    have hrp := A.rad_pos i
    have ey : (((y i).re : ℝ) : ℂ) = y i := Complex.ext (by simp) (by simp [hy])
    set x : ℝ := δ * (2 * m + 3 / 2) - (y i).re with hx
    have pa : (A.ch i).put δ (y i) (3 / 2 + 2 * m) = (x : ℂ) := by
      rw [C.put_half hkd, hx, Complex.ofReal_sub, ey]; push_cast; ring
    have pb : (A.ch i).put δ (y i) (3 / 2 + 2 * (m + 1)) = ((x + 2 * δ : ℝ) : ℂ) := by
      rw [C.put_half hkd, hx, Complex.ofReal_add, Complex.ofReal_sub, ey]; push_cast; ring
    rw [pa] at han cl
    rw [pb] at hbn
    have han' : |x| < 3 / 4 * A.rad i := by rwa [Complex.norm_real, Real.norm_eq_abs] at han
    have hbn' : |x + 2 * δ| < 3 / 4 * A.rad i := by rwa [Complex.norm_real, Real.norm_eq_abs] at hbn
    have c1 := hcoord x (by linarith)
    have c2 := hcoord (x + 2 * δ) (by linarith)
    have ex : ((δ * (2 * m + 3 / 2) : ℝ) : ℂ) - y i = (x : ℂ) := by rw [hx, Complex.ofReal_sub, ey]
    have hf := (hfeet (δ * (2 * m + 3 / 2)) (by rw [ex]; linarith)).2 ⟨m, rfl⟩
    rw [ex] at hf
    obtain ⟨j, s, h1, k', hk'⟩ := hf
    obtain ⟨rfl, e⟩ := onWall_unique C.hp c1 h1
    obtain ⟨f1, f2⟩ := C.half_far hkd cl han c1
    rw [C.lat j' hj'] at f2
    rw [e, hk'] at f1 f2
    have g1 : δ * 50 ≤ δ * (2 * k' + 3 / 2) := by linarith
    have g2 : δ * (2 * k' + 3 / 2 + 50) ≤ δ * (2 * N j' + 1) := by linarith
    have g1 := le_of_mul_le_mul_left g1 hδ
    have g2 := le_of_mul_le_mul_left g2 hδ
    have g3 : (23:ℝ) < k' := by linarith
    have g4 : (k':ℝ) + 24 < N j' := by linarith
    have g3 : (23:ℤ) < k' := by exact_mod_cast g3
    have g4 : k' + 24 < (N j' : ℤ) := by exact_mod_cast g4
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k' = n := ⟨k'.toNat, by omega⟩
    refine ⟨j', hj', n + 1, by omega, ?_⟩
    rw [C.ww_mid (show 4 ≤ n + 1 by omega) (by omega), C.ww_mid (show 4 ≤ n + 1 + 1 by omega) (by omega)]
    show _ = ((Sum.inl ((A.ch i).χ ((A.ch i).put δ (y i) _)) : Vx), (Sum.inl ((A.ch i).χ ((A.ch i).put δ (y i) _)) : Vx))
    rw [pa, pb, C.eq_foot c1 (show 1 ≤ n + 1 by omega) (by omega) (by rw [e, hk']; push_cast; ring),
      C.eq_foot c2 (show 1 ≤ n + 1 + 1 by omega) (by omega) (by rw [← add_assoc, e, hk']; push_cast; ring)]
  · -- a chart at a corner
    rw [hkd] at hW
    obtain ⟨u, w, hB, rfl, rfl⟩ := hW
    obtain ⟨j, hj, hj₀⟩ : ∃ j < K + 7, (j₀ : ℕ) = (j + 1) % (K + 7) := by
      have h := j₀.2
      rcases Nat.eq_zero_or_pos (j₀ : ℕ) with h0 | h0
      · exact ⟨K + 6, by omega, by rw [h0, show K + 6 + 1 = K + 7 by omega, Nat.mod_self]⟩
      · exact ⟨j₀ - 1, by omega, by rw [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt h]⟩
    have hr := (C.rad_le_lw hkd).2 j hj hj₀
    rcases hB with ⟨k, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · have h1 := C.foot_of_in hkd ha
      have h2 := C.foot_of_in hkd hb
      have h3 := C.foot_index hj hr h1
      refine ⟨j, hj, N j - (k + 1), by omega, ?_⟩
      rw [C.place_two hkd hj hj₀ h1, C.place_two hkd hj hj₀ h2, show N j - (k + 1) + 1 = N j - k by omega]
    · refine ⟨j, hj, N j, le_rfl, ?_⟩
      rw [C.place_two hkd hj hj₀ (C.foot_of_in hkd ha), (C.place_tip hkd).2 j hj₀, Nat.sub_zero]
    · refine ⟨j₀, j₀.2, 0, Nat.zero_le _, ?_⟩
      rw [(C.place_tip hkd).1, C.place_one hkd (C.foot_of_in hkd hb)]
    · have h1 := C.foot_of_in hkd ha
      have h3 := C.foot_index j₀.2 (C.rad_le_lw hkd).1 h1
      refine ⟨j₀, j₀.2, k + 1, by omega, ?_⟩
      rw [C.place_one hkd h1, C.place_one hkd (C.foot_of_in hkd hb)]
  · rw [hkd] at hW; exact hW.elim

end ctx

/-! ### 7. the statement -/

theorem aw_mem {p : Par K} (hp : Surface.IsParam p) (j : ℕ) : 0 ≤ aw p j ∧ aw p j ≤ 2 * lenT p := by
  have hT : 0 < lenT p := (lenA_pos hp 0).trans (lenA_lt hp 0)
  unfold aw
  split_ifs with h
  · constructor <;> linarith [lenA_pos hp (p.1 ⟨j, h⟩), lenA_lt hp (p.1 ⟨j, h⟩)]
  · constructor <;> linarith [lenA_pos hp (p.1 0), lenA_lt hp (p.1 0)]

/-- refinement by an odd number keeps the lattice condition (so `MeshStmt` can use `δ₀/q`) -/
theorem _root_.RoundLean.Assembly.IsLattice.refine {δ : ℝ} {p : Par K} (h : IsLattice δ p) {q : ℕ} (hq : Odd q) : IsLattice (δ / q) p := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨m, rfl⟩ := hq
  have key : ∀ l : ℝ, (∃ i : ℕ, l = δ * (2 * i + 1)) → ∃ i : ℕ, l = δ / ((2 * m + 1 : ℕ) : ℝ) * (2 * i + 1) := by
    rintro l ⟨i, rfl⟩
    refine ⟨2 * m * i + m + i, ?_⟩
    field_simp; push_cast; ring
  refine ⟨div_pos h.pos hq0, fun k hk => ?_, fun j => key _ (h.wall j), key _ h.wall_inf⟩
  obtain ⟨u, v, e⟩ := h.step k hk
  refine ⟨(2 * m + 1) * u, (2 * m + 1) * v, ?_⟩
  have : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [e]; push_cast at this ⊢; field_simp

/-- **the finite mesh** (`MeshStmt`), from the statements about charts and walls -/
theorem meshStmt (hAl : AlignStmt) (hW : WallCoordStmt) : MeshStmt := by
  intro K p δ₀ hp hL A η hη
  obtain ⟨Θ, Θc, Θm, Θp, Θ0, Θx⟩ := exists_theta hp
  obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0:ℝ)) (b := 2 * lenT p)).uniformContinuousOn_of_continuous Θc.continuousOn) η hη
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ δ in 𝓝[>] (0:ℝ), a * δ < b := fun a b hb => by
    have := hid.const_mul a; rw [mul_zero] at this; exact this.eventually (gt_mem_nhds hb)
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Good A δ ∧ (∀ i, 100 * δ < A.rad i) ∧ (∀ j : Fin (K + 7), 100 * δ < lw p j) ∧ 2 * δ < ε :=
    (eventually_good A).and ((eventually_all.2 fun i => small 100 _ (A.rad_pos i)).and
      ((eventually_all.2 fun j => small 100 _ (lw_pos hp j.2)).and (small 2 ε hε)))
  obtain ⟨q₀, hq₀⟩ := exists_large hL.pos ev
  refine ⟨q₀, fun q hq hq' => ?_⟩
  obtain ⟨hG, h1, h2, h3⟩ := hq₀ q hq hq'
  have hLq := IsLattice.refine hL hq
  set δ := δ₀ / q
  choose y _ hA using fun i => hAl K p δ hp hLq (A.ch i)
  have hN : ∀ j, ∃ n : ℕ, j < K + 7 → lw p j = δ * (2 * n + 1) := by
    intro j
    by_cases hj : j < K + 6
    · obtain ⟨n, hn⟩ := hLq.wall ⟨j, hj⟩
      exact ⟨n, fun _ => by unfold lw; rw [dite_eq_left hj]; exact hn⟩
    · obtain ⟨n, hn⟩ := hLq.wall_inf
      exact ⟨n, fun _ => by unfold lw; rw [dite_eq_right hj]; exact hn⟩
  choose N hN using hN
  have C : Ctx p A δ y N Θ := ⟨hp, hG, hA, hW, Θm, Θp, Θ0, Θx, hN, fun j hj => (h2 ⟨j, hj⟩).le, fun i => (h1 i).le⟩
  have hfine : ∀ j < K + 7, ∀ k ≤ N j, tt p δ N Θ j (k + 1) - tt p δ N Θ j k < η := by
    intro j hj k hk
    obtain ⟨s1, s2⟩ := C.ss_step hj hk
    have s3 : 0 ≤ ss p δ N j k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · unfold ss; rw [ite_eq_left rfl]
      · exact (C.ss_mem hj h0 hk).1.le
    have s4 : ss p δ N j (k + 1) ≤ lw p j := by
      rcases hk.lt_or_eq with h4 | h4
      · exact (C.ss_mem hj (by omega) h4).2.le
      · unfold ss; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have a1 := aw_mem hp j
    have a2 := aw_mem hp (j + 1)
    rw [aw_succ hp hj] at a2
    have := hunif (aw p j + ss p δ N j (k + 1)) ⟨by linarith, by linarith⟩ (aw p j + ss p δ N j k) ⟨by linarith, by linarith⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans_lt this
  set I : Finset (Σ _ : ℕ, ℕ) := (Finset.range (K + 7)).sigma fun j => Finset.range (N j + 1) with hI
  have mI : ∀ x : (Σ _ : ℕ, ℕ), x ∈ I ↔ x.1 < K + 7 ∧ x.2 ≤ N x.1 := fun x => by
    rw [hI, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; exact and_congr_right fun _ => Nat.lt_succ_iff
  obtain ⟨F, f1, f2⟩ := mesh_sum C.hG C.hA (I := I) (e := fun x : (Σ _ : ℕ, ℕ) => (ww p δ N Θ x.1 x.2, ww p δ N Θ x.1 (x.2 + 1)))
    (by
      rintro ⟨j, k⟩ hx ⟨j', k'⟩ hx' h
      obtain ⟨b1, b2⟩ := (mI _).1 hx
      obtain ⟨b3, b4⟩ := (mI _).1 hx'
      obtain ⟨rfl, rfl⟩ := C.ww_inj b1 b3 b2 b4 (congrArg Prod.fst h)
      rfl)
    (fun x hx => C.shown ((mI x).1 hx).1 ((mI x).1 hx).2)
    (fun i T hT a b hab ha hb hWE => by
      obtain ⟨j, hj, k, hk, e⟩ := C.steps hT hab ha hb hWE
      exact ⟨⟨j, k⟩, (mI _).2 ⟨hj, hk⟩, e⟩)
  refine ⟨F, N, tt p δ N Θ, ww p δ N Θ, C.bdry hfine, f1, fun V => ?_⟩
  rw [f2 V, hI, Finset.sum_sigma]

end RoundLean.Assembly.Walls
