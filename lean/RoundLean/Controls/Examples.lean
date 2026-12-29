/-
Examples for the definitions of `Assembly/Steps.lean`: they are not empty, and simple objects satisfy them.
-/
import RoundLean.Assembly.Steps
import RoundLean.ConformalMap.RiemannMapping

open Metric Set Filter Topology

namespace RoundLean.Assembly.Examples

/-! ### star-shaped polygons -/

noncomputable def sqV (k : ℕ) : ℂ := (1 + Complex.I) * Complex.I ^ k

theorem one_add_I_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h

theorem sqV_ratio (k : ℕ) : sqV (k + 1) / sqV k = Complex.I := by
  have h1 := one_add_I_ne
  have h2 : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  unfold sqV
  rw [pow_succ]
  field_simp

theorem sqV_left (k : ℕ) : 0 < cross 0 (sqV k) (sqV (k + 1)) := by
  have h : sqV (k + 1) = Complex.I * sqV k := by unfold sqV; rw [pow_succ]; ring
  have h0 : sqV k ≠ 0 := mul_ne_zero one_add_I_ne (pow_ne_zero _ Complex.I_ne_zero)
  have h1 := Complex.normSq_pos.2 h0
  rw [Complex.normSq_apply] at h1
  rw [h]; unfold cross
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith

/-- the square is a star-shaped polygon -/
theorem square_star : StarPoly 4 sqV := by
  refine ⟨by norm_num, fun k => ?_, sqV_left, ?_⟩
  · unfold sqV; rw [pow_add, Complex.I_pow_four, mul_one]
  · simp only [sqV_ratio, Complex.arg_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- the square run through twice is not (only `once` fails) -/
theorem square_twice : ¬ StarPoly 8 sqV := by
  intro h
  have := h.once
  simp only [sqV_ratio, Complex.arg_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith [Real.pi_pos]

/-- 0 is in the region of every such polygon -/
theorem zero_mem_region {n : ℕ} {v : ℕ → ℂ} (h : StarPoly n v) : (0 : ℂ) ∈ region n v :=
  ⟨0, by have := h.three; omega, 0, 0, le_rfl, le_rfl, by norm_num, by simp⟩

/-- the Riemann map and its extension exist, from `RegionStmt` -/
theorem region_map (h : RegionStmt) {n : ℕ} {v : ℕ → ℂ} (hv : StarPoly n v) :
    ∃ f, DiskBij (region n v) f ∧ SectorDomain (region n v) ∧ BijOn (bext (region n v) f) (closure (region n v)) (closedBall 0 1) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h n v hv
  obtain ⟨f, f1, f2, -⟩ := riemann_starConvex h1 h2 h3 ⟨0, h4⟩
  have hd : DiskBij (region n v) f := ⟨h1, f1, f2⟩
  exact ⟨f, hd, h5, hd.bext_bijOn h5⟩

/-- `circ (ang x)` is the boundary point `cay x` -/
theorem circ_ang (x : ℝ) : circ (ang x) = cay x := by
  have h := RoundLean.DiskBij.cay_tan (ψ := Real.arctan x) (Real.cos_arctan_pos x).ne'
  rw [Real.tan_arctan] at h
  rw [h, circ, ang]
  have : ((Real.pi + 2 * Real.arctan x : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + ((2 * Real.arctan x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-! ### parameters and lattice -/

/-- seven corners `0, …, 6` and one cone point `i` -/
noncomputable def par : Par 0 := (fun j => (j : ℝ), fun _ => Complex.I, 1)

theorem par_isParam : Surface.IsParam par where
  x i j hij := by have : (i : ℕ) < j := hij; simpa [par] using this
  a i j hij := absurd (Fin.ext (by omega) : i = j) hij.ne
  pos l := by simp [par]
  c := by simp [par]

variable {K : ℕ}

/-- the steps are the integrals of `FlatSurface/EdgeIntegrals.lean` -/
theorem Gk_zero (p : Par K) : Gk p 0 (nodeA p 1) = Surface.stepJ0 p := by simp [Gk, Surface.stepJ0, nodeA]

theorem Gk_succ (p : Par K) (k : Fin K) : Gk p (k + 1) (nodeA p (k + 2)) = Surface.stepJ k p := by
  have h1 : nodeA p (k + 1) = p.2.1 k.castSucc := by simp only [nodeA]; rw [dite_eq_left (by omega)]; rfl
  have h2 : nodeA p (k + 2) = p.2.1 k.succ := by simp only [nodeA]; rw [dite_eq_left (by omega)]; rfl
  unfold Gk Surface.stepJ
  rw [h1, h2]

/-! ### patterns -/

theorem pat_plane : (hexAt 0).map .inl ∈ (Kind.plane : Kind K).pat := ⟨_, ⟨0, 0, by simp⟩, rfl⟩
theorem pat_half : ((SC.house 0).poly.map (· + 3 / 2)).map .inl ∈ (Kind.half : Kind K).pat := ⟨_, ⟨.house 0, trivial, rfl⟩, rfl⟩
theorem pat_wedge (j : Fin (K + 6 + 1)) : CC.K.verts.map cornerPV ∈ (Kind.wedge j).pat := ⟨.K, trivial, rfl⟩
theorem pat_cone (l : Fin (K + 1)) : NC.apex.poly.map .inl ∈ (Kind.cone l).pat := ⟨.apex, trivial, rfl⟩

/-- the cell `K` at a corner is seen in every chart of the corner, and its vertices are all tabulated names of this corner -/
theorem K_verts : CC.K.verts.map cornerPV = CC.K.verts.map .inr := by
  apply List.map_congr_left
  intro v hv
  have : v.Tabulated := by
    simp only [CC.verts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by decide +kernel))
    · exact Or.inr (Or.inl (by decide +kernel))
    · exact Or.inr (Or.inr (by decide +kernel))
    · exact Or.inr (Or.inr (by decide +kernel))
    · exact Or.inl rfl
  unfold cornerPV; rw [ite_eq_left this]

/-- a rotation and a translation by a lattice vector keep the pattern of the plane -/
theorem plane_move : ∀ T ∈ planePat, ∀ ε b : ℂ, ε ^ 6 = 1 → b ∈ latt 1 → ∃ T' ∈ planePat, (T.map fun z => ε * z + b) ~r T' := by
  rintro _ ⟨u, v, rfl⟩ ε b hε hb
  have h : ε * (u + v * zeta) + b ∈ latt 1 := (latt 1).add_mem (latt_unit hε ⟨u, v, by simp⟩) hb
  obtain ⟨u', v', e⟩ := h
  refine ⟨_, ⟨u', v', rfl⟩, ?_⟩
  have := hexAt_rot hε (u + v * zeta) b
  rwa [e, Complex.ofReal_one, one_mul] at this

theorem half_move : ∀ T ∈ halfPat, ∀ k : ℤ, (T.map fun z : ℂ => z + 2 * (k : ℂ)) ∈ halfPat := fun _ hT k => halfPat_shift k hT

/-! ### the correction ι -/

theorem iota_id {m : ℕ} (ϱ : ℝ) (x : Fin m → ℝ) (z : ℂ) : iota ϱ x x z = z := by simp [iota]

/-- `ι` moves `x' j` to `x j`, if the disks are disjoint and `x' j` is near `x j` -/
theorem iota_corner {m : ℕ} {ϱ : ℝ} (hϱ : 0 < ϱ) {x x' : Fin m → ℝ} (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|)
    (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) (j : Fin m) : iota ϱ x x' (x' j) = x j := by
  have n1 : ∀ i, ‖((x' j : ℝ) : ℂ) - x i‖ = |x' j - x i| := fun i => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have t1 : tent ϱ (x j) (x' j) = 1 := by
    have : ‖((x' j : ℝ) : ℂ) - x j‖ / ϱ ≤ 1 := by rw [n1, div_le_one hϱ]; linarith [hc j]
    unfold tent; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have t0 : ∀ i, i ≠ j → tent ϱ (x i) (x' j) = 0 := by
    intro i hi
    have h1 := hs j i hi.symm
    have h2 := abs_sub_abs_le_abs_sub (x j - x i) (x j - x' j)
    rw [show x j - x i - (x j - x' j) = x' j - x i by ring, abs_sub_comm (x j)] at h2
    have : 2 ≤ ‖((x' j : ℝ) : ℂ) - x i‖ / ϱ := by rw [n1, le_div_iff₀ hϱ]; linarith [hc j, abs_sub_comm (x j) (x i), abs_sub_comm (x j) (x' j)]
    unfold tent; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  unfold iota
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [t0 i hi]; simp) (by simp), t1]
  push_cast; ring

/-! ### the final form -/

/-- the main statement contains the upper bound -/
theorem upper_iff : MainStatement → UpperBound := by
  rintro ⟨-, h, -⟩ ε hε
  obtain ⟨n, P, h1, h2⟩ := h ε hε
  exact ⟨n, P, h1, fun i => (le_ciSup (Set.finite_range fun i => aspect (P i)).bddAbove i).trans_lt h2⟩

end RoundLean.Assembly.Examples
