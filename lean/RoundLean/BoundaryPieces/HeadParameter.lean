/-
On the boundary circle the map `Φ` runs along the polygon of the heads: `Φ (e^{iθ}) = pl v (h θ)` with a continuous,
strictly increasing `h`, and the corner `j` goes to the valley `s j`.
-/
import RoundLean.Polygon.StarShaped
import RoundLean.CellImages.Correction

open Metric Set Filter Topology

namespace RoundLean.Assembly.Heads

/-! ### the angle on the circle -/

theorem ang_strictMono : StrictMono ang := fun a b h => by unfold ang; linarith [Real.arctan_strictMono h]
theorem ang_mem (x : ℝ) : 0 < ang x ∧ ang x < 2 * Real.pi := by
  have := Real.arctan_mem_Ioo x
  unfold ang; constructor <;> linarith [this.1, this.2]
theorem ang_surj {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) : ∃ x, ang x = φ := ⟨_, ang_tan h0 h1⟩

theorem circ_add (θ : ℝ) (m : ℤ) : circ (θ + 2 * Real.pi * m) = circ θ := by
  unfold circ
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have : ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem circ_zero : circ 0 = 1 := by unfold circ; simp

/-- an increasing bijection of the line gives an increasing bijection of the angles, compatible with full turns -/
theorem lift_circle {g : ℝ → ℝ} (hg : StrictMono g) (hs : Function.Surjective g) : ∃ J : ℝ → ℝ, Continuous J ∧ StrictMono J ∧
    (∀ θ, J (θ + 2 * Real.pi) = J θ + 2 * Real.pi) ∧ ∀ θ, (∃ m : ℤ, θ = 2 * Real.pi * m ∧ J θ = 2 * Real.pi * m) ∨
      ∃ (m : ℤ) (x : ℝ), θ = ang x + 2 * Real.pi * m ∧ J θ = ang (g x) + 2 * Real.pi * m := by
  classical
  have hpi := Real.pi_pos
  have h2 : 0 < 2 * Real.pi := by positivity
  -- the part in one turn
  set J₀ : ℝ → ℝ := fun φ => if φ = 0 then 0 else ang (g (Real.tan ((φ - Real.pi) / 2))) with hJ₀
  have j0 : J₀ 0 = 0 := by simp [hJ₀]
  have jx : ∀ x, J₀ (ang x) = ang (g x) := by
    intro x
    simp only [hJ₀]
    rw [ite_eq_right (ang_mem x).1.ne']
    have : ang (Real.tan ((ang x - Real.pi) / 2)) = ang x := ang_tan (ang_mem x).1 (ang_mem x).2
    rw [ang_strictMono.injective this]
  have jm : ∀ φ, 0 ≤ φ → φ < 2 * Real.pi → 0 ≤ J₀ φ ∧ J₀ φ < 2 * Real.pi := by
    intro φ h0 h1
    rcases h0.eq_or_lt with h | h
    · rw [← h, j0]; exact ⟨le_rfl, h2⟩
    · obtain ⟨x, rfl⟩ := ang_surj h h1
      rw [jx]; exact ⟨(ang_mem _).1.le, (ang_mem _).2⟩
  have jmono : ∀ φ φ', 0 ≤ φ → φ < φ' → φ' < 2 * Real.pi → J₀ φ < J₀ φ' := by
    intro φ φ' h0 h1 h3
    obtain ⟨x', rfl⟩ := ang_surj (h0.trans_lt h1) h3
    rcases h0.eq_or_lt with h | h
    · rw [← h, j0, jx]; exact (ang_mem _).1
    · obtain ⟨x, rfl⟩ := ang_surj h (h1.trans h3)
      rw [jx, jx]; exact ang_strictMono (hg (ang_strictMono.lt_iff_lt.1 h1))
  have red : ∀ θ : ℝ, 0 ≤ θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ ∧ θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ < 2 * Real.pi := by
    intro θ
    have a := Int.floor_le (θ / (2 * Real.pi))
    have b := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ h2] at a
    rw [div_lt_iff₀ h2] at b
    constructor <;> linarith
  set J : ℝ → ℝ := fun θ => J₀ (θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋) + 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋ with hJ
  have hJval : ∀ (φ : ℝ) (m : ℤ), 0 ≤ φ → φ < 2 * Real.pi → J (φ + 2 * Real.pi * m) = J₀ φ + 2 * Real.pi * m := by
    intro φ m h0 h1
    have hf : ⌊(φ + 2 * Real.pi * m) / (2 * Real.pi)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
      constructor <;> linarith
    simp only [hJ, hf, add_sub_cancel_right]
  have hJper : ∀ θ, J (θ + 2 * Real.pi) = J θ + 2 * Real.pi := by
    intro θ
    obtain ⟨a, b⟩ := red θ
    set m := ⌊θ / (2 * Real.pi)⌋
    have e1 : θ + 2 * Real.pi = (θ - 2 * Real.pi * m) + 2 * Real.pi * ((m + 1 : ℤ) : ℝ) := by push_cast; ring
    have e2 : θ = (θ - 2 * Real.pi * m) + 2 * Real.pi * m := by ring
    rw [e1, hJval _ _ a b]
    conv_rhs => rw [e2, hJval _ _ a b]
    push_cast; ring
  have hJmono : StrictMono J := by
    intro θ θ' hlt
    obtain ⟨a, b⟩ := red θ
    obtain ⟨a', b'⟩ := red θ'
    have c := jm _ a b
    have c' := jm _ a' b'
    show J₀ _ + _ < J₀ _ + _
    set m := ⌊θ / (2 * Real.pi)⌋
    set m' := ⌊θ' / (2 * Real.pi)⌋
    have hmm : m ≤ m' := Int.floor_le_floor (div_le_div_of_nonneg_right hlt.le h2.le)
    rcases hmm.lt_or_eq with h3 | h3
    · have h4 : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_left h4 h2.le
      linarith [c.2, c'.1]
    · rw [← h3] at a' b' ⊢
      have := jmono _ _ a (show θ - 2 * Real.pi * m < θ' - 2 * Real.pi * m by linarith) b'
      linarith
  have hJsurj : Function.Surjective J := by
    intro y
    obtain ⟨a, b⟩ := red y
    set m := ⌊y / (2 * Real.pi)⌋
    rcases a.eq_or_lt with h | h
    · refine ⟨0 + 2 * Real.pi * m, ?_⟩
      rw [hJval 0 m le_rfl h2, j0]; linarith
    · obtain ⟨z, hz⟩ := ang_surj h b
      obtain ⟨x, rfl⟩ := hs z
      refine ⟨ang x + 2 * Real.pi * m, ?_⟩
      rw [hJval _ m (ang_mem x).1.le (ang_mem x).2, jx, hz]; ring
  refine ⟨J, hJmono.monotone.continuous_of_surjective hJsurj, hJmono, hJper, fun θ => ?_⟩
  obtain ⟨a, b⟩ := red θ
  set m := ⌊θ / (2 * Real.pi)⌋
  rcases a.eq_or_lt with h | h
  · refine Or.inl ⟨m, by linarith, ?_⟩
    have e : θ = 0 + 2 * Real.pi * m := by linarith
    rw [e, hJval 0 m le_rfl h2, j0, zero_add]
  · obtain ⟨x, hx⟩ := ang_surj h b
    have e : θ = ang x + 2 * Real.pi * m := by linarith
    refine Or.inr ⟨m, x, e, ?_⟩
    rw [e, hJval _ m (ang_mem x).1.le (ang_mem x).2, jx]

/-! ### `ι` on the real axis -/

section
variable {m : ℕ} {ϱ : ℝ} {x x' : Fin m → ℝ}

/-- `ι` on the real axis is an increasing bijection -/
theorem iota_real (hϱ : 0 < ϱ) (hs : ∀ i j, i ≠ j → 5 * ϱ ≤ |x i - x j|) (hc : ∀ i, |x' i - x i| ≤ ϱ / 8000) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ Function.Surjective g ∧ ∀ t : ℝ, iota ϱ x x' t = g t := by
  set g : ℝ → ℝ := fun t => (iota ϱ x x' (t : ℂ)).re with hg
  have hgt : ∀ t : ℝ, iota ϱ x x' t = g t := fun t => Complex.ext (by simp [hg]) (by rw [Images.iota_im]; simp)
  have hcont : Continuous g := Complex.continuous_re.comp (Images.iota_continuous.comp Complex.continuous_ofReal)
  have hshift : ∀ t, |g t - t| ≤ ϱ / 8000 := by
    intro t
    have := Images.iota_shift hϱ hs hc (t : ℂ)
    rwa [hgt, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  -- near each other
  have hloc : ∀ s t : ℝ, |s - t| < ϱ / 2 → |(g s - s) - (g t - t)| ≤ 1 / 8000 * |s - t| := by
    intro s t h
    have h1 := Images.iota_lip hϱ hs hc (t : ℂ) (s : ℂ) (by rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact h)
      (t : ℂ) (mem_ball_self (by positivity))
    rwa [hgt, hgt, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hinj : Function.Injective g := by
    intro s t h
    have a := abs_le.1 (hshift s)
    have b := abs_le.1 (hshift t)
    have h1 : |s - t| < ϱ / 2 := by rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have h2 := hloc s t h1
    have e : (g s - s) - (g t - t) = -(s - t) := by rw [h]; ring
    rw [e, abs_neg] at h2
    have h3 : |s - t| = 0 := by linarith [abs_nonneg (s - t)]
    linarith [abs_eq_zero.1 h3]
  refine ⟨g, (hcont.strictMono_of_inj hinj).resolve_right fun hanti => ?_, ?_, hgt⟩
  · have h1 := hanti (show (0:ℝ) < ϱ / 4 by positivity)
    have h2 := hloc (ϱ / 4) 0 (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
    simp only [sub_zero] at h2
    rw [abs_of_pos (show 0 < ϱ / 4 by positivity)] at h2
    have := (abs_le.1 h2).1
    linarith
  · refine hcont.surjective ?_ ?_
    · exact tendsto_atTop_mono (fun t => by show t + -(ϱ / 8000) ≤ g t; linarith [(abs_le.1 (hshift t)).1]) (tendsto_id.atTop_add (tendsto_const_nhds (x := -(ϱ / 8000))))
    · exact tendsto_atBot_mono (fun t => by show g t ≤ t + ϱ / 8000; linarith [(abs_le.1 (hshift t)).2]) (tendsto_id.atBot_add (tendsto_const_nhds (x := ϱ / 8000)))

end

/-! ### `Φ` on the circle -/

variable {K : ℕ} {ε τ : ℝ}

theorem s_lt (H : HeadRing ε τ K) {j : ℕ} (hj : j < K + 7) : H.s j < H.n := by
  have h1 := H.s_mono hj
  have h2 := H.s_per 0
  rw [zero_add, H.s_zero, zero_add] at h2
  rwa [h2] at h1

theorem s_last (H : HeadRing ε τ K) : H.s (K + 7) = H.n := by
  have h2 := H.s_per 0
  rwa [zero_add, H.s_zero, zero_add] at h2

theorem cornerAng_lt {p : Par K} (hp : Surface.IsParam p) {j : ℕ} (hj : j < K + 7) : cornerAng p j < cornerAng p (j + 1) := by
  unfold cornerAng
  rw [dite_eq_left (show j < K + 6 + 1 from hj)]
  split_ifs with h
  · exact ang_strictMono (hp.x (by simp [Fin.lt_def]))
  · linarith [(ang_mem (p.1 ⟨j, hj⟩)).2, (ang_mem (p.1 0)).1]

/-- **`Φ` runs along the heads**: `h` is a parameter of the polygon, and the corner `j` goes to the valley `s j` -/
theorem exists_param (H : HeadRing ε τ K) {f : ℂ → ℂ} {ξ : ℕ → ℝ} {ϱ : ℝ} {p : Par K} (hB : BdryMap H.n H.v f ξ) (hp : Surface.IsParam p)
    (hι : H.IotaOk ξ ϱ p) : ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧ (∀ j ≤ K + 7, h (cornerAng p j) = H.s j) ∧
      ∀ θ, H.Phi f ξ ϱ p (circ θ) = plPer H.n H.v (h θ) := by
  have hpi := Real.pi_pos
  have hn : 0 < H.n := H.star.pos
  have hnR : (0:ℝ) < H.n := by exact_mod_cast hn
  have hγ := loop_of_region regionStmt H.star
  obtain ⟨Θ, hΘc, hΘ, hΘper, hΘv⟩ := hB.disk.exists_angle hB.dom hγ
  obtain ⟨g, hg, hgs, hgι⟩ := iota_real hι.pos hι.sep hι.close
  obtain ⟨J, hJc, hJ, hJper, hJval⟩ := lift_circle hg hgs
  -- `Θ` is onto
  have hΘint : ∀ (m : ℤ) t, Θ (t + m * H.n) = Θ t + m * (2 * Real.pi) := by
    intro m t
    have hper : Function.Periodic (fun t => Θ t - t / H.n * (2 * Real.pi)) H.n := by
      intro t
      show Θ (t + H.n) - (t + H.n) / H.n * (2 * Real.pi) = Θ t - t / H.n * (2 * Real.pi)
      rw [hΘper, add_div, div_self hnR.ne']; ring
    have h1 := hper.int_mul m t
    have h2 : (t + m * H.n) / H.n = t / H.n + m := by field_simp
    simp only [h2] at h1
    linarith
  have hΘs : Function.Surjective Θ := by
    intro y
    obtain ⟨k, hk⟩ := exists_nat_ge (|y - Θ 0| / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at hk
    have a := abs_le.1 hk
    have b1 := hΘint (-(k : ℤ)) 0
    have b2 := hΘint (k : ℤ) 0
    push_cast at b1 b2
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hkn : 0 ≤ (k : ℝ) * H.n := by positivity
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show 0 + -(k:ℝ) * H.n ≤ 0 + (k:ℝ) * H.n by linarith) hΘc.continuousOn
      (show y ∈ Icc (Θ (0 + -(k:ℝ) * H.n)) (Θ (0 + (k:ℝ) * H.n)) by rw [b1, b2]; constructor <;> linarith [a.1, a.2])
    exact ⟨t, ht⟩
  set O := hΘ.orderIsoOfSurjective Θ hΘs with hO
  have hOΘ : ∀ y, Θ (O.symm y) = y := fun y => O.apply_symm_apply y
  -- `ι` on the circle
  have hιJ : ∀ θ, iotaD ϱ (H.x₀ ξ) p.1 (circ θ) = circ (J θ) := by
    intro θ
    rcases hJval θ with ⟨m, e1, e2⟩ | ⟨m, x, e1, e2⟩
    · rw [e2, e1]
      have := circ_add 0 m
      rw [zero_add, circ_zero] at this
      rw [this]; unfold iotaD; rw [ite_eq_left rfl]
    · rw [e2, e1, circ_add, circ_add, ← cay_eq_circ, ← cay_eq_circ, Images.iotaD_cay (add_I_ne (by simp)), hgι]
  have hΦ₀ : ∀ θ, H.Phi f ξ ϱ p (circ θ) = plPer H.n H.v (O.symm (J θ)) := by
    intro θ
    unfold HeadRing.Phi
    rw [hιJ]
    have h1 := hΘv (O.symm (J θ))
    rw [hOΘ] at h1
    have h2 := hB.disk.binv_bext hB.dom (hγ.mem (O.symm (J θ))).1
    rw [h1] at h2
    exact h2
  set h₀ : ℝ → ℝ := fun θ => O.symm (J θ) with hh₀
  have h₀m : StrictMono h₀ := O.symm.strictMono.comp hJ
  have h₀c : Continuous h₀ := O.symm.continuous.comp hJc
  have h₀per : ∀ θ, h₀ (θ + 2 * Real.pi) = h₀ θ + H.n := by
    intro θ
    apply hΘ.injective
    show Θ (O.symm (J (θ + 2 * Real.pi))) = Θ (O.symm (J θ) + H.n)
    rw [hOΘ, hΘper, hOΘ, hJper]
  -- the corners
  have hcor : ∀ j < K + 7, ∃ m : ℤ, h₀ (cornerAng p j) = H.s j + m * H.n := by
    intro j hj
    have hsn := s_lt H hj
    have e1 : H.Phi f ξ ϱ p (circ (cornerAng p j)) = H.v (H.s j) := by
      unfold cornerAng HeadRing.Phi
      rw [dite_eq_left (show j < K + 6 + 1 from hj), ← cay_eq_circ, Images.iotaD_cay (add_I_ne (by simp))]
      have h1 : ‖((p.1 ⟨j, hj⟩ : ℝ) : ℂ) - H.x₀ ξ ⟨j, hj⟩‖ ≤ ϱ / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := hι.close ⟨j, hj⟩
        linarith [hι.pos]
      rw [Images.iota_near hι.pos hι.sep h1]
      have e2 : ((p.1 ⟨j, hj⟩ : ℝ) : ℂ) + ((H.x₀ ξ ⟨j, hj⟩ - p.1 ⟨j, hj⟩ : ℝ) : ℂ) = (ξ (H.s j) : ℂ) := by
        rw [← Complex.ofReal_add]; congr 1; unfold HeadRing.x₀; ring
      rw [e2, ← hB.vertex _ hsn]
      refine hB.disk.binv_bext hB.dom ?_
      have h3 := hγ.mem (H.s j)
      rw [plPer_eq hn _ ⟨Nat.cast_nonneg _, by exact_mod_cast hsn⟩, pl_nat] at h3
      exact h3.1
    rw [hΦ₀] at e1
    have e3 : plPer H.n H.v (H.s j) = H.v (H.s j) := by rw [plPer_eq hn _ ⟨Nat.cast_nonneg _, by exact_mod_cast hsn⟩, pl_nat]
    exact hγ.eq_imp (e3.trans e1.symm)
  obtain ⟨m₀, hm₀⟩ := hcor 0 (by omega)
  rw [H.s_zero, Nat.cast_zero, zero_add] at hm₀
  have hc0 : cornerAng p (K + 7) = cornerAng p 0 + 2 * Real.pi := by
    unfold cornerAng; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
  refine ⟨fun θ => h₀ θ - m₀ * H.n, h₀c.sub continuous_const, fun a b hab => sub_lt_sub_right (h₀m hab) _, fun j hj => ?_, fun θ => ?_⟩
  · show h₀ (cornerAng p j) - m₀ * H.n = H.s j
    rcases hj.eq_or_lt with rfl | hj
    · rw [hc0, h₀per, hm₀, s_last]; ring
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hm₀, H.s_zero]; simp
    obtain ⟨m, hm⟩ := hcor j hj
    -- between the corner 0 and the corner 0 after one turn
    have a1 : cornerAng p 0 < cornerAng p j := by
      unfold cornerAng
      rw [dite_eq_left (show 0 < K + 6 + 1 by omega), dite_eq_left (show j < K + 6 + 1 from hj)]
      exact ang_strictMono (hp.x (by simpa [Fin.lt_def] using hj0))
    have a2 : cornerAng p j < cornerAng p 0 + 2 * Real.pi := by
      unfold cornerAng
      rw [dite_eq_left (show 0 < K + 6 + 1 by omega), dite_eq_left (show j < K + 6 + 1 from hj)]
      linarith [(ang_mem (p.1 ⟨j, hj⟩)).2, (ang_mem (p.1 ⟨0, by omega⟩)).1]
    have b1 := h₀m a1
    have b2 := h₀m a2
    rw [h₀per] at b2
    rw [hm₀, hm] at b1 b2
    have c1 : (0:ℝ) < H.s j := by have := H.s_mono hj0; rw [H.s_zero] at this; exact_mod_cast this
    have c2 : (H.s j : ℝ) < H.n := by exact_mod_cast s_lt H hj
    have d : m = m₀ := by
      have e1 : ((m - m₀ : ℤ) : ℝ) * H.n < 1 * H.n := by push_cast; linarith
      have e2 : (-1 : ℝ) * H.n < ((m - m₀ : ℤ) : ℝ) * H.n := by push_cast; linarith
      have e3 : ((m - m₀ : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right e1 hnR.le
      have e4 : (-1 : ℝ) < ((m - m₀ : ℤ) : ℝ) := lt_of_mul_lt_mul_right e2 hnR.le
      have e5 : m - m₀ < 1 := by exact_mod_cast e3
      have e6 : -1 < m - m₀ := by exact_mod_cast e4
      omega
    rw [hm, d]; ring
  · rw [hΦ₀]
    show plPer H.n H.v (h₀ θ) = plPer H.n H.v (h₀ θ - m₀ * H.n)
    have := hγ.per_int (h₀ θ) (-m₀)
    rw [← this]; congr 1; push_cast; ring

end RoundLean.Assembly.Heads
