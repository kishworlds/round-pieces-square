/-
Sequences of holomorphic functions: Montel's theorem for a uniformly bounded sequence, and Hurwitz' theorem in the two forms that the
Riemann mapping theorem uses (limits of nonvanishing functions, limits of injective functions).
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli

open Metric Set Filter Topology

namespace RoundLean

/-! ### Montel -/

/-- **Montel.**  A uniformly bounded sequence of holomorphic functions on an open set has a subsequence that converges locally uniformly
(for open `Q` this is: uniformly on every compact subset, see `montel_compact`). -/
theorem montel {Q : Set ℂ} (hQ : IsOpen Q) {F : ℕ → ℂ → ℂ} {B : ℝ} (hF : ∀ n, DifferentiableOn ℂ (F n) Q)
    (hB : ∀ n, ∀ z ∈ Q, ‖F n z‖ ≤ B) :
    ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop Q := by
  have hr : ∀ z : Q, ∃ r > 0, ball (z : ℂ) r ⊆ Q := fun z => Metric.isOpen_iff.1 hQ z z.2
  choose r hr0 hr using hr
  let P : Set (Q → ℂ) := {g | (∀ z, ‖g z‖ ≤ B) ∧ ∀ z w : Q, dist w z < r z → dist (g w) (g z) ≤ 2 * B / r z * dist w z}
  let S : Set C(Q, ℂ) := {g | (g : Q → ℂ) ∈ P}
  have hPc : IsCompact P := by
    refine (isCompact_univ_pi fun _ : Q => isCompact_closedBall (0 : ℂ) B).of_isClosed_subset ?_ ?_
    · have e : P = (⋂ z, {g : Q → ℂ | ‖g z‖ ≤ B}) ∩
          ⋂ z, ⋂ w, ⋂ _ : dist w z < r z, {g : Q → ℂ | dist (g w) (g z) ≤ 2 * B / r z * dist w z} := by
        ext g; simp [P]
      rw [e]
      refine (isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iInter fun z => isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
    · intro g hg z _
      simpa using hg.1 z
  have hPS : ContinuousMap.toFun '' S = P := by
    ext g
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hg
      exact ⟨⟨g, continuous_iff_continuousAt.2 fun z => continuousAt_of_locally_lipschitz (hr0 z) _ (hg.2 z)⟩, hg, rfl⟩
  have hSe : Equicontinuous ((↑) : S → Q → ℂ) := by
    intro z
    refine Metric.equicontinuousAt_of_continuity_modulus (fun w => 2 * B / r z * dist w z) ?_ _ ?_
    · have : Continuous fun w : Q => 2 * B / r z * dist w z := by fun_prop
      simpa using this.tendsto z
    · filter_upwards [ball_mem_nhds z (hr0 z)] with w hw g
      rw [dist_comm]
      exact g.2.2 z w hw
  have hSc : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S (by rw [hPS]; exact hPc) hSe
  let G : ℕ → C(Q, ℂ) := fun n => ⟨fun z => F n z, (hF n).continuousOn.comp_continuous continuous_subtypeVal fun z => z.2⟩
  have hG : ∀ n, G n ∈ S := by
    refine fun n => ⟨fun z => hB n z z.2, fun z w hw => ?_⟩
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := F n) ((hF n).mono (hr z)) (fun y hy => ?_) hw
    rw [mem_closedBall, dist_eq_norm]
    calc ‖F n y - F n z‖ ≤ ‖F n y‖ + ‖F n z‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hB n y (hr z hy), hB n z z.2]
  have : LocallyCompactSpace Q := hQ.locallyCompactSpace
  obtain ⟨g, -, φ, hφ, hg⟩ := hSc.tendsto_subseq hG
  refine ⟨Function.extend Subtype.val g 0, φ, hφ, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have e : Function.extend Subtype.val g 0 ∘ (Subtype.val : Q → ℂ) = g :=
    funext fun z => Subtype.val_injective.extend_apply _ _ _
  rw [e]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hg

/-- the same with compact subsets, and with the two facts about the limit that are used later -/
theorem montel_compact {Q : Set ℂ} (hQ : IsOpen Q) {F : ℕ → ℂ → ℂ} {B : ℝ} (hF : ∀ n, DifferentiableOn ℂ (F n) Q)
    (hB : ∀ n, ∀ z ∈ Q, ‖F n z‖ ≤ B) :
    ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ f Q ∧ (∀ z ∈ Q, ‖f z‖ ≤ B) ∧
      ∀ K ⊆ Q, IsCompact K → TendstoUniformlyOn (fun n => F (φ n)) f atTop K := by
  obtain ⟨f, φ, hφ, h⟩ := montel hQ hF hB
  refine ⟨f, φ, hφ, h.differentiableOn (.of_forall fun n => hF _) hQ, fun z hz => ?_,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hQ).1 h⟩
  exact le_of_tendsto (h.tendsto_at hz).norm (.of_forall fun n => hB _ z hz)

/-! ### Hurwitz -/

/-- **Hurwitz.**  A locally uniform limit of holomorphic functions without zeros is identically zero or has no zeros. -/
theorem hurwitz {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) Q) (h0 : ∀ n, ∀ z ∈ Q, F n z ≠ 0) (h : TendstoLocallyUniformlyOn F f atTop Q) :
    (∀ z ∈ Q, f z = 0) ∨ ∀ z ∈ Q, f z ≠ 0 := by
  have hf : DifferentiableOn ℂ f Q := h.differentiableOn (.of_forall hF) hQ
  have hfa := hf.analyticOnNhd hQ
  by_contra! hcon
  obtain ⟨⟨a, ha, hfa0⟩, z, hz, hfz⟩ := hcon
  rcases (hfa z hz).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact hfa0 (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz h1 ha)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 h1).and (hQ.mem_nhds hz))
  have hcl : closedBall z (ρ / 2) ⊆ ball z ρ := closedBall_subset_ball (by linarith)
  have hclQ : closedBall z (ρ / 2) ⊆ Q := fun w hw => (hsub w (hcl hw)).2
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere z (ρ / 2)).exists_forall_le' (f := fun w => ‖f w‖) (a := 0)
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hclQ)).norm (fun w hw => by
      refine norm_pos_iff.2 ((hsub w (hcl (sphere_subset_closedBall hw))).1 ?_)
      intro hwz
      rw [mem_singleton_iff.1 hwz, mem_sphere, dist_self] at hw
      linarith)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hQ).1 h _ hclQ (isCompact_closedBall _ _)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu (m / 2) (by linarith)).exists
  have hd : DiffContOnCl ℂ (fun w => (F n w)⁻¹) (ball z (ρ / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by linarith : ρ / 2 ≠ 0)]
    exact ((hF n).mono hclQ).inv fun w hw => h0 n w (hclQ hw)
  have hfr : ∀ w ∈ frontier (ball z (ρ / 2)), ‖(F n w)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro w hw
    rw [frontier_ball _ (by linarith : ρ / 2 ≠ 0)] at hw
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have h2 := hn w (sphere_subset_closedBall hw)
    rw [dist_eq_norm] at h2
    linarith [hmin w hw, norm_sub_norm_le (f w) (F n w)]
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr
    (subset_closure (mem_ball_self (by linarith : 0 < ρ / 2)))
  have h4 := hn z (mem_closedBall_self (by linarith))
  rw [hfz, dist_zero_left] at h4
  rw [norm_inv] at h3
  have h5 := (inv_le_inv₀ (norm_pos_iff.2 (h0 n z hz)) (by linarith : 0 < m / 2)).1 h3
  linarith

/-- **Hurwitz for injective functions.**  A locally uniform limit of injective holomorphic functions is constant or injective. -/
theorem hurwitz_injOn {Q : Set ℂ} (hQ : IsOpen Q) (hc : IsPreconnected Q) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) Q) (hi : ∀ n, InjOn (F n) Q) (h : TendstoLocallyUniformlyOn F f atTop Q) :
    (∃ c, ∀ z ∈ Q, f z = c) ∨ InjOn f Q := by
  have hf : DifferentiableOn ℂ f Q := h.differentiableOn (.of_forall hF) hQ
  by_contra! hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [InjOn, not_forall] at h2
  obtain ⟨a, ha, b, hb, hab, hne⟩ := h2
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (hQ.sdiff (isClosed_singleton (x := a))) b ⟨hb, fun h => hne h.symm⟩
  have hsQ : ball b ρ ⊆ Q := fun w hw => (hsub hw).1
  have hlim : TendstoLocallyUniformlyOn (fun n w => F n w - F n a) (fun w => f w - f a) atTop (ball b ρ) :=
    (h.mono hsQ).sub ((h.tendsto_at ha).tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
  rcases hurwitz isOpen_ball (convex_ball b ρ).isPreconnected (fun n => ((hF n).mono hsQ).sub_const _)
    (fun n w hw h0 => (hsub hw).2 (hi n (hsQ hw) ha (sub_eq_zero.1 h0))) hlim with h3 | h3
  · obtain ⟨z, hz, hz'⟩ := h1 (f a)
    refine hz' ((hf.analyticOnNhd hQ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hb ?_ hz)
    filter_upwards [ball_mem_nhds b hρ] with w hw using sub_eq_zero.1 (h3 w hw)
  · exact h3 b (mem_ball_self hρ) (sub_eq_zero.2 hab.symm)

end RoundLean
