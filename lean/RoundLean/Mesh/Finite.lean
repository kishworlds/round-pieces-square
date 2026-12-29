/-
The mesh is a finite set of lists, and each corner has its cell `K`.
-/
import RoundLean.Mesh.EdgeMatching

open Metric Set Filter Topology

namespace RoundLean.Assembly

variable {K : ℕ} {p : Par K}

/-! ### bounded parts of the patterns are finite -/

theorem lattice_bound {u v : ℤ} {D : ℝ} (h : ‖(u + v * zeta : ℂ)‖ ≤ D) : |(u:ℝ)| ≤ 2 * D ∧ |(v:ℝ)| ≤ 2 * D := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := (Complex.abs_im_le_norm _).trans h
  have h3 : (u + v * zeta : ℂ).im = v * (√3 / 2) := by simp [zeta]
  rw [lattice_re] at h1
  rw [h3, abs_mul, abs_of_pos (show 0 < √3 / 2 by linarith)] at h2
  have h4 : |(v:ℝ)| ≤ 5 / 4 * D := by nlinarith [abs_nonneg (v:ℝ)]
  have h5 : |(u:ℝ)| ≤ |(u:ℝ) + v / 2| + |(v:ℝ) / 2| := by
    have := abs_sub ((u:ℝ) + v / 2) (v / 2); simpa using this
  rw [abs_div, abs_two] at h5
  constructor <;> linarith [abs_nonneg (v:ℝ)]

theorem hex_bound {u v : ℤ} {z : ℂ} {C : ℝ} (hz : z ∈ hexAt (u + v * zeta)) (h : ‖z‖ ≤ C) :
    |(u:ℝ)| ≤ 2 * (C + 1) ∧ |(v:ℝ)| ≤ 2 * (C + 1) := by
  apply lattice_bound
  have h1 := hexAt_near hz
  have h2 : ‖(u + v * zeta : ℂ)‖ ≤ ‖z‖ + ‖(u + v * zeta : ℂ) - z‖ := by simpa using norm_add_le z ((u + v * zeta : ℂ) - z)
  rw [norm_sub_rev] at h2; linarith

/-- the numbers of the cells of the half-plane near a bounded set -/
theorem half_bound {c : SC} (hc : c.Valid) {q : ℂ} (hq : q ∈ c.poly.map (· + 3 / 2)) {C : ℝ} (h : ‖q‖ ≤ C) :
    (∃ k : ℤ, c = .house k ∧ |(k:ℝ)| ≤ 3 * C + 20) ∨ ∃ (a : ℤ) (j : ℕ), c = .hex a j ∧ |(a:ℝ)| ≤ 5 * C + 20 ∧ (j:ℝ) ≤ 3 * C + 20 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have hC : 0 ≤ C := (norm_nonneg q).trans h
  have hre := abs_le.1 ((Complex.abs_re_le_norm q).trans h)
  rcases c with k | ⟨a, j⟩
  · left
    refine ⟨k, rfl, ?_⟩
    obtain ⟨p', hp', hpz⟩ := List.mem_map.1 hq
    have e1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    have h2 : 2 * k ≤ q.re ∧ q.re ≤ 2 * k + 4 := by
      rw [← hpz]
      simp only [SC.poly, SC.verts, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [SV.pos, Complex.add_re, e1] <;> push_cast <;> constructor <;> linarith
    rw [abs_le]; constructor <;> linarith [hre.1, hre.2, h2.1, h2.2]
  · right
    refine ⟨a, j, rfl, ?_⟩
    have hj : 3 ≤ j := hc
    by_cases hj5 : j ≤ 5
    · have h1 := hex_low hj hj5 hq
      have h2 : (a:ℝ) - 6 ≤ q.re := by
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hq
        -- the vertex `up a j` is near `a`, and the diameter is at most 3
        have hu : (SV.up a j).pos + 3 / 2 ∈ (SC.hex a j).poly.map (· + 3 / 2) := by
          refine List.mem_map_of_mem (List.mem_map_of_mem ?_)
          simp only [SC.verts]; split_ifs <;> simp <;> omega
        have hd := halfPat_diam ⟨.hex a j, hc, rfl⟩ hu hq
        have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hd)).2
        have h4 : (a:ℝ) - 3 ≤ ((SV.up a j).pos + 3 / 2).re := by
          have e1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
          rw [Complex.add_re, e1]
          interval_cases j <;> simp only [SV.pos] <;> split_ifs <;> simp only <;> push_cast <;> linarith
        rw [Complex.sub_re] at h3; linarith
      have h5 : (j:ℝ) ≤ 5 := by exact_mod_cast hj5
      refine ⟨?_, by linarith⟩
      rw [abs_le]; constructor <;> linarith [hre.1, hre.2, h1.1]
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hex_regular a (by omega)] at hq
      have e : (a + ((j + 1 : ℕ) : ℂ) * omega : ℂ) = ((a - (j + 1) : ℤ) : ℂ) + ((j + 1 : ℤ) : ℂ) * zeta := by
        rw [omega_eq]; push_cast; ring
      rw [e] at hq
      obtain ⟨h1, h2⟩ := hex_bound hq h
      push_cast at h1 h2 ⊢
      have h3 := abs_le.1 h1
      have h4 := abs_le.1 h2
      refine ⟨?_, by linarith⟩
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem int_mem {k : ℤ} {N : ℕ} {B : ℝ} (h : |(k:ℝ)| ≤ B) (hB : B ≤ N) : k ∈ Icc (-(N:ℤ)) N := by
  have h1 := abs_le.1 (h.trans hB)
  constructor
  · exact_mod_cast h1.1
  · exact_mod_cast h1.2

/-- the cells of the wedge with numbers up to `N` -/
def wedgeBox (N : ℕ) : Set CC := insert .K ((⋃ s ∈ ({.one, .two} : Set Wall), (fun k => CC.H s k) '' Iic N) ∪
  (fun x : ℕ × ℕ => CC.C x.1 x.2) '' (Iic N ×ˢ Iic N))

theorem wedgeBox_finite (N : ℕ) : (wedgeBox N).Finite := by
  refine Set.Finite.insert _ (Set.Finite.union ?_ (((finite_Iic N).prod (finite_Iic N)).image _))
  exact Set.Finite.biUnion (by simp) fun s _ => (finite_Iic N).image _

theorem mem_wedgeBox {c : CC} (hc : c.Valid) {N : ℕ} (h : match c with | .H _ k => k ≤ N | .C a b => a ≤ N ∧ b ≤ N | _ => True) :
    c ∈ wedgeBox N := by
  rcases c with s | _ | ⟨s, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ (Or.inl ?_)
    exact mem_biUnion (by cases s <;> simp) ⟨k, h, rfl⟩
  · exact mem_insert_of_mem _ (Or.inr ⟨(a, b), h, rfl⟩)

/-- a cell of the wedge with a flat vertex in a bounded set has bounded numbers -/
theorem wedge_bound {c : CC} (hc : c.Valid) {v : CV} (hv : v ∈ c.verts) (hvt : ¬ v.Tabulated) {C : ℝ} (h : ‖v.flat‖ ≤ C) {N : ℕ}
    (hN : 5 * C + 20 ≤ N) : c ∈ wedgeBox N := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  have hN20 : 20 ≤ N := by exact_mod_cast (show (20:ℝ) ≤ N by linarith)
  -- cells along wall 1
  have hex : ∀ a b : ℕ, 6 ≤ a → 3 ≤ b → ∀ v ∈ (CC.C a b).verts, ‖v.flat‖ ≤ C → a ≤ N ∧ b ≤ N := by
    intro a b ha hb v hv h
    obtain ⟨h1, h2⟩ := hex_strip ha hb
    have h3 : v.flat ∈ (SC.hex a b).poly.map (· + 3 / 2) := by rw [← flat_strip h1 h2]; exact List.mem_map_of_mem hv
    rcases half_bound (c := .hex a b) hb h3 h with ⟨k, h4, -⟩ | ⟨a', j, h4, h5, h6⟩
    · cases h4
    · obtain ⟨rfl, rfl⟩ := SC.hex.inj h4
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)] at h5
      exact ⟨by exact_mod_cast h5.trans hN, by exact_mod_cast (show (b:ℝ) ≤ N by linarith)⟩
  have house : ∀ k : ℕ, ∀ v ∈ (CC.H .one k).verts, ‖v.flat‖ ≤ C → k ≤ N := by
    intro k v hv h
    by_cases hk : 3 ≤ k
    · obtain ⟨h1, h2⟩ := house_far hk
      have h3 : v.flat ∈ (SC.house k).poly.map (· + 3 / 2) := by
        rw [← flat_strip (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.2.2⟩) h2]; exact List.mem_map_of_mem hv
      rcases half_bound (c := .house k) trivial h3 h with ⟨k', h4, h5⟩ | ⟨a', j, h4, -⟩
      · obtain rfl := SC.house.inj h4
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at h5
        exact_mod_cast (show (k:ℝ) ≤ N by linarith)
      · cases h4
    · omega
  have hok := verts_ok hc v hv
  have hm : ‖v.mirror.flat‖ ≤ C := by rw [CV.flat_mirror hok hvt, norm_mir120]; exact h
  rcases c with s | _ | ⟨_ | _, k⟩ | ⟨a, b⟩
  · exact hc.elim
  · exact mem_wedgeBox hc trivial
  · exact mem_wedgeBox hc (house k v hv h)
  · exact mem_wedgeBox hc (house k v.mirror ((mirror_verts_mem (c := .H .one k) trivial).1 hv) hm)
  · obtain ⟨ha, hb⟩ := hc
    apply mem_wedgeBox (c := .C a b) ⟨ha, hb⟩
    show a ≤ N ∧ b ≤ N
    by_cases h1 : 6 ≤ a
    · exact hex a b h1 hb v hv h
    · by_cases h2 : 6 ≤ b
      · exact (hex b a h2 ha v.mirror ((mirror_verts_mem (c := .C b a) ⟨hb, ha⟩).1 hv) hm).symm
      · omega

/-- **a bounded part of a pattern is finite**, also with all cells that have a tabulated vertex -/
theorem pat_finite (κ : Kind K) (C : ℝ) : {T ∈ κ.pat | (∃ v, .inr v ∈ T) ∨ ∃ z : ℂ, .inl z ∈ T ∧ ‖z‖ ≤ C}.Finite := by
  have inl : ∀ {L : List ℂ} {z : ℂ}, (.inl z : PV) ∈ L.map .inl → z ∈ L := fun h => by
    obtain ⟨z', h1, h2⟩ := List.mem_map.1 h; cases h2; exact h1
  have inr : ∀ {L : List ℂ} {v : CV}, (.inr v : PV) ∉ L.map .inl := fun h => by
    obtain ⟨z', h1, h2⟩ := List.mem_map.1 h; cases h2
  rcases κ with _ | _ | j | l
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 * (C + 1))
    refine (((finite_Icc (-(N:ℤ)) N).prod (finite_Icc (-(N:ℤ)) N)).image
      fun x : ℤ × ℤ => ((hexAt (x.1 + x.2 * zeta)).map .inl : List PV)).subset ?_
    rintro _ ⟨⟨_, ⟨u, v, rfl⟩, rfl⟩, ⟨v', hv'⟩ | ⟨z, hz, hzC⟩⟩
    · exact (inr hv').elim
    · obtain ⟨h1, h2⟩ := hex_bound (inl hz) hzC
      exact ⟨(u, v), ⟨int_mem h1 hN, int_mem h2 hN⟩, rfl⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (5 * |C| + 20)
    have hC := le_abs_self C
    have hC0 := abs_nonneg C
    refine (((finite_Icc (-(N:ℤ)) N).image fun k => (((SC.house k).poly.map (· + 3 / 2)).map .inl : List PV)).union
      (((finite_Icc (-(N:ℤ)) N).prod (finite_Iic N)).image
        fun x : ℤ × ℕ => (((SC.hex x.1 x.2).poly.map (· + 3 / 2)).map .inl : List PV))).subset ?_
    rintro _ ⟨⟨_, ⟨c, hc, rfl⟩, rfl⟩, ⟨v', hv'⟩ | ⟨z, hz, hzC⟩⟩
    · exact (inr hv').elim
    · rcases half_bound hc (inl hz) hzC with ⟨k, rfl, h1⟩ | ⟨a, j, rfl, h1, h2⟩
      · exact Or.inl ⟨k, int_mem h1 (by linarith), rfl⟩
      · exact Or.inr ⟨(a, j), ⟨int_mem h1 (by linarith), by
          show j ≤ N; exact_mod_cast (show (j:ℝ) ≤ N by linarith)⟩, rfl⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (5 * |C| + 60)
    have hC := le_abs_self C
    have hC0 := abs_nonneg C
    refine ((wedgeBox_finite N).image fun c => c.verts.map cornerPV).subset ?_
    rintro _ ⟨⟨c, hc, rfl⟩, ht⟩
    refine ⟨c, ?_, rfl⟩
    rcases ht with ⟨v', hv'⟩ | ⟨z, hz, hzC⟩
    · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hv'
      have hwt := (cornerPV_inr.1 hwe).1
      by_cases hex : ∃ v ∈ c.verts, ¬ v.Tabulated
      · obtain ⟨v, hv, hvt⟩ := hex
        exact wedge_bound hc hv hvt (RoundLean.wedge_tab hc ⟨w, hw, hwt⟩ v hv hvt) (by linarith)
      · push Not at hex
        have hN60 : 60 ≤ N := by exact_mod_cast (show (60:ℝ) ≤ N by linarith)
        apply mem_wedgeBox hc
        rcases c with s | _ | ⟨_ | _, k⟩ | ⟨a, b⟩
        · trivial
        · trivial
        · show k ≤ N
          by_contra hcon
          exact ((house_far (show 3 ≤ k by omega)).1 w hw).not_tab hwt
        · show k ≤ N
          by_contra hcon
          have h2 := ((house_far (show 3 ≤ k by omega)).1 _ ((mirror_verts_mem (c := .H .one k) trivial).1 hw)).not_tab
          rw [CV.tabulated_mirror] at h2; exact h2 hwt
        · obtain ⟨ha, hb⟩ := hc
          show a ≤ N ∧ b ≤ N
          constructor <;> by_contra hcon
          · exact ((hex_far (show 9 ≤ a by omega) hb).1 w hw).not_tab hwt
          · have h2 := ((hex_far (show 9 ≤ b by omega) ha).1 _ ((mirror_verts_mem (c := .C b a) ⟨hb, ha⟩).1 hw)).not_tab
            rw [CV.tabulated_mirror] at h2; exact h2 hwt
    · obtain ⟨v, hv, hvz⟩ := List.mem_map.1 hz
      obtain ⟨hvt, hvf⟩ := cornerPV_inl.1 hvz
      exact wedge_bound (C := |C|) hc hv hvt (by rw [hvf]; exact hzC.trans hC) (by linarith)
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 * (|C| ^ (7 / 6 : ℝ) + 1))
    refine (((finite_univ (α := ZMod 7)).prod ((finite_Icc (-(N:ℤ)) N).prod (finite_Icc (-(N:ℤ)) N))).image
      (fun x : ZMod 7 × ℤ × ℤ => (((hexAt (x.2.1 + x.2.2 * zeta)).map fun z => e7 x.1 * z ^ (6 / 7 : ℂ)).map .inl : List PV))
      |>.insert (NC.apex.poly.map .inl)).subset ?_
    rintro _ ⟨⟨c, hc, rfl⟩, ⟨v', hv'⟩ | ⟨z, hz, hzC⟩⟩
    · exact (inr hv').elim
    · by_cases hap : c = .apex
      · subst hap; exact mem_insert _ _
      · obtain ⟨s, u, v, -, -, -, h2⟩ := RoundLean.cone_all hc hap
        have hz := inl hz
        rw [h2] at hz ⊢
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        rw [norm_mul, norm_e7, one_mul, norm_pow67] at hzC
        have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) _) (hzC.trans (le_abs_self C)) (by norm_num : (0:ℝ) ≤ 7 / 6)
        rw [← Real.rpow_mul (norm_nonneg x), show (6 / 7 : ℝ) * (7 / 6) = 1 by norm_num, Real.rpow_one] at h3
        obtain ⟨h4, h5⟩ := hex_bound hx h3
        exact mem_insert_of_mem _ ⟨(s, u, v), ⟨mem_univ s, int_mem h4 hN, int_mem h5 hN⟩, rfl⟩

/-! ### the mesh -/

/-- the mesh is finite -/
theorem mesh_finite (A : Atlas p) {δ : ℝ} (hδ : 0 < δ) (y : Fin A.num → ℂ) : (meshCells A δ y).Finite := by
  have key : meshCells A δ y ⊆ ⋃ i, (fun T => T.map ((A.ch i).place δ (y i))) ''
      {T ∈ (A.ch i).kind.pat | (∃ v, .inr v ∈ T) ∨ ∃ z : ℂ, .inl z ∈ T ∧ ‖z‖ ≤ (A.rad i / 2 + ‖y i‖) / (A.ch i).kind.scale δ} := by
    rintro L ⟨i, T, hT, ht, rfl⟩
    refine mem_iUnion.2 ⟨i, T, ⟨hT, ?_⟩, rfl⟩
    rcases ht with h | ⟨z, hz, -, hzr⟩
    · exact Or.inl h
    · refine Or.inr ⟨z, hz, ?_⟩
      have hsp := scale_pos (A.ch i).kind hδ
      rw [le_div_iff₀ hsp]
      have h1 : ((A.ch i).kind.scale δ : ℂ) * z = (A.ch i).put δ (y i) z + y i := by unfold LocalChart.put; ring
      have h2 := norm_add_le ((A.ch i).put δ (y i) z) (y i)
      rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le] at h2
      linarith
  exact (finite_iUnion fun i => (pat_finite _ _).image _).subset key

/-- each corner has its own chart in the atlas -/
theorem exists_wedge (A : Atlas p) (j : Fin (K + 6 + 1)) : ∃ i, (A.ch i).kind = .wedge j := by
  have h1 : cay (p.1 j) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_cay_real]
  obtain ⟨i, t, ⟨ht, htn⟩, e⟩ := mem_iUnion.1 (A.cover h1)
  have htn := mem_ball_zero_iff.1 htn
  exact ⟨i, ((A.ch i).corner t ⟨ht, mem_ball_zero_iff.2 (by linarith [A.rad_le i, A.rad_pos i])⟩ j e).2⟩

/-- the mesh has, at each corner, the image of every cell with a tabulated vertex, in particular of `K` -/
theorem corner_cells (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) (j : Fin (K + 6 + 1)) {c : CC} (hc : c.Valid)
    (ht : ∃ v ∈ c.verts, v.Tabulated) : ∃ i, (A.ch i).kind = .wedge j ∧ (c.verts.map cornerPV).map ((A.ch i).place δ (y i)) ∈ meshCells A δ y := by
  obtain ⟨i, hi⟩ := exists_wedge A j
  obtain ⟨v, hv, hvt⟩ := ht
  exact ⟨i, hi, i, _, by rw [hi]; exact ⟨c, hc, rfl⟩, Or.inl ⟨v, List.mem_map.2 ⟨v, hv, cornerPV_inr.2 ⟨hvt, rfl⟩⟩⟩, rfl⟩

/-- the mesh is not empty -/
theorem mesh_nonempty (A : Atlas p) (δ : ℝ) (y : Fin A.num → ℂ) : (meshCells A δ y).Nonempty := by
  obtain ⟨i, -, h⟩ := corner_cells A δ y 0 (c := .K) trivial ⟨.tip, by simp [CC.verts], Or.inl rfl⟩
  exact ⟨_, h⟩

end RoundLean.Assembly
