/-
The statements `PatFacts`, `PatMatchedStmt`, `EdgeOffWallStmt` of `Assembly/Steps.lean` about the patterns, proved.
-/
import RoundLean.Assembly.Steps
import RoundLean.Mesh.PatternMatching

open Metric Set

namespace RoundLean.Assembly

/-! ### tabulated and flat vertices -/

theorem cornerPV_inl {v : CV} {z : ℂ} : cornerPV v = .inl z ↔ ¬ v.Tabulated ∧ v.flat = z := by
  unfold cornerPV; split_ifs with h <;> simp [h]

theorem cornerPV_inr {v w : CV} : cornerPV v = .inr w ↔ v.Tabulated ∧ v = w := by
  unfold cornerPV; split_ifs with h <;> simp [h]

theorem cornerPV_inj {v w : CV} (hv : v.Ok) (hw : w.Ok) (h : cornerPV v = cornerPV w) : v = w := by
  by_cases h1 : w.Tabulated
  · rw [show cornerPV w = .inr w from cornerPV_inr.2 ⟨h1, rfl⟩] at h
    exact (cornerPV_inr.1 h).2
  · rw [show cornerPV w = .inl w.flat from cornerPV_inl.2 ⟨h1, rfl⟩] at h
    obtain ⟨h2, h3⟩ := cornerPV_inl.1 h
    exact CV.flat_inj hv hw h2 h1 h3

theorem isRotated_of_map {α β : Type*} {f : α → β} (hf : Function.Injective f) {l l' : List α} (h : l.map f ~r l'.map f) : l ~r l' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, hf.list_map ?_⟩
  rw [← hn, List.map_rotate]

theorem flat_list {c : CC} (h : ∀ v ∈ c.verts, ¬ v.Tabulated) : c.verts.map cornerPV = (c.verts.map CV.flat).map .inl := by
  rw [List.map_map]
  exact List.map_congr_left fun v hv => cornerPV_inl.2 ⟨h v hv, rfl⟩

/-- the cells without tabulated vertices are the cells `WCell` of `Mesh/WedgePattern.lean` -/
theorem wcell_iff {T : List ℂ} : (∃ c : CC, c.Valid ∧ (T.map .inl : List PV) ~r c.verts.map cornerPV) ↔ WCell T := by
  constructor
  · rintro ⟨c, hc, hr⟩
    have h : ∀ v ∈ c.verts, ¬ v.Tabulated := by
      intro v hv
      obtain ⟨z, -, hz⟩ := List.mem_map.1 (hr.mem_iff.2 (List.mem_map_of_mem hv))
      exact (cornerPV_inl.1 hz.symm).1
    rw [flat_list h] at hr
    exact ⟨c, hc, h, isRotated_of_map Sum.inl_injective hr⟩
  · rintro ⟨c, hc, h, hr⟩
    exact ⟨c, hc, by rw [flat_list h]; exact hr.map _⟩

/-- **the symmetries of the patterns, and the relations between them** (`PatFacts`) -/
theorem patFacts : PatFacts where
  plane_move T hT ε b h6 hb := hexPat_move hT h6 hb
  half_move T hT k := halfPat_shift k hT
  half_plane T hT := half_plane_iff hT
  wedge_one := by
    rintro T ⟨z, hz, h10, -, h5⟩
    rw [wcell_iff]
    exact ⟨fun h => h.one hz h5, fun ⟨T', hT', hr⟩ => WCell.of_half hT' hr hz h10 h5⟩
  wedge_two := by
    rintro T ⟨z, hz, h10, -, h5⟩
    rw [wcell_iff]; exact WCell.two_iff hz h10 h5
  wedge_tab c hc ht := RoundLean.wedge_tab hc ht
  cone_hex := by
    rintro s q ⟨u, v, rfl⟩ h
    rw [Complex.ofReal_one, one_mul] at h ⊢
    exact RoundLean.cone_hex s h
  cone_all c hc h := by
    obtain ⟨s, u, v, -, -, h1, h2⟩ := RoundLean.cone_all hc h
    exact ⟨s, _, ⟨u, v, by simp⟩, h1, h2⟩

/-! ### matching -/

/-- matching passes from the names to the positions, if different names are different positions -/
theorem matched_map {C N P : Type} (V : C → List N) (Val : C → Prop) (g : N → P)
    (hg : ∀ c, Val c → ∀ c', Val c' → ∀ v ∈ V c, ∀ w ∈ V c', g v = g w → v = w) (B : N → N → Prop) (B' : P → P → Prop)
    (hB : ∀ c, Val c → ∀ u w, (u, w) ∈ cyc (V c) → (B' (g u) (g w) ↔ B u w))
    (hm : ∀ c, Val c → ∀ u w, (u, w) ∈ cyc (V c) → (∀ c', Val c' → (u, w) ∈ cyc (V c') → c' = c) ∧
      ((B u w ∧ ∀ c', Val c' → (w, u) ∉ cyc (V c')) ∨
        (¬ B u w ∧ ∃ c', c' ≠ c ∧ Val c' ∧ (w, u) ∈ cyc (V c') ∧ ∀ c'', Val c'' → (w, u) ∈ cyc (V c'') → c'' = c'))) :
    ∀ T, (∃ c, Val c ∧ T = (V c).map g) → ∀ u w, (u, w) ∈ cyc T →
      (∀ T', (∃ c, Val c ∧ T' = (V c).map g) → (u, w) ∈ cyc T' → T' = T) ∧
      ((B' u w ∧ ∀ T', (∃ c, Val c ∧ T' = (V c).map g) → (w, u) ∉ cyc T') ∨
        (¬ B' u w ∧ ∃ T', (∃ c, Val c ∧ T' = (V c).map g) ∧ T' ≠ T ∧ (w, u) ∈ cyc T' ∧
          ∀ T'', (∃ c, Val c ∧ T'' = (V c).map g) → (w, u) ∈ cyc T'' → T'' = T')) := by
  have pull : ∀ c, Val c → ∀ c', Val c' → ∀ a ∈ V c, ∀ b ∈ V c, (g a, g b) ∈ cyc ((V c').map g) → (a, b) ∈ cyc (V c') := by
    intro c hc c' hc' a ha b hb h
    rw [cyc_map] at h
    obtain ⟨⟨a', b'⟩, h1, h2⟩ := List.mem_map.1 h
    obtain ⟨m1, m2⟩ := mem_of_cyc h1
    obtain rfl := hg c' hc' c hc a' m1 a ha (congrArg Prod.fst h2)
    obtain rfl := hg c' hc' c hc b' m2 b hb (congrArg Prod.snd h2)
    exact h1
  rintro T ⟨c, hc, rfl⟩ u w huw
  rw [cyc_map] at huw
  obtain ⟨⟨a, b⟩, hab, e⟩ := List.mem_map.1 huw
  obtain rfl : g a = u := congrArg Prod.fst e
  obtain rfl : g b = w := congrArg Prod.snd e
  obtain ⟨ha, hb⟩ := mem_of_cyc hab
  obtain ⟨h1, h2⟩ := hm c hc a b hab
  constructor
  · rintro T' ⟨c', hc', rfl⟩ h
    rw [h1 c' hc' (pull c hc c' hc' a ha b hb h)]
  · rcases h2 with ⟨h2, h3⟩ | ⟨h2, c', hne, hc', h3, h4⟩
    · refine Or.inl ⟨(hB c hc a b hab).2 h2, ?_⟩
      rintro T' ⟨c', hc', rfl⟩ h
      exact h3 c' hc' (pull c hc c' hc' b hb a ha h)
    · refine Or.inr ⟨fun h => h2 ((hB c hc a b hab).1 h), _, ⟨c', hc', rfl⟩, fun h => hne ?_, ?_, ?_⟩
      · refine h1 c' hc' (pull c hc c' hc' a ha b hb ?_)
        rw [h, cyc_map]; exact List.mem_map.2 ⟨_, hab, rfl⟩
      · rw [cyc_map]; exact List.mem_map.2 ⟨_, h3, rfl⟩
      · rintro T'' ⟨c'', hc'', rfl⟩ h
        rw [h4 c'' hc'' (pull c hc c'' hc'' b hb a ha h)]

/-- the plane, from high hexagons of the half-plane -/
theorem plane_matched : ∀ T, (∃ q ∈ latt 1, T = hexAt q) → ∀ u w, (u, w) ∈ cyc T →
    (∀ T', (∃ q ∈ latt 1, T' = hexAt q) → (u, w) ∈ cyc T' → T' = T) ∧
    ∃ T', (∃ q ∈ latt 1, T' = hexAt q) ∧ T' ≠ T ∧ (w, u) ∈ cyc T' ∧ ∀ T'', (∃ q ∈ latt 1, T'' = hexAt q) → (w, u) ∈ cyc T'' → T'' = T' := by
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  -- the centre is determined by the oriented edge
  have uniq : ∀ q q' u w : ℂ, (u, w) ∈ cyc (hexAt q) → (u, w) ∈ cyc (hexAt q') → q = q' := by
    intro q q' u w h h'
    simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have a1 := congrArg Complex.re h1 <;> have a2 := congrArg Complex.im h1 <;>
      have b1 := congrArg Complex.re h2 <;> have b2 := congrArg Complex.im h2 <;>
      simp only [Complex.add_re, Complex.add_im] at a1 a2 b1 b2 <;>
      first
      | exact add_right_cancel h1
      | (exfalso; linarith)
  -- the reversed edge belongs to the neighbour
  have rev : ∀ q u w : ℂ, (u, w) ∈ cyc (hexAt q) → ∃ i < 6, (w, u) ∈ cyc (hexAt (q + zeta ^ i)) := by
    have z2 : zeta ^ 2 = zeta - 1 := by rw [pow_two, zeta_sq]
    have z3 : zeta ^ 3 = -1 := by rw [pow_succ, z2]; linear_combination zeta_sq
    have z4 : zeta ^ 4 = -zeta := by rw [pow_succ, z3]; ring
    have z5 : zeta ^ 5 = 1 - zeta := by rw [pow_succ, z4]; linear_combination -zeta_sq
    intro q u w h
    simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨1, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, pow_one]
      right; right; right; left; constructor <;> apply Complex.ext <;> simp [zeta] <;> ring
    · refine ⟨2, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, z2]
      right; right; right; right; left; constructor <;> apply Complex.ext <;> simp [zeta] <;> ring
    · refine ⟨3, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, z3]
      right; right; right; right; right; constructor <;> apply Complex.ext <;> simp <;> ring
    · refine ⟨4, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, z4]
      left; constructor <;> apply Complex.ext <;> simp [zeta] <;> ring
    · refine ⟨5, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, z5]
      right; left; constructor <;> apply Complex.ext <;> simp [zeta] <;> ring
    · refine ⟨0, by norm_num, ?_⟩
      simp only [hexAt, cyc, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false, pow_zero]
      right; right; left; constructor <;> apply Complex.ext <;> simp <;> ring
  rintro T ⟨q, hq, rfl⟩ u w h
  refine ⟨?_, ?_⟩
  · rintro T' ⟨q', -, rfl⟩ h'; rw [uniq q' q u w h' h]
  · obtain ⟨i, -, hi⟩ := rev q u w h
    have hz6 : (zeta ^ i) ^ 6 = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta_primitive.pow_eq_one, one_pow]
    have h1 : (1:ℂ) ∈ latt 1 := ⟨1, 0, by simp⟩
    refine ⟨_, ⟨_, add_mem hq (by simpa using latt_unit hz6 h1), rfl⟩, ?_, hi, ?_⟩
    · intro e
      have h2 : q + zeta ^ i + ⟨1 / 2, √3 / 6⟩ = q + ⟨1 / 2, √3 / 6⟩ := by
        have := congrArg List.head? e; simpa [hexAt] using this
      have h3 : zeta ^ i = 0 := by linear_combination h2
      exact sixth_ne hz6 h3
    · rintro T'' ⟨q', -, rfl⟩ h'; rw [uniq q' _ w u h' hi]

theorem foot_ok {u w : CV} (h : CC.Bdry u w) : u.Ok ∧ w.Ok := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;> exact ⟨trivial, trivial⟩

/-- **the cells of a pattern are matched along edges, in terms of positions** (`PatMatchedStmt`) -/
theorem patMatched : PatMatchedStmt := by
  rintro K (_ | _ | j | l) T hT u w huw
  · -- plane
    have e : ∀ T : List PV, T ∈ (Kind.plane : Kind K).pat ↔ ∃ L, (∃ q ∈ latt 1, L = hexAt q) ∧ T = L.map .inl := by
      intro T; constructor
      · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨a, b, by simp⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, b, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨a, b, by rw [Complex.ofReal_one, one_mul]⟩, rfl⟩
    obtain ⟨L, hL, rfl⟩ := (e T).1 hT
    have pull : ∀ {L : List ℂ} {u w : PV}, (u, w) ∈ cyc (L.map .inl) → ∃ a b, (a, b) ∈ cyc L ∧ u = .inl a ∧ w = .inl b := by
      intro L u w h; rw [cyc_map] at h
      obtain ⟨⟨a, b⟩, h1, h2⟩ := List.mem_map.1 h
      exact ⟨a, b, h1, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
    have push : ∀ {L : List ℂ} {a b : ℂ}, (a, b) ∈ cyc L → ((.inl a, .inl b) : PV × PV) ∈ cyc (L.map .inl) := by
      intro L a b h; rw [cyc_map]; exact List.mem_map.2 ⟨_, h, rfl⟩
    obtain ⟨a, b, hab, rfl, rfl⟩ := pull huw
    obtain ⟨h1, L', hL', hne, h2, h3⟩ := plane_matched L hL a b hab
    refine ⟨?_, Or.inr ⟨fun h => h, L'.map .inl, (e _).2 ⟨L', hL', rfl⟩, fun h => hne (Sum.inl_injective.list_map h), push h2, ?_⟩⟩
    · intro T' hT' h
      obtain ⟨L₁, hL₁, rfl⟩ := (e T').1 hT'
      obtain ⟨a', b', h4, h5, h6⟩ := pull h
      cases h5; cases h6; rw [h1 L₁ hL₁ h4]
    · intro T' hT' h
      obtain ⟨L₁, hL₁, rfl⟩ := (e T').1 hT'
      obtain ⟨a', b', h4, h5, h6⟩ := pull h
      cases h5; cases h6; rw [h3 L₁ hL₁ h4]
  · -- half-plane
    have e : ∀ T : List PV, T ∈ (Kind.half : Kind K).pat ↔ ∃ c : SC, c.Valid ∧ T = c.verts.map fun v => .inl (v.pos + 3 / 2) := by
      intro T; constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, by simp [SC.poly, Function.comp_def]⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, by simp [SC.poly, Function.comp_def]⟩
    have h := matched_map SC.verts SC.Valid (fun v => (.inl (v.pos + 3 / 2) : PV))
      (fun c hc c' hc' v hv w hw h => SV.pos_inj (SC.verts_ok hc hv) (SC.verts_ok hc' hw) (add_right_cancel (Sum.inl_injective h)))
      SC.Floor (Kind.half : Kind K).WallEdge (fun c hc u w huw => ?_) (fun c hc u w huw => ?_) T ((e T).1 hT) u w huw
    · simpa only [e] using h
    · obtain ⟨hu, hw⟩ := mem_of_cyc huw
      have ft : ∀ (k : ℤ), (3 / 2 + 2 * (k:ℂ)) = (SV.foot k).pos + 3 / 2 := by
        intro k; simp only [SV.pos]; apply Complex.ext <;> simp <;> ring
      constructor
      · rintro ⟨k, h1, h2⟩
        have h2' : (3 / 2 + 2 * ((k:ℂ) + 1)) = 3 / 2 + 2 * (((k + 1 : ℤ)) : ℂ) := by push_cast; ring
        rw [h2'] at h2
        rw [ft] at h1 h2
        exact ⟨k, SV.pos_inj (SC.verts_ok hc hu) trivial (add_right_cancel (Sum.inl_injective h1)),
          SV.pos_inj (SC.verts_ok hc hw) trivial (add_right_cancel (Sum.inl_injective h2))⟩
      · rintro ⟨k, rfl, rfl⟩
        refine ⟨k, by rw [ft], ?_⟩
        have h2' : (3 / 2 + 2 * ((k:ℂ) + 1)) = 3 / 2 + 2 * (((k + 1 : ℤ)) : ℂ) := by push_cast; ring
        show (Sum.inl _ : PV) = _
        rw [h2', ft]
    · obtain ⟨h1, h2⟩ := strip_matched hc huw
      exact ⟨h1, h2⟩
  · -- wedge
    refine matched_map CC.verts CC.Valid cornerPV
      (fun c hc c' hc' v hv w hw h => cornerPV_inj (verts_ok hc v hv) (verts_ok hc' w hw) h)
      CC.Bdry (Kind.wedge j : Kind K).WallEdge (fun c hc u w huw => ?_) (fun c hc u w huw => CC.corner_matched hc huw) T hT u w huw
    obtain ⟨hu, hw⟩ := mem_of_cyc huw
    constructor
    · rintro ⟨u₀, w₀, hb, h1, h2⟩
      obtain ⟨o1, o2⟩ := foot_ok hb
      rwa [cornerPV_inj (verts_ok hc u hu) o1 h1, cornerPV_inj (verts_ok hc w hw) o2 h2]
    · intro h; exact ⟨u, w, h, rfl, rfl⟩
  · -- cone
    have e : ∀ T : List PV, T ∈ (Kind.cone l : Kind K).pat ↔ ∃ c : NC, c.Valid ∧ T = c.verts.map fun v => .inl v.pos := by
      intro T; constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp [NC.poly, Function.comp_def]⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp [NC.poly, Function.comp_def]⟩
    have h := matched_map NC.verts NC.Valid (fun v => (.inl v.pos : PV))
      (fun c hc c' hc' v hv w hw h => NV.pos_inj (Sum.inl_injective h))
      (fun _ _ => False) (Kind.cone l : Kind K).WallEdge (fun c hc u w huw => Iff.rfl)
      (fun c hc u w huw => ⟨(NC.cone_matched hc huw).1, Or.inr ⟨fun h => h, (NC.cone_matched hc huw).2⟩⟩) T ((e T).1 hT) u w huw
    simpa only [e] using h

/-! ### edges that are not on the boundary -/

theorem CV.strip_pos {v : CV} (hv : v.Ok) (h1 : v.One) (hw : ¬ v.OnWall) : 0 < v.strip.im := by
  rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact h1.elim
  · exact absurd trivial hw
  all_goals (simp only [CV.strip, Complex.add_im, SV.pos]; norm_num)
  all_goals (split_ifs <;> first | positivity | norm_num)

/-- flat positions are in the closed wedge, and off the walls in the open wedge -/
theorem flat_mem {v : CV} (hv : v.Ok) (ht : ¬ v.Tabulated) :
    (0 ≤ v.flat.im ∧ 0 ≤ (mir120 v.flat).im) ∧ (¬ v.OnWall → v.flat ∈ wedgeM) := by
  have key : ∀ v : CV, v.Ok → ¬ v.Tabulated → 0 ≤ v.flat.im ∧ (¬ v.OnWall → 0 < v.flat.im) := by
    intro v hv ht
    by_cases h1 : v.One
    · rw [h1.flat_eq.2]; exact ⟨v.strip_im_nonneg, CV.strip_pos hv h1⟩
    · have h2 := (CV.one_or hv ht).resolve_left h1
      have h3 := (CV.sep (CV.ok_mirror hv) (by rwa [CV.tabulated_mirror]) h2 (by rwa [CV.mirror_mirror])).2
      rw [← h2.flat_eq.2, CV.flat_mirror hv ht, mir120_mir120] at h3
      exact ⟨by linarith, fun _ => by linarith⟩
  have hm : v.mirror.OnWall ↔ v.OnWall := by
    rcases v with _ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨s, k⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> exact Iff.rfl
  obtain ⟨h1, h2⟩ := key v hv ht
  obtain ⟨h3, h4⟩ := key v.mirror (CV.ok_mirror hv) (by rwa [CV.tabulated_mirror])
  rw [CV.flat_mirror hv ht] at h3 h4
  exact ⟨⟨h1, h3⟩, fun h => ⟨h2 h, h4 (by rwa [hm])⟩⟩

theorem edgeOffWall : EdgeOffWallStmt := by
  rintro K (_ | _ | j | l) T hT u w huw hne
  · obtain ⟨L, -, rfl⟩ := hT
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (mem_of_cyc huw).1
    exact Or.inl (mem_univ z)
  · obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hT
    rw [cyc_map, SC.poly, List.map_map, cyc_map] at huw
    obtain ⟨_, h1, h2⟩ := List.mem_map.1 huw
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 h1
    obtain rfl : (.inl (a.pos + 3 / 2) : PV) = u := congrArg Prod.fst h2
    obtain rfl : (.inl (b.pos + 3 / 2) : PV) = w := congrArg Prod.snd h2
    obtain ⟨ha, hb⟩ := mem_of_cyc hab
    have hp : ∀ v : SV, (∀ k, v ≠ .foot k) → 0 < (v.pos + 3 / 2).im := by
      intro v hv
      rcases v with k | k | k | k | ⟨a, i⟩ | ⟨a, i⟩
      · exact absurd rfl (hv k)
      all_goals (simp only [Complex.add_im, SV.pos]; norm_num)
      all_goals (split_ifs <;> first | positivity | norm_num)
    by_cases h3 : ∀ k, a ≠ .foot k
    · exact Or.inl (hp a h3)
    · by_cases h4 : ∀ k, b ≠ .foot k
      · exact Or.inr (hp b h4)
      · exfalso; push Not at h3 h4
        obtain ⟨k, rfl⟩ := h3
        obtain ⟨k', rfl⟩ := h4
        rcases SC.kinds hc with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨a, j, hj, rfl⟩
        · simp [SC.verts, cyc] at hab
          obtain ⟨rfl, rfl⟩ := hab
          apply hne
          refine ⟨k, ?_, ?_⟩ <;> congr 1 <;> simp only [SV.pos] <;> apply Complex.ext <;> simp <;> ring
        · rw [SC.verts_odd] at ha; simp at ha
        · rw [SC.verts_even] at ha; simp at ha
        · rw [SC.verts_high a hj] at ha; simp at ha
  · obtain ⟨c, hc, rfl⟩ := hT
    rw [cyc_map] at huw
    obtain ⟨⟨a, b⟩, hab, h2⟩ := List.mem_map.1 huw
    obtain rfl : cornerPV a = u := congrArg Prod.fst h2
    obtain rfl : cornerPV b = w := congrArg Prod.snd h2
    obtain ⟨ha, hb⟩ := mem_of_cyc hab
    have hp : ∀ v ∈ c.verts, ¬ v.OnWall → (Kind.wedge j : Kind K).OffWall (cornerPV v) := by
      intro v hv hvw
      by_cases ht : v.Tabulated
      · rw [show cornerPV v = .inr v from cornerPV_inr.2 ⟨ht, rfl⟩]
        exact ⟨fun h => hvw (by rw [h]; trivial), fun s k h => hvw (by rw [h]; trivial)⟩
      · rw [show cornerPV v = .inl v.flat from cornerPV_inl.2 ⟨ht, rfl⟩]
        exact (flat_mem (verts_ok hc v hv) ht).2 hvw
    rcases CC.off_wall hc hab (fun h => hne ⟨a, b, h, rfl, rfl⟩) with h | h
    · exact Or.inl (hp a ha h)
    · exact Or.inr (hp b hb h)
  · obtain ⟨c, -, rfl⟩ := hT
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (mem_of_cyc huw).1
    exact Or.inl (mem_univ z)

end RoundLean.Assembly
