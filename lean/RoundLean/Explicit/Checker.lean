/-
The checker for the certificates of the explicit partitions, in integer arithmetic, and the proof that it is sound (`cert_sound`).

All coordinates are natural numbers in units of 10⁻¹⁴.  A point (x, y) is stored as the single number x·2⁴⁷ + y,
so equal points are equal numbers and no table of vertices is needed.  The checker only uses `Nat` arithmetic,
which the kernel evaluates with big-number arithmetic.
-/
import Mathlib.Data.List.GetD
import RoundLean.Polygon.Tiling
import RoundLean.Polygon.Aspect

open Metric Set

namespace RoundLean

/-! ### the checker -/

/-- the length 1 in units of 10⁻¹⁴ -/
def UU : ℕ := 100000000000000
/-- 2⁴⁷ -/
def KK : ℕ := 140737488355328

def X (p : ℕ) : ℕ := p / KK
def Y (p : ℕ) : ℕ := p % KK

/-- positive and negative part of the cross product of three points -/
def posN (a b c : ℕ) : ℕ := X a * Y b + X b * Y c + X c * Y a
def negN (a b c : ℕ) : ℕ := Y a * X b + Y b * X c + Y c * X a

def sq (n : ℕ) : ℕ := n * n
def ad (m n : ℕ) : ℕ := (m - n) + (n - m)
/-- squared distance -/
def d2 (a b : ℕ) : ℕ := sq (ad (X a) (X b)) + sq (ad (Y a) (Y b))

/-- consecutive pairs of a cyclic list -/
def cyc {α : Type} : List α → List (α × α)
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

/-- a piece: vertices counterclockwise, centre and radius of the inner circle, centre and radius of the outer circle -/
structure Piece where
  v : List ℕ
  c : ℕ
  r : ℕ
  o : ℕ
  R : ℕ

/-- one piece: strictly convex and counterclockwise, inner circle inside, outer circle outside, `R / r ≤ g / d` -/
def checkPiece (g d : ℕ) (p : Piece) : Bool :=
  Nat.ble 3 p.v.length
  && (cyc p.v).all (fun e => p.v.all fun c => Nat.ble (negN e.1 e.2 c) (posN e.1 e.2 c))
  && (cyc (cyc p.v)).all (fun q => Nat.blt (negN q.1.1 q.1.2 q.2.2) (posN q.1.1 q.1.2 q.2.2))
  && (cyc p.v).all (fun e => Nat.ble (negN e.1 e.2 p.c) (posN e.1 e.2 p.c)
      && Nat.ble (sq p.r * d2 e.2 e.1) (sq (posN e.1 e.2 p.c - negN e.1 e.2 p.c)))
  && p.v.all (fun a => Nat.ble (d2 a p.o) (sq p.R))
  && Nat.blt 0 p.r
  && Nat.ble (p.R * d) (g * p.r)

/-- edges of the boundary of the square: the right side upwards (vertices `r0 :: rt`), the left side downwards
(vertices `l0 :: lt`), and the horizontal edges `h` -/
structure Bdry where
  r0 : ℕ
  rt : List ℕ
  l0 : ℕ
  lt : List ℕ
  h : List (ℕ × ℕ)

def path : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | a, b :: t => (a, b) :: path b t

def lst : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: t => lst b t

def Bdry.edges (B : Bdry) : List (ℕ × ℕ) := path B.r0 B.rt ++ (path B.l0 B.lt ++ B.h)

def checkBd (B : Bdry) : Bool :=
  (B.r0 :: B.rt).all (fun a => Nat.beq (X a) UU)
  && Nat.beq (Y B.r0) 0 && Nat.beq (Y (lst B.r0 B.rt)) UU
  && (B.l0 :: B.lt).all (fun a => Nat.beq (X a) 0)
  && Nat.beq (Y B.l0) UU && Nat.beq (Y (lst B.l0 B.lt)) 0
  && B.h.all (fun e => Nat.beq (Y e.1) (Y e.2))

def swp (e : ℕ × ℕ) : ℕ × ℕ := (e.2, e.1)

/-- order used for sorting edges (soundness does not depend on it) -/
def leE (e f : ℕ × ℕ) : Bool :=
  match Nat.blt e.1 f.1 with
  | true => true
  | false => Nat.beq e.1 f.1 && Nat.ble e.2 f.2

def mrg : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    match leE x y with
    | true => x :: mrg n xs (y :: ys)
    | false => y :: mrg n (x :: xs) ys

/-- fuel of the merge -/
def FF : ℕ := 20000

def pass : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | a :: b :: t => mrg FF a b :: pass t
  | l => l

def iterPass : ℕ → List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | 0, l => l
  | n + 1, l => iterPass n (pass l)

/-- merge sort -/
def srt (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := (iterPass 14 (l.map fun e => [e])).flatten

def eqE : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | e :: s, f :: t => Nat.beq e.1 f.1 && (Nat.beq e.2 f.2 && eqE s t)
  | _, _ => false

/-- the oriented edges `E` of the pieces add up to the boundary of the square (reverse edges cancel) -/
def checkEdges (E : List (ℕ × ℕ)) (B : Bdry) : Bool :=
  eqE (srt (E ++ B.edges.map swp)) (srt (E.map swp ++ B.edges))

attribute [irreducible] UU KK FF leE

theorem cast_UU : (UU : ℝ) = 10 ^ 14 := by unfold UU; norm_num

/-! ### soundness: arithmetic -/

/-- the point of the plane encoded by a number -/
noncomputable def pt (p : ℕ) : ℂ := ⟨(X p : ℝ) / 10 ^ 14, (Y p : ℝ) / 10 ^ 14⟩

theorem cross_pt (a b c : ℕ) :
    cross (pt a) (pt b) (pt c) = ((posN a b c : ℝ) - negN a b c) / (10 ^ 14) ^ 2 := by
  unfold cross pt posN negN
  push_cast
  field_simp
  ring

theorem cast_ad (m n : ℕ) : ((ad m n : ℕ) : ℝ) ^ 2 = ((m : ℝ) - n) ^ 2 := by
  unfold ad
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

theorem norm_sq_pt (a b : ℕ) : ‖pt a - pt b‖ ^ 2 = (d2 a b : ℝ) / (10 ^ 14) ^ 2 := by
  have h : (d2 a b : ℝ) = ((X a : ℝ) - X b) ^ 2 + ((Y a : ℝ) - Y b) ^ 2 := by
    rw [← cast_ad, ← cast_ad]; unfold d2 sq; push_cast; ring
  rw [h, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, pt]
  field_simp

/-! ### soundness: cyclic lists -/

/-- cyclic indexing -/
def cg {α : Type} (l : List α) (d : α) (k : ℕ) : α := l.getD (k % l.length) d

theorem cyc_length {α : Type} (l : List α) : (cyc l).length = l.length := by
  cases l <;> simp [cyc]

theorem cyc_eq {α : Type} (l : List α) (d : α) :
    cyc l = (List.range l.length).map fun k => (cg l d k, cg l d (k + 1)) := by
  cases l with
  | nil => rfl
  | cons a t =>
    apply List.ext_getElem
    · simp [cyc]
    intro k h1 h2
    have hk : k < t.length + 1 := by simpa [cyc] using h1
    simp only [cyc, List.getElem_zip, List.getElem_map, List.getElem_range, cg, List.length_cons]
    rw [Nat.mod_eq_of_lt hk]
    congr 1
    · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    · rcases Nat.lt_or_ge k t.length with h3 | h3
      · rw [Nat.mod_eq_of_lt (by omega), List.getElem_append_left h3,
          List.getD_eq_getElem _ _ (by simpa using h3), List.getElem_cons_succ]
      · obtain rfl : k = t.length := by omega
        rw [Nat.mod_self]
        simp

theorem cg_mem {α : Type} {l : List α} (hl : 0 < l.length) (d : α) (k : ℕ) : cg l d k ∈ l := by
  unfold cg
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hl)]
  exact List.getElem_mem _

theorem cg_add {α : Type} (l : List α) (d : α) (k : ℕ) : cg l d (k + l.length) = cg l d k := by
  unfold cg; rw [Nat.add_mod_right]

theorem cg_mod_succ {α : Type} (l : List α) (d : α) (k : ℕ) : cg l d (k % l.length + 1) = cg l d (k + 1) := by
  unfold cg; rw [Nat.mod_add_mod]

theorem cyc_mem {α : Type} {l : List α} (hl : 0 < l.length) (d : α) (k : ℕ) :
    (cg l d k, cg l d (k + 1)) ∈ cyc l := by
  rw [cyc_eq l d, List.mem_map]
  refine ⟨k % l.length, List.mem_range.2 (Nat.mod_lt _ hl), ?_⟩
  rw [cg_mod_succ]
  unfold cg; rw [Nat.mod_mod]

theorem cg_cyc {α : Type} {l : List α} (hl : 0 < l.length) (d : α) (k : ℕ) :
    cg (cyc l) (d, d) k = (cg l d k, cg l d (k + 1)) := by
  have h : k % (cyc l).length < (cyc l).length := Nat.mod_lt _ (by rwa [cyc_length])
  unfold cg
  rw [List.getD_eq_getElem _ _ h]
  simp only [cyc_eq l d, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [cg_mod_succ]
  unfold cg; rw [Nat.mod_mod]

theorem cyc_cyc_mem {α : Type} {l : List α} (hl : 0 < l.length) (d : α) (k : ℕ) :
    ((cg l d k, cg l d (k + 1)), (cg l d (k + 1), cg l d (k + 2))) ∈ cyc (cyc l) := by
  have := cyc_mem (l := cyc l) (by rwa [cyc_length]) (d, d) k
  rwa [cg_cyc hl, cg_cyc hl] at this

/-- the vertices of a piece as a periodic sequence of points -/
noncomputable def vf (l : List ℕ) (k : ℕ) : ℂ := pt (cg l 0 k)

/-! ### soundness: one piece -/

theorem checkPiece_sound {g d : ℕ} (hd : 0 < d) {p : Piece} (h : checkPiece g d p = true) :
    ConvPoly p.v.length (vf p.v) ∧ (interior (hull (vf p.v))).Nonempty ∧
      aspect (hull (vf p.v)) ≤ (g : ℝ) / d := by
  unfold checkPiece at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hconv⟩, hstr⟩, hin⟩, hout⟩, hr⟩, hγ⟩ := h
  have hl : 0 < p.v.length := by omega
  have hU : (0:ℝ) < 10 ^ 14 := by norm_num
  have hP : ConvPoly p.v.length (vf p.v) := by
    refine ⟨hl, fun k => ?_, fun i j => ?_, fun i => ?_⟩
    · unfold vf; rw [cg_add]
    · unfold vf
      rw [cross_pt]
      have h1 := hconv _ (cyc_mem hl 0 i) _ (cg_mem hl 0 j)
      have h2 : ((negN (cg p.v 0 i) (cg p.v 0 (i + 1)) (cg p.v 0 j) : ℕ) : ℝ)
        ≤ posN (cg p.v 0 i) (cg p.v 0 (i + 1)) (cg p.v 0 j) := by exact_mod_cast h1
      exact div_nonneg (by linarith) (by positivity)
    · unfold vf
      rw [cross_pt]
      have h1 := hstr _ (cyc_cyc_mem hl 0 i)
      have h2 : ((negN (cg p.v 0 i) (cg p.v 0 (i + 1)) (cg p.v 0 (i + 2)) : ℕ) : ℝ)
        < posN (cg p.v 0 i) (cg p.v 0 (i + 1)) (cg p.v 0 (i + 2)) := by exact_mod_cast h1
      exact div_pos (by linarith) (by positivity)
  have hr' : (0:ℝ) < (p.r : ℝ) / 10 ^ 14 := div_pos (by exact_mod_cast hr) hU
  have hin' : ∀ i, (p.r : ℝ) / 10 ^ 14 * ‖vf p.v (i + 1) - vf p.v i‖
      ≤ cross (vf p.v i) (vf p.v (i + 1)) (pt p.c) := by
    intro i
    obtain ⟨h1, h2⟩ := hin _ (cyc_mem hl 0 i)
    simp only at h1 h2
    unfold vf
    rw [cross_pt]
    set a := cg p.v 0 i
    set b := cg p.v 0 (i + 1)
    have h1' : ((negN a b p.c : ℕ) : ℝ) ≤ posN a b p.c := by exact_mod_cast h1
    have h2' : (p.r : ℝ) ^ 2 * d2 b a ≤ ((posN a b p.c : ℝ) - negN a b p.c) ^ 2 := by
      have h3 : ((sq p.r * d2 b a : ℕ) : ℝ) ≤ ((sq (posN a b p.c - negN a b p.c) : ℕ) : ℝ) := by
        exact_mod_cast h2
      unfold sq at h3
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at h3
      rw [pow_two, pow_two]
      exact h3
    apply (pow_le_pow_iff_left₀ (by positivity) (div_nonneg (by linarith) (by positivity)) two_ne_zero).1
    rw [mul_pow, norm_sq_pt, div_pow, div_pow, div_mul_div_comm, ← pow_two]
    gcongr
  have hout' : ∀ i, ‖vf p.v i - pt p.o‖ ≤ (p.R : ℝ) / 10 ^ 14 := by
    intro i
    have h1 := hout _ (cg_mem hl 0 i)
    have h2 : (d2 (cg p.v 0 i) p.o : ℝ) ≤ (p.R : ℝ) ^ 2 := by
      have h3 : ((d2 (cg p.v 0 i) p.o : ℕ) : ℝ) ≤ ((sq p.R : ℕ) : ℝ) := by exact_mod_cast h1
      unfold sq at h3
      rw [Nat.cast_mul] at h3
      rw [pow_two]; exact h3
    unfold vf
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
    rw [norm_sq_pt, div_pow]
    gcongr
  have hγ' : (p.R : ℝ) / 10 ^ 14 ≤ (g : ℝ) / d * ((p.r : ℝ) / 10 ^ 14) := by
    have h1 : (p.R : ℝ) * d ≤ g * p.r := by exact_mod_cast hγ
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    rw [div_mul_div_comm, div_le_div_iff₀ hU (by positivity)]
    nlinarith
  exact ⟨hP, interior_nonempty_of_disk hr' (hP.closedBall_subset hin'),
    aspect_le_of_circles hP hr' hin' hout' hγ'⟩

/-! ### soundness: the edges -/

/-- crossing number of a list of oriented edges -/
noncomputable def eSum (x : ℂ) (L : List (ℕ × ℕ)) : ℤ := (L.map fun e => chi (pt e.1) (pt e.2) x).sum

theorem eSum_append (x : ℂ) (L M : List (ℕ × ℕ)) : eSum x (L ++ M) = eSum x L + eSum x M := by
  simp [eSum]

theorem eSum_cons (x : ℂ) (e : ℕ × ℕ) (M : List (ℕ × ℕ)) :
    eSum x (e :: M) = chi (pt e.1) (pt e.2) x + eSum x M := by
  simp [eSum]

theorem eSum_swp (x : ℂ) (L : List (ℕ × ℕ)) : eSum x (L.map swp) = -eSum x L := by
  induction L with
  | nil => simp [eSum]
  | cons e t ih =>
    rw [List.map_cons, eSum_cons, eSum_cons, ih]
    simp only [swp]
    rw [chi_swap]; ring

theorem eSum_perm (x : ℂ) {L M : List (ℕ × ℕ)} (h : L.Perm M) : eSum x L = eSum x M :=
  (h.map _).sum_eq

theorem mrg_perm (n : ℕ) (a b : List (ℕ × ℕ)) : (mrg n a b).Perm (a ++ b) := by
  induction n generalizing a b with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases a with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases b with
      | nil => simp [mrg]
      | cons y ys =>
        unfold mrg
        cases leE x y with
        | true => exact (ih xs (y :: ys)).cons x
        | false => exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

theorem pass_perm : ∀ l : List (List (ℕ × ℕ)), (pass l).flatten.Perm l.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: t => by
    simp only [pass, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mrg_perm _ a b).append (pass_perm t)

theorem iterPass_perm (n : ℕ) (l : List (List (ℕ × ℕ))) : (iterPass n l).flatten.Perm l.flatten := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih (pass l)).trans (pass_perm l)

theorem flatten_single (l : List (ℕ × ℕ)) : (l.map fun e => [e]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

theorem srt_perm (l : List (ℕ × ℕ)) : (srt l).Perm l := by
  have := iterPass_perm 14 (l.map fun e => [e])
  rwa [flatten_single] at this

theorem eqE_eq : ∀ {a b : List (ℕ × ℕ)}, eqE a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqE] at h
  | _ :: _, [], h => by simp [eqE] at h
  | (e1, e2) :: s, (f1, f2) :: t, h => by
    simp only [eqE, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2, eqE_eq h3]

theorem checkEdges_sound {E : List (ℕ × ℕ)} {B : Bdry} (h : checkEdges E B = true) (x : ℂ) :
    eSum x E = eSum x B.edges := by
  have h1 := eqE_eq h
  have h2 : (E ++ B.edges.map swp).Perm (E.map swp ++ B.edges) := by
    refine (srt_perm _).symm.trans ?_
    rw [h1]
    exact srt_perm _
  have h3 := eSum_perm x h2
  rw [eSum_append, eSum_append, eSum_swp, eSum_swp] at h3
  linarith

open Classical in
/-- 1 if `x` is left of the vertical line through `a` and below `a` -/
noncomputable def gg (x a : ℂ) : ℤ := if x.re < a.re ∧ x.im < a.im then 1 else 0

theorem chi_vertical {a b x : ℂ} (h : a.re = b.re) : chi a b x = gg x b - gg x a := by
  have e : cross a b x = (b.im - a.im) * (a.re - x.re) := by unfold cross; rw [h]; ring
  have h1 : a.im < b.im → (0 < cross a b x ↔ x.re < a.re) := by
    intro h2; rw [e, mul_pos_iff_of_pos_left (by linarith), sub_pos]
  have h2 : b.im < a.im → (cross a b x < 0 ↔ x.re < a.re) := by
    intro h2; rw [e]; constructor <;> intro h3 <;> nlinarith
  unfold chi gg
  rw [← h]
  split_ifs <;> first | (norm_num; done) | (exfalso; grind)

theorem path_sum (x : ℂ) (c : ℝ) : ∀ (a : ℕ) (t : List ℕ), (∀ b ∈ a :: t, (pt b).re = c) →
    eSum x (path a t) = gg x (pt (lst a t)) - gg x (pt a)
  | a, [], _ => by simp [path, lst, eSum]
  | a, b :: t, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    rw [path, eSum_cons, lst, path_sum x c b t (fun q hq => h q (by simp [hq])),
      chi_vertical (ha.trans hb.symm)]
    ring

theorem chi_horizontal {a b x : ℂ} (h : a.im = b.im) : chi a b x = 0 := by
  unfold chi
  split_ifs <;> first | rfl | (exfalso; grind)

theorem eSum_horizontal (x : ℂ) (L : List (ℕ × ℕ)) (h : ∀ e ∈ L, Y e.1 = Y e.2) : eSum x L = 0 := by
  induction L with
  | nil => rfl
  | cons e t ih =>
    rw [eSum_cons, ih (fun q hq => h q (by simp [hq])), chi_horizontal, add_zero]
    simp only [pt]; rw [h e (by simp)]

theorem checkBd_sound {B : Bdry} (h : checkBd B = true) (x : ℂ) : eSum x B.edges = cntSquare x := by
  unfold checkBd at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hR0⟩, hR1⟩, hL⟩, hL0⟩, hL1⟩, hH⟩ := h
  have cU : (UU : ℝ) / 10 ^ 14 = 1 := by rw [cast_UU]; norm_num
  have c0 : ((0 : ℕ) : ℝ) / 10 ^ 14 = 0 := by norm_num
  have mem_lst : ∀ (a : ℕ) (t : List ℕ), lst a t ∈ a :: t := by
    intro a t
    induction t generalizing a with
    | nil => simp [lst]
    | cons b t ih => rw [lst]; exact List.mem_cons_of_mem _ (ih b)
  have reR : ∀ b ∈ B.r0 :: B.rt, (pt b).re = 1 := by
    intro b hb; simp only [pt]; rw [hR b hb, cU]
  have reL : ∀ b ∈ B.l0 :: B.lt, (pt b).re = 0 := by
    intro b hb; simp only [pt]; rw [hL b hb, c0]
  have i1 : (pt B.r0).im = 0 := by simp only [pt]; rw [hR0, c0]
  have i2 : (pt (lst B.r0 B.rt)).im = 1 := by simp only [pt]; rw [hR1, cU]
  have i3 : (pt B.l0).im = 1 := by simp only [pt]; rw [hL0, cU]
  have i4 : (pt (lst B.l0 B.lt)).im = 0 := by simp only [pt]; rw [hL1, c0]
  unfold Bdry.edges
  rw [eSum_append, eSum_append, path_sum x 1 _ _ reR, path_sum x 0 _ _ reL, eSum_horizontal x _ hH]
  unfold gg cntSquare
  rw [i1, i2, i3, i4, reR _ (mem_lst _ _), reR B.r0 (by simp), reL _ (mem_lst _ _), reL B.l0 (by simp)]
  split_ifs <;> first | (norm_num; done) | (exfalso; grind)

theorem sum_map_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem eSum_cyc (x : ℂ) (l : List ℕ) : eSum x (cyc l) = cnt l.length (vf l) x := by
  unfold eSum cnt
  rw [cyc_eq l 0, List.map_map, sum_map_range]
  rfl

/-- all oriented edges of the pieces -/
def allEdges (ps : List Piece) : List (ℕ × ℕ) := ps.flatMap fun p => cyc p.v

theorem eSum_allEdges (x : ℂ) (ps : List Piece) :
    eSum x (allEdges ps) = (ps.map fun p => cnt p.v.length (vf p.v) x).sum := by
  unfold allEdges
  induction ps with
  | nil => rfl
  | cons p t ih => rw [List.flatMap_cons, eSum_append, ih, eSum_cyc, List.map_cons, List.sum_cons]

/-- the region of a piece -/
noncomputable def reg (p : Piece) : Set ℂ := hull (vf p.v)

theorem partition_of_checked (ps : List Piece)
    (h1 : ∀ p ∈ ps, ConvPoly p.v.length (vf p.v) ∧ (interior (hull (vf p.v))).Nonempty)
    (hE : ∀ x, eSum x (allEdges ps) = cntSquare x) :
    IsConvexPartition (fun i : Fin ps.length => reg ps[i.1]) unitSquare := by
  apply partition_of_cnt (fun i : Fin ps.length => ps[i.1].v.length) (fun i => vf ps[i.1].v)
    (fun i => (h1 _ (List.getElem_mem i.2)).1) (fun i => (h1 _ (List.getElem_mem i.2)).2)
  intro x
  rw [← hE x, eSum_allEdges]
  exact Fin.sum_univ_fun_getElem ps (fun p => cnt p.v.length (vf p.v) x)

attribute [irreducible] checkPiece checkBd checkEdges

/-- **Soundness of the checker.** -/
theorem cert_sound {ps : List Piece} {B : Bdry} {g d : ℕ} (hd : 0 < d)
    (h1 : ps.all (checkPiece g d) = true) (h2 : checkBd B = true) (h3 : checkEdges (allEdges ps) B = true)
    {n : ℕ} (hn : ps.length = n) :
    ∃ P : Fin n → Set ℂ, IsConvexPartition P unitSquare ∧ ∀ i, aspect (P i) ≤ (g : ℝ) / d := by
  have h4 : ∀ p ∈ ps, checkPiece g d p = true := List.all_eq_true.1 h1
  have h5 : ∀ p ∈ ps, ConvPoly p.v.length (vf p.v) ∧ (interior (hull (vf p.v))).Nonempty :=
    fun p hp => ⟨(checkPiece_sound hd (h4 p hp)).1, (checkPiece_sound hd (h4 p hp)).2.1⟩
  have h6 : ∀ x, eSum x (allEdges ps) = cntSquare x :=
    fun x => (checkEdges_sound h3 x).trans (checkBd_sound h2 x)
  subst hn
  exact ⟨fun i => reg ps[i.1], partition_of_checked ps h5 h6,
    fun i => (checkPiece_sound hd (h4 _ (List.getElem_mem i.2))).2.2⟩

end RoundLean
