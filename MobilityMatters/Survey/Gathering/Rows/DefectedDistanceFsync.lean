module

public import MobilityMatters.Survey.Gathering.DefectedDistanceFsyncModel
public import MobilityMatters.Survey.Gathering.DefectedAdversarialFsync
public import MobilityMatters.Plane.SmallestDisk
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# The variant `defected_distance_fsync` of the family `gathering`: the rows of [Kim2023Gathering]

[Kim2023Gathering]: Y. Kim, M. Shibata, Y. Sudo, J. Nakamura, Y. Katayama, T. Masuzawa, *Gathering of
Mobile Robots with Defected Views*, OPODIS 2022, LIPIcs 253:14 (hub task 7284). The rows are over
`model_defected_distance_fsync`: `n ≥ 3` robots, each of which sees `n - 2` closest robots off its
own point, ties broken by the adversary.

Assumptions: point robots, no faults, no agreement on the frames, oblivious, rigid moves, weak
multiplicity among the robots seen, transparent, FSYNC, unlimited visibility; starts are arbitrary.

| row or source statement | Lean | status |
|---|---|---|
| Theorem 18 p. 14:14, three robots, impossible | `obligation_lb_Kim2023Gathering_defected_distance_fsync_0` | PROVED |
| its class is met (idle robots on a gathered start) | `lb_met` | PROVED |
| Theorem 17 p. 14:13, four robots, O(1) time, no colours | `obligation_Kim2023Gathering_defected_distance_fsync_0` | PROVED (own triangle rule, see below) |
| survey optimality, colours, four robots or more | `obligation_optimal_colours_defected_distance_fsync` | PROVED (the lower half `0 ≤ colours` is trivial) |
| survey optimality, time, upper half, four robots or more | `obligation_optimal_time_defected_distance_fsync_upper` | PROVED |
| four rounds are enough for every team of four or more | `prog_gathersWithin` | PROVED |
| Lemmas 4 and 5 pp. 14:6-7, two rounds once two robots share a point | `acc_gathers` | PROVED for `n ≥ 4` |
| Lemma 6 p. 14:7, `n ≥ 5` single robots: two of them meet | `five_meet` | PROVED for the distance view |
| the adversarial view of Theorem 7 | none | NOT STATED here (another variant) |
| Algorithm 2 with the source's rule for isosceles triangles | none | NOT FORMALISED |

**The program** (`prog`) is ours. It is one program for all teams of four robots or more. It has the
structure of Algorithms 1 and 2 of the source (pp. 14:6 and 14:8).
* All the points a robot sees, its own included, are marked multiple, or none is: it goes to
  `point` of the set of these points. `point` is the centre of the smallest enclosing disk (as in
  Algorithm 1), except for three points whose triangle has a longest side and is not equilateral:
  then it is the midpoint of the longest side if it is unique (as in Algorithm 2), and the common end
  of the two longest sides if there are two. The source takes the midpoint of the base there. With
  the common end the case of three or four longest lines (Lemmas 15 and 16) is one short argument.
* Otherwise a robot alone on its point goes to a multiple point it sees, and the others stay.

**Proof for four robots.** If no two robots miss the same robot, the missed robots form two swapped
pairs `{p, q}`, `{r, s}` (a cycle of four would be a rhombus whose diagonals are at most its sides,
`no_rhombus`), and `|pq|`, `|rs|` are at least the four other distances. Then two robots meet, or the
next configuration has one pair strictly farther apart than all others (`four_main`); from such a
configuration two robots meet in the next round (`far_meet`).

**Proof for five robots or more.** By Helly's theorem at most three points decide the smallest
enclosing disk (`exists_support`). If no two robots miss the same robot, at least two robots see all
of these points, and they go to the same centre.

**Declared deviations.** The frames are chosen again in every round (engine finding D1): the upper
rows are stronger than the source's in this respect, and the impossibility weaker. The adversary of
the impossibility uses one chirality in the whole run, but it turns the frames with the triangle.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Gathering.RowsDefectedDistanceFsync

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.DefectedView
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED center radius isSED_center
  isSED_unique isSED_nonempty center_frame frame_dist frame_midpoint)
open MobilityMatters.Survey.Gathering.DefectedAdversarialFsync (AdversarialView accompanied_sees_all
  single_view_card)

noncomputable section
open Classical

/-! ## The smallest enclosing disk is decided by at most three points -/

theorem center_eq {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : center S = c :=
  (isSED_unique (isSED_center (isSED_nonempty h)) h).1

theorem center_singleton (p : P) : center {p} = p :=
  center_eq (ρ := 0) ⟨by simp, fun _ _ h => dist_nonneg.trans (h p (by simp))⟩

/-- **At most three points decide the radius** (Helly's theorem in the plane). -/
theorem exists_support {S : Finset P} (hS : S.Nonempty) :
    ∃ T ⊆ S, T.card ≤ 3 ∧ T.Nonempty ∧ radius S ≤ radius T := by
  have hne : (S.powerset.filter (fun T => T.card ≤ 3 ∧ T.Nonempty)).Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨{x}, by simp [hx]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ radius hne
  have hT' := Finset.mem_filter.1 hT
  refine ⟨T, Finset.mem_powerset.1 hT'.1, hT'.2.1, hT'.2.2, ?_⟩
  have hH : (⋂ x ∈ S, Metric.closedBall x (radius T)).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun x _ => convex_closedBall x _)
    intro I hI hc
    have hfin : Module.finrank ℝ P = 2 := by simp
    rw [hfin] at hc
    rcases I.eq_empty_or_nonempty with rfl | hIn
    · simp
    · refine ⟨center I, ?_⟩
      have hle := hmax I (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI, by omega, hIn⟩)
      simp only [Set.mem_iInter, Metric.mem_closedBall]
      intro x hx
      rw [dist_comm]
      exact ((isSED_center hIn).1 x hx).trans hle
  obtain ⟨c, hc⟩ := hH
  simp only [Set.mem_iInter, Metric.mem_closedBall] at hc
  exact (isSED_center hS).2 c _ (fun x hx => by rw [dist_comm]; exact hc x hx)

/-- Every set between the deciding points and the whole set has the same centre. -/
theorem center_between {S S' T : Finset P} (hT : T.Nonempty) (h1 : T ⊆ S') (h2 : S' ⊆ S)
    (hr : radius S ≤ radius T) : center S' = center S := by
  have hS := isSED_center ((hT.mono h1).mono h2)
  exact center_eq (ρ := radius S) ⟨fun x hx => hS.1 x (h2 hx), fun c' ρ' h =>
    hr.trans ((isSED_center hT).2 c' ρ' fun x hx => h x (h1 hx))⟩

/-! ## The point a set of points decides -/

theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- `S` is a triangle with a longest side that is not equilateral, and `q` is the midpoint of the
longest side, or the common end of the two longest sides. -/
def TriDest (S : Finset P) (q : P) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} ∧
    ((dist a c < dist a b ∧ dist b c < dist a b ∧ q = _root_.midpoint ℝ a b) ∨
     (dist a b = dist a c ∧ dist b c < dist a b ∧ q = a))

theorem triDest_unique {S : Finset P} {q q' : P} (h : TriDest S q) (h' : TriDest S q') :
    q = q' := by
  obtain ⟨a, b, c, hab, hac, hbc, hS0, h⟩ := h
  obtain ⟨x, y, z, hxy, hxz, hyz, hS, h'⟩ := h'
  rw [hS0] at hS
  have hx : x ∈ ({a, b, c} : Finset P) := by rw [hS]; simp
  have hy : y ∈ ({a, b, c} : Finset P) := by rw [hS]; simp
  have hz : z ∈ ({a, b, c} : Finset P) := by rw [hS]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  have e1 := dist_comm a b
  have e2 := dist_comm a c
  have e3 := dist_comm b c
  clear hS hS0
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;>
    first
    | exact absurd (hx.trans hy.symm) hxy
    | exact absurd (hx.trans hz.symm) hxz
    | exact absurd (hy.trans hz.symm) hyz
    | (rw [hx, hy, hz] at h'
       rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
         first
         | (exfalso; linarith)
         | exact h3.trans g3.symm
         | exact h3.trans ((_root_.midpoint_comm _ _).trans g3.symm))

theorem triDest_frame (F : Frame) {S : Finset P} {q : P} (h : TriDest S q) :
    TriDest (S.image F.toLocal) (F.toLocal q) := by
  obtain ⟨a, b, c, hab, hac, hbc, hS, h⟩ := h
  have inj := toLocal_injective F
  have hs := F.scale_pos
  refine ⟨F.toLocal a, F.toLocal b, F.toLocal c, inj.ne hab, inj.ne hac, inj.ne hbc, ?_, ?_⟩
  · rw [hS, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · simp only [frame_dist]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨mul_lt_mul_of_pos_left h1 hs, mul_lt_mul_of_pos_left h2 hs,
        by rw [h3, frame_midpoint]⟩
    · exact Or.inr ⟨by rw [h1], mul_lt_mul_of_pos_left h2 hs, by rw [h3]⟩

theorem triDest_of_frame (F : Frame) {S : Finset P} {q : P} (h : TriDest (S.image F.toLocal) q) :
    TriDest S (F.toGlobal q) := by
  obtain ⟨a, b, c, hab, hac, hbc, hS, h⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a', F.toLocal a' = a := ⟨_, F.toLocal_toGlobal a⟩
  obtain ⟨b, rfl⟩ : ∃ a', F.toLocal a' = b := ⟨_, F.toLocal_toGlobal b⟩
  obtain ⟨c, rfl⟩ : ∃ a', F.toLocal a' = c := ⟨_, F.toLocal_toGlobal c⟩
  have hs := F.scale_pos
  have hS' : S = {a, b, c} := by
    apply Finset.image_injective (toLocal_injective F)
    show S.image F.toLocal = _
    rw [hS, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [frame_dist] at h
  refine ⟨a, b, c, fun e => hab (by rw [e]), fun e => hac (by rw [e]), fun e => hbc (by rw [e]),
    hS', ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨lt_of_mul_lt_mul_left h1 hs.le, lt_of_mul_lt_mul_left h2 hs.le, ?_⟩
    rw [h3, ← frame_midpoint, Frame.toGlobal_toLocal]
  · refine Or.inr ⟨mul_left_cancel₀ hs.ne' h1, lt_of_mul_lt_mul_left h2 hs.le, ?_⟩
    rw [h3, Frame.toGlobal_toLocal]

/-- **The point a set of points decides**: see `TriDest` for a triangle with a longest side that is
not equilateral; the centre of the smallest enclosing disk otherwise. -/
def point (S : Finset P) : P :=
  if h : ∃ q, TriDest S q then Classical.choose h else center S

theorem point_tri {S : Finset P} {q : P} (h : TriDest S q) : point S = q := by
  have hh : ∃ q, TriDest S q := ⟨q, h⟩
  unfold point
  rw [dite_eq_left hh]
  exact triDest_unique (Classical.choose_spec hh) h

theorem point_card {S : Finset P} (h : S.card ≠ 3) : point S = center S := by
  unfold point
  rw [dite_eq_right]
  rintro ⟨q, a, b, c, hab, hac, hbc, hS, -⟩
  exact h (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, hS⟩)

theorem point_singleton (p : P) : point {p} = p := by
  rw [point_card (by simp), center_singleton]

/-- `point` does not depend on the frame. -/
theorem point_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    F.toGlobal (point (S.image F.toLocal)) = point S := by
  by_cases h : ∃ q, TriDest S q
  · obtain ⟨q, hq⟩ := h
    rw [point_tri hq, point_tri (triDest_frame F hq), Frame.toGlobal_toLocal]
  · have h' : ¬ ∃ q, TriDest (S.image F.toLocal) q := fun ⟨q, hq⟩ => h ⟨_, triDest_of_frame F hq⟩
    unfold point
    rw [dite_eq_right h, dite_eq_right h', center_frame F hS, Frame.toGlobal_toLocal]

/-- A unique longest side: its midpoint. -/
theorem point_mid {a b c : P} (h1 : dist a c < dist a b) (h2 : dist b c < dist a b) :
    point {a, b, c} = _root_.midpoint ℝ a b := by
  refine point_tri ⟨a, b, c, ?_, ?_, ?_, rfl, Or.inl ⟨h1, h2, rfl⟩⟩
  · rintro rfl
    rw [dist_self] at h1
    exact absurd h1 (not_lt.2 dist_nonneg)
  · rintro rfl
    rw [dist_comm b a] at h2
    exact lt_irrefl _ h2
  · rintro rfl
    exact lt_irrefl _ h1

/-- Two longest sides: their common end. -/
theorem point_apex {a b c : P} (hbc : b ≠ c) (h1 : dist a b = dist a c)
    (h2 : dist b c < dist a b) : point {a, b, c} = a := by
  refine point_tri ⟨a, b, c, ?_, ?_, hbc, rfl, Or.inr ⟨h1, h2, rfl⟩⟩
  · rintro rfl
    rw [dist_self] at h2
    exact absurd h2 (not_lt.2 dist_nonneg)
  · rintro rfl
    rw [h1, dist_self] at h2
    exact absurd h2 (not_lt.2 dist_nonneg)

/-! ## Four points -/

theorem dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- In coordinates: a rhombus with corners `0, (x, y), (u, v), (z, w)` and side `√r` does not have
both diagonals at most `√r`. -/
theorem no_rhombus_real {x y u v z w r : ℝ} (hb1 : x ^ 2 + y ^ 2 = r)
    (hb2 : (u - x) ^ 2 + (v - y) ^ 2 = r) (hd2 : (u - z) ^ 2 + (v - w) ^ 2 = r)
    (hd1 : z ^ 2 + w ^ 2 = r) (h1 : u ^ 2 + v ^ 2 ≤ r) (h2 : (x - z) ^ 2 + (y - w) ^ 2 ≤ r)
    (p1 : 0 < u ^ 2 + v ^ 2) (p2 : 0 < (x - z) ^ 2 + (y - w) ^ 2) : False := by
  have A : (x - z) * u + (y - w) * v = 0 := by linear_combination (hd2 - hd1 - hb2 + hb1) / 2
  have B : (x - z) * (x + z) + (y - w) * (y + w) = 0 := by linear_combination hb1 - hd1
  have K1 : (x - z) * (u * (y + w) - v * (x + z)) = 0 := by
    linear_combination (y + w) * A - v * B
  have K2 : (y - w) * (u * (y + w) - v * (x + z)) = 0 := by
    linear_combination u * B - (x + z) * A
  have K : u * (y + w) - v * (x + z) = 0 := by
    by_contra hK
    have e1 := (mul_eq_zero.1 K1).resolve_right hK
    have e2 := (mul_eq_zero.1 K2).resolve_right hK
    rw [e1, e2] at p2
    norm_num at p2
  have D : u * (x + z) + v * (y + w) = u ^ 2 + v ^ 2 := by
    linear_combination (hb1 + hd1 - hb2 - hd2) / 2
  have G : (u ^ 2 + v ^ 2) * ((x + z) ^ 2 + (y + w) ^ 2) = (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) := by
    linear_combination (u * (x + z) + v * (y + w) + (u ^ 2 + v ^ 2)) * D +
      (u * (y + w) - v * (x + z)) * K
  have G' := mul_left_cancel₀ p1.ne' G
  nlinarith

/-- **No rhombus has both diagonals at most its side** (source, Lemma 11 p. 14:10). -/
theorem no_rhombus {a b c d : P} {s : ℝ} (hab : dist a b = s) (hbc : dist b c = s)
    (hcd : dist c d = s) (hda : dist d a = s) (hac : dist a c ≤ s) (hbd : dist b d ≤ s)
    (h1 : a ≠ c) (h2 : b ≠ d) : False := by
  have pac := pow_pos (dist_pos.2 h1) 2
  have pbd := pow_pos (dist_pos.2 h2) 2
  have qac := pow_le_pow_left₀ dist_nonneg hac 2
  have qbd := pow_le_pow_left₀ dist_nonneg hbd 2
  have qab := congrArg (· ^ 2) hab
  have qbc := congrArg (· ^ 2) hbc
  have qcd := congrArg (· ^ 2) hcd
  have qda := congrArg (· ^ 2) hda
  simp only [dist_sq] at pac pbd qac qbd qab qbc qcd qda
  exact no_rhombus_real (x := b 0 - a 0) (y := b 1 - a 1) (u := c 0 - a 0) (v := c 1 - a 1)
    (z := d 0 - a 0) (w := d 1 - a 1) (r := s ^ 2) (by linear_combination qab)
    (by linear_combination qbc) (by linear_combination qcd) (by linear_combination qda)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- `x` and `y` are strictly farther apart than every other pair of `x, y, u, v`. -/
def Longest (x y u v : P) : Prop :=
  dist x u < dist x y ∧ dist x v < dist x y ∧ dist y u < dist x y ∧ dist y v < dist x y ∧
    dist u v < dist x y

theorem swap12 (a b c : P) : ({a, b, c} : Finset P) = {b, a, c} := Finset.insert_comm a b {c}

theorem rot3 (a b c : P) : ({a, b, c} : Finset P) = {b, c, a} := by
  rw [swap12, Finset.pair_comm a c]

theorem dist_mid_le (x a b : P) :
    dist x (_root_.midpoint ℝ a b) ≤ (dist x a + dist x b) / 2 := by
  have h := dist_midpoint_midpoint_le x x a b
  rwa [_root_.midpoint_self] at h

/-- The case of three or four longest lines: `|pq| = |rs| = |pr|` are longest. -/
theorem four_core {p q r s : P} {D : ℝ} (n1 : p ≠ q) (n2 : p ≠ r) (n3 : p ≠ s) (n4 : q ≠ r)
    (n5 : q ≠ s) (_n6 : r ≠ s) (d1 : dist p q = D) (d2 : dist r s = D) (d3 : dist p r = D)
    (ps : dist p s ≤ D) (qr : dist q r ≤ D) (qs : dist q s ≤ D) :
    point {p, r, s} = point {q, r, s} ∨ point {p, q, r} = point {p, q, s} ∨
      Longest (point {p, r, s}) (point {p, q, r}) (point {q, r, s}) (point {p, q, s}) := by
  have c1 := dist_comm p q
  have c2 := dist_comm r s
  have c3 := dist_comm p r
  have c4 := dist_comm p s
  have c5 := dist_comm q r
  have c6 := dist_comm q s
  have hD : 0 < D := d1 ▸ dist_pos.2 n1
  have qs' : dist q s < D := by
    refine lt_of_le_of_ne qs fun e => ?_
    exact no_rhombus (a := p) (b := q) (c := s) (d := r) d1 e (by rw [← c2]; exact d2)
      (by rw [← c3]; exact d3) ps qr n3 n4
  by_cases e1 : dist p s = D
  · have qr' : dist q r < D := by
      refine lt_of_le_of_ne qr fun e => ?_
      exact no_rhombus (a := p) (b := q) (c := r) (d := s) d1 e d2
        (by rw [← c4]; exact e1) d3.le qs n2 n5
    right; left
    rw [point_apex n4 (by linarith) (by linarith), point_apex n5 (by linarith) (by linarith)]
  · have ps' : dist p s < D := lt_of_le_of_ne ps e1
    have hp : point {p, r, s} = r := by
      rw [swap12]
      exact point_apex n3 (by linarith) (by linarith)
    by_cases e2 : dist q r = D
    · left
      rw [hp, swap12 q r s]
      exact (point_apex n5 (by linarith) (by linarith)).symm
    · have qr' : dist q r < D := lt_of_le_of_ne qr e2
      right; right
      have hr : point {p, q, r} = p := point_apex n4 (by linarith) (by linarith)
      have hq : point {q, r, s} = _root_.midpoint ℝ r s := by
        rw [rot3]
        exact point_mid (by linarith) (by linarith)
      have hs : point {p, q, s} = _root_.midpoint ℝ p q := point_mid (by linarith) (by linarith)
      rw [hp, hr, hq, hs]
      have z1 := dist_self r
      have z2 := dist_self p
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have := dist_mid_le r r s
        linarith
      · have := dist_mid_le r p q
        linarith
      · have := dist_mid_le p r s
        linarith
      · have := dist_mid_le p p q
        linarith
      · have := dist_midpoint_midpoint_le r s p q
        linarith

/-- **Two swapped pairs.** `|pq|` and `|rs|` are at least the four other distances; `p` misses `q`,
`q` misses `p`, `r` misses `s` and `s` misses `r`. Then two of the four destinations are equal, or
one pair of them is strictly farther apart than the others. -/
theorem four_main {p q r s : P} (n1 : p ≠ q) (n2 : p ≠ r) (n3 : p ≠ s) (n4 : q ≠ r)
    (n5 : q ≠ s) (n6 : r ≠ s) (a1 : dist p r ≤ dist p q) (a2 : dist p s ≤ dist p q)
    (a3 : dist q r ≤ dist p q) (a4 : dist q s ≤ dist p q) (b1 : dist p r ≤ dist r s)
    (b2 : dist p s ≤ dist r s) (b3 : dist q r ≤ dist r s) (b4 : dist q s ≤ dist r s) :
    point {p, r, s} = point {q, r, s} ∨ point {p, q, r} = point {p, q, s} ∨
      Longest (point {p, r, s}) (point {p, q, r}) (point {q, r, s}) (point {p, q, s}) ∨
      Longest (point {q, r, s}) (point {p, q, r}) (point {p, r, s}) (point {p, q, s}) ∨
      Longest (point {p, r, s}) (point {p, q, s}) (point {q, r, s}) (point {p, q, r}) ∨
      Longest (point {q, r, s}) (point {p, q, s}) (point {p, r, s}) (point {p, q, r}) := by
  have c1 := dist_comm p q
  have c2 := dist_comm r s
  have c3 := dist_comm p r
  have c4 := dist_comm p s
  have c5 := dist_comm q r
  have c6 := dist_comm q s
  by_cases A : dist p r < dist r s ∧ dist p s < dist r s ∧ dist q r < dist r s ∧
      dist q s < dist r s
  · obtain ⟨A1, A2, A3, A4⟩ := A
    left
    rw [rot3 p r s, rot3 q r s, point_mid (by linarith) (by linarith),
      point_mid (by linarith) (by linarith)]
  by_cases B : dist p r < dist p q ∧ dist p s < dist p q ∧ dist q r < dist p q ∧
      dist q s < dist p q
  · obtain ⟨B1, B2, B3, B4⟩ := B
    right; left
    rw [point_mid B1 B3, point_mid B2 B4]
  have le1 : dist r s ≤ dist p q := by
    by_contra h
    rw [not_le] at h
    exact A ⟨by linarith, by linarith, by linarith, by linarith⟩
  have le2 : dist p q ≤ dist r s := by
    by_contra h
    rw [not_le] at h
    exact B ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hD : dist p q = dist r s := le_antisymm le2 le1
  have hside : dist p r = dist r s ∨ dist q r = dist r s ∨ dist p s = dist r s ∨
      dist q s = dist r s := by
    by_contra h
    simp only [not_or] at h
    exact A ⟨lt_of_le_of_ne b1 h.1, lt_of_le_of_ne b2 h.2.2.1, lt_of_le_of_ne b3 h.2.1,
      lt_of_le_of_ne b4 h.2.2.2⟩
  have w1 := swap12 q p r
  have w2 := swap12 q p s
  have w3 : ({p, s, r} : Finset P) = {p, r, s} := by rw [Finset.pair_comm s r]
  have w4 : ({q, s, r} : Finset P) = {q, r, s} := by rw [Finset.pair_comm s r]
  rcases hside with h | h | h | h
  · rcases four_core n1 n2 n3 n4 n5 n6 hD rfl h b2 b3 b4 with k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr (Or.inl k))
  · have k := four_core n1.symm n4 n5 n2 n3 n6 (c1.symm.trans hD) rfl h b4 b1 b2
    rw [w1, w2] at k
    rcases k with k | k | k
    · exact Or.inl k.symm
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
  · have k := four_core n1 n3 n2 n5 n4 n6.symm hD c2.symm h b1 b4 b3
    rw [w3, w4] at k
    rcases k with k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k))))
  · have k := four_core n1.symm n5 n4 n3 n2 n6.symm (c1.symm.trans hD) c2.symm h b3 b2 b1
    rw [w1, w2, w3, w4] at k
    rcases k with k | k | k
    · exact Or.inl k.symm
    · exact Or.inr (Or.inl k.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))

/-! ## The program and one round of it -/

/-- The points of an observation, the own one (the local origin) included. -/
def seenPts (o : Obs) : Finset P := insert 0 (o.seen.image Prod.fst)

/-- **The program** (structure of Algorithms 1 and 2 of [Kim2023Gathering], pp. 14:6 and 14:8; the
rule for triangles is ours, see the module docstring). -/
def prog : Program := fun o =>
  if ∀ x ∈ o.seen, x.2 = o.accompanied then point (seenPts o)
  else if h : o.accompanied = false ∧ ∃ p, (p, true) ∈ o.seen then Classical.choose h.2 else 0

variable {n : ℕ}

/-- Another robot shares the point of robot `i` (the source's *accompanied*). -/
def Acc (c : DefectedView.Config n) (i : Fin n) : Prop := ∃ j, j ≠ i ∧ c j = c i

theorem toLocal_own {F : Frame} {p : P} (h : F.origin = p) : F.toLocal p = 0 := by
  rw [← h, ← toGlobal_zero F, F.toLocal_toGlobal]

theorem seenPts_observe {F : Frame} {c : DefectedView.Config n} {i : Fin n} (hF : F.origin = c i)
    (S : Finset (Fin n)) :
    seenPts (observe F c i S) = (insert (c i) (S.image c)).image F.toLocal := by
  rw [seenPts, observe_seen_fst, Finset.image_insert, toLocal_own hF, Finset.image_image]
  rfl

theorem mem_seen {F : Frame} {c : DefectedView.Config n} {i : Fin n} {S : Finset (Fin n)}
    {x : P × Bool} : x ∈ (observe F c i S).seen ↔
      ∃ j ∈ S, (F.toLocal (c j), decide (1 < (S.filter (fun l => c l = c j)).card)) = x :=
  Finset.mem_image

/-- All marks agree with the own one: the robot goes to `point` of what it sees. -/
theorem dest_same {F : Frame} {c : DefectedView.Config n} {i : Fin n} {S : Finset (Fin n)}
    (hF : F.origin = c i)
    (h : ∀ j ∈ S, (1 < (S.filter (fun l => c l = c j)).card ↔ Acc c i)) :
    F.toGlobal (prog (observe F c i S)) = point (insert (c i) (S.image c)) := by
  have hc : ∀ x ∈ (observe F c i S).seen, x.2 = (observe F c i S).accompanied := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_seen.1 hx
    show decide _ = decide _
    exact decide_eq_decide.2 (h j hj)
  unfold prog
  rw [ite_eq_left hc, seenPts_observe hF, point_frame F (Finset.insert_nonempty _ _)]

/-- An accompanied robot that sees a single robot stays. -/
theorem dest_stay {F : Frame} {c : DefectedView.Config n} {i : Fin n} {S : Finset (Fin n)}
    (hF : F.origin = c i) (hi : Acc c i) {j : Fin n} (hj : j ∈ S)
    (h : ¬ 1 < (S.filter (fun l => c l = c j)).card) :
    F.toGlobal (prog (observe F c i S)) = c i := by
  have ha : (observe F c i S).accompanied = true := observe_accompanied_true hi
  have hc : ¬ ∀ x ∈ (observe F c i S).seen, x.2 = (observe F c i S).accompanied := by
    intro hh
    have := hh _ (mem_seen.2 ⟨j, hj, rfl⟩)
    rw [ha] at this
    exact h (of_decide_eq_true this)
  unfold prog
  rw [ite_eq_right hc, dite_eq_right (by rw [ha]; simp), toGlobal_zero, hF]

/-- A single robot that sees a multiple point goes to such a point. -/
theorem dest_join {F : Frame} {c : DefectedView.Config n} {i : Fin n} {S : Finset (Fin n)}
    (hi : ¬ Acc c i) {j : Fin n} (hj : j ∈ S)
    (h : 1 < (S.filter (fun l => c l = c j)).card) :
    ∃ k ∈ S, 1 < (S.filter (fun l => c l = c k)).card ∧
      F.toGlobal (prog (observe F c i S)) = c k := by
  have ha : (observe F c i S).accompanied = false := observe_accompanied_false hi
  have hex : ∃ p, (p, true) ∈ (observe F c i S).seen :=
    ⟨F.toLocal (c j), mem_seen.2 ⟨j, hj, by rw [decide_eq_true h]⟩⟩
  have hc : ¬ ∀ x ∈ (observe F c i S).seen, x.2 = (observe F c i S).accompanied := by
    intro hh
    obtain ⟨p, hp⟩ := hex
    have := hh _ hp
    rw [ha] at this
    exact Bool.noConfusion this
  have hd : (observe F c i S).accompanied = false ∧ ∃ p, (p, true) ∈ (observe F c i S).seen :=
    ⟨ha, hex⟩
  obtain ⟨k, hk, hk2⟩ := mem_seen.1 (Classical.choose_spec hd.2)
  have e1 : F.toLocal (c k) = Classical.choose hd.2 := congrArg Prod.fst hk2
  have e2 := congrArg Prod.snd hk2
  refine ⟨k, hk, of_decide_eq_true e2, ?_⟩
  unfold prog
  rw [ite_eq_right hc, dite_eq_left hd, ← e1]
  exact F.toGlobal_toLocal _

/-- A point marked multiple holds two robots. -/
theorem acc_of_mark {c : DefectedView.Config n} {S : Finset (Fin n)} {j : Fin n}
    (h : 1 < (S.filter (fun l => c l = c j)).card) : Acc c j := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  have ha' := (Finset.mem_filter.1 ha).2
  have hb' := (Finset.mem_filter.1 hb).2
  by_cases e : a = j
  · exact ⟨b, fun e' => hab (e.trans e'.symm), hb'⟩
  · exact ⟨a, e, ha'⟩

theorem mark_of_two {c : DefectedView.Config n} {S : Finset (Fin n)} {j k : Fin n} (hj : j ∈ S)
    (hk : k ∈ S) (hne : k ≠ j) (h : c k = c j) :
    1 < (S.filter (fun l => c l = c j)).card :=
  Finset.one_lt_card.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩, j, Finset.mem_filter.2 ⟨hj, rfl⟩, hne⟩

/-- An accompanied robot sees every robot off its point. -/
theorem round_acc {c c' : DefectedView.Config n} (h : RoundStep (n - 2) prog c c') {i : Fin n}
    (hi : Acc c i) :
    ((∀ j, Acc c j) → c' i = point (Finset.univ.image c)) ∧
      ((∃ j, ¬ Acc c j) → c' i = c i) := by
  obtain ⟨F, S, hF, hS, hn⟩ := h
  have hSi : S i = offRobots c i :=
    accompanied_sees_all (c := c) (i := i) ⟨(hS i).sub, (hS i).card⟩ hi
  have hmem : ∀ j, j ∈ S i ↔ c j ≠ c i := by
    intro j
    rw [hSi]
    simp [offRobots]
  constructor
  · intro hall
    rw [hn i, dest_same (hF i)]
    · congr 1
      ext p
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨j, -, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        by_cases e : c j = c i
        · exact Or.inl e
        · exact Or.inr ⟨j, (hmem j).2 e, rfl⟩
    · intro j hj
      refine iff_of_true ?_ hi
      obtain ⟨k, hk, hkj⟩ := hall j
      exact mark_of_two hj ((hmem k).2 (by rw [hkj]; exact (hmem j).1 hj)) hk hkj
  · rintro ⟨j, hj⟩
    have hji : c j ≠ c i := by
      intro e
      obtain ⟨k, hk, hki⟩ := hi
      by_cases e' : j = i
      · exact hj (e' ▸ ⟨k, hk, hki⟩)
      · exact hj ⟨i, fun e'' => e' e''.symm, e.symm⟩
    rw [hn i]
    exact dest_stay (hF i) hi ((hmem j).2 hji) fun hm => hj (acc_of_mark hm)

/-- **A single robot misses one robot `m`, a farthest one.** It goes to a multiple point, or no two
robots other than `m` share a point and it goes to `point` of their points. -/
theorem round_single (hn2 : 2 ≤ n) {c c' : DefectedView.Config n}
    (h : RoundStep (n - 2) prog c c') {i : Fin n} (hi : ¬ Acc c i) :
    ∃ m, m ≠ i ∧ (∀ j, dist (c i) (c j) ≤ dist (c i) (c m)) ∧
      ((∃ j, j ≠ i ∧ Acc c j ∧ c' i = c j) ∨
        ((∀ j k, j ≠ m → k ≠ m → c j = c k → j = k) ∧
          c' i = point ((Finset.univ.erase m).image c))) := by
  obtain ⟨F, S, hF, hS, hn⟩ := h
  have hcard : (S i).card = n - 2 :=
    single_view_card (c := c) (i := i) ⟨(hS i).sub, (hS i).card⟩ hi
  have hoff : ∀ j, j ∈ offRobots c i ↔ j ≠ i := by
    intro j
    simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e e' => e (by rw [e']), fun e e' => hi ⟨j, e, e'⟩⟩
  have hsub : S i ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨(hoff j).1 ((hS i).sub hj), Finset.mem_univ j⟩
  have hdiff : ((Finset.univ.erase i) \ S i).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hdiff
  have hmem : ∀ j, j ∈ S i ↔ j ≠ i ∧ j ≠ m := by
    intro j
    have e : j ∈ (Finset.univ.erase i) \ S i ↔ j = m := by rw [hm, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at e
    constructor
    · intro hj
      exact ⟨(Finset.mem_erase.1 (hsub hj)).1, fun e' => (e.2 e').2 hj⟩
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (e.1 ⟨h1, h3⟩)
  have hmi : m ≠ i := by
    have : m ∈ (Finset.univ.erase i) \ S i := by rw [hm]; exact Finset.mem_singleton_self m
    exact (Finset.mem_erase.1 (Finset.mem_sdiff.1 this).1).1
  refine ⟨m, hmi, ?_, ?_⟩
  · intro j
    by_cases e1 : j = i
    · rw [e1, dist_self]
      exact dist_nonneg
    by_cases e2 : j = m
    · rw [e2]
    · exact (hS i).closest j ((hmem j).2 ⟨e1, e2⟩) m ((hoff m).2 hmi)
        fun hh => ((hmem m).1 hh).2 rfl
  · by_cases hex : ∃ j ∈ S i, 1 < ((S i).filter (fun l => c l = c j)).card
    · obtain ⟨j, hj, hj2⟩ := hex
      obtain ⟨k, hk, hk2, hk3⟩ := dest_join (F := F i) hi hj hj2
      exact Or.inl ⟨k, ((hmem k).1 hk).1, acc_of_mark hk2, by rw [hn i, hk3]⟩
    · right
      constructor
      · intro j k hj hk hjk
        by_contra hne
        have hji : j ≠ i := by
          rintro rfl
          exact hi ⟨k, fun e => hne e.symm, hjk.symm⟩
        have hki : k ≠ i := by
          rintro rfl
          exact hi ⟨j, hne, hjk⟩
        exact hex ⟨k, (hmem k).2 ⟨hki, hk⟩,
          mark_of_two ((hmem k).2 ⟨hki, hk⟩) ((hmem j).2 ⟨hji, hj⟩) hne hjk⟩
      · rw [hn i, dest_same (hF i)]
        · congr 1
          ext p
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
            and_true, hmem]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨i, fun e => hmi e.symm, rfl⟩
            · exact ⟨j, hj.2, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            by_cases e : j = i
            · exact Or.inl (by rw [e])
            · exact Or.inr ⟨j, ⟨e, hj⟩, rfl⟩
        · intro j hj
          exact iff_of_false (fun hh => hex ⟨j, hj, hh⟩) hi

/-! ## Two rounds once two robots share a point (Lemmas 4 and 5) -/

theorem exists_two_others (hn : 4 ≤ n) (a b : Fin n) :
    ∃ j k : Fin n, j ≠ k ∧ j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b := by
  have h : 1 < ((Finset.univ.erase a).erase b).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase a) (a := b)
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj hk
  exact ⟨j, k, hjk, hj.2, hj.1, hk.2, hk.1⟩

theorem gathered_stays (hn : 2 ≤ n) {c c' : DefectedView.Config n}
    (h : RoundStep (n - 2) prog c c') (hg : Gathered c) : c' = c := by
  have hall : ∀ j, Acc c j := by
    intro j
    by_cases e : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [e]; simp [Fin.ext_iff], hg _ _⟩
    · exact ⟨⟨0, by omega⟩, fun e' => e e'.symm, hg _ _⟩
  funext i
  rw [(round_acc h (hall i)).1 hall]
  have : Finset.univ.image c = {c i} := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ hg j i, fun e => ⟨i, e.symm⟩⟩
  rw [this, point_singleton]

/-- When every robot is accompanied, one round gathers. -/
theorem all_acc_gathers {c c' : DefectedView.Config n} (h : RoundStep (n - 2) prog c c')
    (hall : ∀ j, Acc c j) : Gathered c' := fun i j => by
  rw [(round_acc h (hall i)).1 hall, (round_acc h (hall j)).1 hall]

theorem image_erase {c : DefectedView.Config n} {m : Fin n} (hm : Acc c m) :
    (Finset.univ.erase m).image c = Finset.univ.image c := by
  obtain ⟨k, hk, hkm⟩ := hm
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
  intro p hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
  by_cases e : j = m
  · exact Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, by rw [hkm, e]⟩
  · exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨e, Finset.mem_univ j⟩, rfl⟩

/-- **Lemmas 4 and 5 of [Kim2023Gathering]** (pp. 14:6-14:7): with four robots or more, two of which
share a point, two rounds gather. -/
theorem acc_gathers (hn : 4 ≤ n) {c c1 c2 : DefectedView.Config n}
    (h1 : RoundStep (n - 2) prog c c1) (h2 : RoundStep (n - 2) prog c1 c2) {i0 : Fin n}
    (hi0 : Acc c i0) : Gathered c2 := by
  have hn2 : 2 ≤ n := by omega
  by_cases hall : ∀ j, Acc c j
  · have hg := all_acc_gathers h1 hall
    rw [gathered_stays hn2 h2 hg]
    exact hg
  have hex : ∃ j, ¬ Acc c j := not_forall.1 hall
  have stay : ∀ i, Acc c i → c1 i = c i := fun i hi => (round_acc h1 hi).2 hex
  have acc1 : ∀ i, Acc c i → Acc c1 i := by
    rintro i ⟨j, hj, hji⟩
    exact ⟨j, hj, by rw [stay i ⟨j, hj, hji⟩, stay j ⟨i, hj.symm, hji.symm⟩, hji]⟩
  by_cases hall1 : ∀ j, Acc c1 j
  · exact all_acc_gathers h2 hall1
  obtain ⟨s, hs1⟩ := not_forall.1 hall1
  have hs : ¬ Acc c s := fun h => hs1 (acc1 s h)
  obtain ⟨m, -, -, hcase⟩ := round_single hn2 h1 hs
  rcases hcase with ⟨j, hj, hjA, hjs⟩ | ⟨hinj, hdest⟩
  · exact absurd ⟨j, hj, by rw [stay j hjA, hjs]⟩ hs1
  -- the accompanied robots of `c` are `m` and one partner
  have hAm : ∀ m', (∀ j k, j ≠ m' → k ≠ m' → c j = c k → j = k) → Acc c m' := by
    intro m' hm'
    obtain ⟨j0, hj0, hji⟩ := hi0
    by_cases e1 : i0 = m'
    · exact e1 ▸ ⟨j0, hj0, hji⟩
    by_cases e2 : j0 = m'
    · exact e2 ▸ ⟨i0, hj0.symm, hji.symm⟩
    · exact absurd (hm' j0 i0 e2 e1 hji) hj0
  have hmA := hAm m hinj
  have hsame : ∀ j, Acc c j → c j = c m := by
    rintro j ⟨k, hk, hkj⟩
    by_cases e1 : j = m
    · rw [e1]
    by_cases e2 : k = m
    · rw [← hkj, e2]
    · exact absurd (hinj k j e2 e1 hkj) hk
  rw [image_erase hmA] at hdest
  have hrest : ∀ j, j ≠ s → c1 j = c m := by
    intro j hjs
    by_cases hj : Acc c j
    · rw [stay j hj, hsame j hj]
    · obtain ⟨m', -, -, hcase'⟩ := round_single hn2 h1 hj
      rcases hcase' with ⟨k, -, hkA, hk⟩ | ⟨hinj', hdest'⟩
      · rw [hk, hsame k hkA]
      · rw [image_erase (hAm m' hinj')] at hdest'
        exact absurd ⟨j, hjs, by rw [hdest, hdest']⟩ hs1
  have hfin : ∀ j, c2 j = c m := by
    intro j
    by_cases e : j = s
    · subst e
      obtain ⟨m', -, -, hcase'⟩ := round_single hn2 h2 hs1
      rcases hcase' with ⟨k, hk, -, hk2⟩ | ⟨hinj', -⟩
      · rw [hk2, hrest k hk]
      · obtain ⟨a, b, hab, ha1, ha2, hb1, hb2⟩ := exists_two_others hn j m'
        exact absurd (hinj' a b ha2 hb2 (by rw [hrest a ha1, hrest b hb1])) hab
    · obtain ⟨k, -, -, hk1, hk2, -, -⟩ := exists_two_others hn s j
      have hA : Acc c1 j := ⟨k, hk2, by rw [hrest k hk1, hrest j e]⟩
      rw [(round_acc h2 hA).2 ⟨s, hs1⟩, hrest j e]
  intro i j
  rw [hfin i, hfin j]

/-! ## All robots are single -/

/-- A round from distinct points: robot `i` misses a farthest robot `f i` and goes to `point` of the
points of the others. -/
theorem round_injective (hn : 2 ≤ n) {c c' : DefectedView.Config n}
    (h : RoundStep (n - 2) prog c c') (hc : Function.Injective c) :
    ∃ f : Fin n → Fin n, ∀ i, f i ≠ i ∧ (∀ j, dist (c i) (c j) ≤ dist (c i) (c (f i))) ∧
      c' i = point ((Finset.univ.erase (f i)).image c) := by
  have hno : ∀ i, ¬ Acc c i := fun i ⟨j, hj, hji⟩ => hj (hc hji)
  have hi : ∀ i, ∃ m, m ≠ i ∧ (∀ j, dist (c i) (c j) ≤ dist (c i) (c m)) ∧
      c' i = point ((Finset.univ.erase m).image c) := by
    intro i
    obtain ⟨m, h1, h2, h3⟩ := round_single hn h (hno i)
    rcases h3 with ⟨j, -, hj, -⟩ | ⟨-, h3⟩
    · exact absurd hj (hno j)
    · exact ⟨m, h1, h2, h3⟩
  choose f hf using hi
  exact ⟨f, hf⟩

/-- **Lemma 6 of [Kim2023Gathering]** (p. 14:7) for the distance view: with five robots or more, all
single, two robots meet in one round. -/
theorem five_meet (hn : 5 ≤ n) {c c' : DefectedView.Config n} (h : RoundStep (n - 2) prog c c')
    (hc : Function.Injective c) : ∃ i, Acc c' i := by
  obtain ⟨f, hf⟩ := round_injective (by omega) h hc
  by_cases hinj : Function.Injective f
  · have hne : (Finset.univ.image c).Nonempty := ⟨c ⟨0, by omega⟩, by simp⟩
    obtain ⟨T, hTS, hT3, hTn, hTr⟩ := exists_support hne
    set bad : Finset (Fin n) := Finset.univ.filter (fun k => c k ∈ T) with hbad
    have hb3 : bad.card ≤ 3 := by
      refine le_trans (Finset.card_le_card_of_injOn c ?_ hc.injOn) hT3
      intro k hk
      exact (Finset.mem_filter.1 hk).2
    set miss : Finset (Fin n) := Finset.univ.filter (fun i => f i ∈ bad) with hmiss
    have hm3 : miss.card ≤ 3 := by
      refine le_trans (Finset.card_le_card_of_injOn f ?_ hinj.injOn) hb3
      intro k hk
      exact (Finset.mem_filter.1 hk).2
    have hgood : 1 < missᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have key : ∀ i ∈ missᶜ, c' i = center (Finset.univ.image c) := by
      intro i hi
      have hfi : f i ∉ bad := fun hh =>
        (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hh⟩)
      rw [(hf i).2.2, point_card, center_between hTn _ _ hTr]
      · intro t ht
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hTS ht)
        refine Finset.mem_image.2 ⟨k, Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩, rfl⟩
        rintro rfl
        exact hfi (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
      · exact Finset.image_subset_image (Finset.erase_subset _ _)
      · rw [Finset.card_image_of_injective _ hc, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hgood
    exact ⟨j, i, hij, by rw [key i hi, key j hj]⟩
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact ⟨j, i, hne, by rw [(hf i).2.2, (hf j).2.2, hij]⟩

/-! ### Four robots -/

/-- Four robots, all different. -/
def Four (a b x y : Fin 4) : Prop := a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y

theorem four_cover : ∀ a b x y : Fin 4,
    (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) → ∀ z, z = a ∨ z = b ∨ z = x ∨ z = y := by
  decide

theorem four_erase {a b x y : Fin 4} (h : Four a b x y) (c : DefectedView.Config 4) :
    (Finset.univ.erase a).image c = {c b, c x, c y} ∧
    (Finset.univ.erase b).image c = {c a, c x, c y} ∧
    (Finset.univ.erase x).image c = {c a, c b, c y} ∧
    (Finset.univ.erase y).image c = {c a, c b, c x} := by
  have hcov := four_cover a b x y h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ u v w z : Fin 4, v ≠ u → w ≠ u → z ≠ u →
      (∀ t, t = u ∨ t = v ∨ t = w ∨ t = z) →
      (Finset.univ.erase u).image c = {c v, c w, c z} := by
    intro u v w z e1 e2 e3 hc
    have : Finset.univ.erase u = {v, w, z} := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ht
        exact (hc t).resolve_left ht
      · rintro (rfl | rfl | rfl) <;> assumption
    rw [this, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  refine ⟨key a b x y h1.symm h2.symm h3.symm hcov, key b a x y h1 h4.symm h5.symm ?_,
    key x a b y h2 h4 h6.symm ?_, key y a b x h3 h5 h6 ?_⟩ <;>
  · intro t
    have := hcov t
    tauto

/-- A map of four robots without fixed points and collisions is two swaps or a cycle. -/
theorem four_perm : ∀ f0 f1 f2 f3 : Fin 4,
    f0 ≠ 0 → f1 ≠ 1 → f2 ≠ 2 → f3 ≠ 3 →
    f0 ≠ f1 → f0 ≠ f2 → f0 ≠ f3 → f1 ≠ f2 → f1 ≠ f3 → f2 ≠ f3 →
    ∃ b x y : Fin 4, (0 ≠ b ∧ 0 ≠ x ∧ 0 ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
      ((![f0, f1, f2, f3] 0 = b ∧ ![f0, f1, f2, f3] b = 0 ∧ ![f0, f1, f2, f3] x = y ∧
          ![f0, f1, f2, f3] y = x) ∨
        (![f0, f1, f2, f3] 0 = b ∧ ![f0, f1, f2, f3] b = x ∧ ![f0, f1, f2, f3] x = y ∧
          ![f0, f1, f2, f3] y = 0)) := by
  decide

theorem four_labels (f : Fin 4 → Fin 4) (h1 : ∀ i, f i ≠ i) (h2 : Function.Injective f) :
    ∃ a b x y, Four a b x y ∧ ((f a = b ∧ f b = a ∧ f x = y ∧ f y = x) ∨
      (f a = b ∧ f b = x ∧ f x = y ∧ f y = a)) := by
  have hf : ![f 0, f 1, f 2, f 3] = f := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨b, x, y, hF, h⟩ := four_perm (f 0) (f 1) (f 2) (f 3) (h1 0) (h1 1) (h1 2) (h1 3)
    (h2.ne (by decide)) (h2.ne (by decide)) (h2.ne (by decide)) (h2.ne (by decide))
    (h2.ne (by decide)) (h2.ne (by decide))
  rw [hf] at h
  exact ⟨0, b, x, y, hF, h⟩

/-- **Four single robots** (Lemmas 10 to 16 of the source, for our triangle rule): two robots meet,
or one pair is then strictly farther apart than the others. -/
theorem four_step {c c' : DefectedView.Config 4} (h : RoundStep (4 - 2) prog c c')
    (hc : Function.Injective c) :
    (∃ i, Acc c' i) ∨ ∃ a b x y, Four a b x y ∧ Longest (c' a) (c' b) (c' x) (c' y) := by
  obtain ⟨f, hf⟩ := round_injective (n := 4) (by norm_num) h hc
  by_cases hinj : Function.Injective f
  · obtain ⟨a, b, x, y, hF, hcase⟩ := four_labels f (fun i => (hf i).1) hinj
    have hF' := hF
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hF'
    have da := (hf a).2.1
    have db := (hf b).2.1
    have dx := (hf x).2.1
    have dy := (hf y).2.1
    have ea := (hf a).2.2
    have eb := (hf b).2.2
    have ex := (hf x).2.2
    have ey := (hf y).2.2
    have c1 := dist_comm (c a) (c b)
    have c2 := dist_comm (c x) (c y)
    have c3 := dist_comm (c a) (c x)
    have c4 := dist_comm (c a) (c y)
    have c5 := dist_comm (c b) (c x)
    have c6 := dist_comm (c b) (c y)
    rcases hcase with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · rw [g1] at da ea
      rw [g2] at db eb
      rw [g3] at dx ex
      rw [g4] at dy ey
      obtain ⟨s1, s2, s3, s4⟩ := four_erase hF c
      rw [s2] at ea
      rw [s1] at eb
      rw [s4] at ex
      rw [s3] at ey
      have hm := four_main (hc.ne n1) (hc.ne n2) (hc.ne n3) (hc.ne n4) (hc.ne n5) (hc.ne n6)
        (da x) (da y) (by linarith [db x]) (by linarith [db y]) (by linarith [dx a])
        (by linarith [dy a]) (by linarith [dx b]) (by linarith [dy b])
      rw [← ea, ← eb, ← ex, ← ey] at hm
      rcases hm with k | k | k | k | k | k
      · exact Or.inl ⟨b, a, n1, k⟩
      · exact Or.inl ⟨y, x, n6, k⟩
      · exact Or.inr ⟨a, x, b, y, ⟨n2, n1, n3, n4.symm, n6, n5⟩, k⟩
      · exact Or.inr ⟨b, x, a, y, ⟨n4, n1.symm, n5, n2.symm, n6, n3⟩, k⟩
      · exact Or.inr ⟨a, y, b, x, ⟨n3, n1, n2, n5.symm, n6.symm, n4⟩, k⟩
      · exact Or.inr ⟨b, y, a, x, ⟨n5, n1.symm, n4, n3.symm, n6.symm, n2⟩, k⟩
    · rw [g1] at da
      rw [g2] at db
      rw [g3] at dx
      rw [g4] at dy
      have k1 := da y
      have k2 := db a
      have k3 := dx b
      have k4 := dy x
      exact (no_rhombus (a := c a) (b := c b) (c := c x) (d := c y) (s := dist (c a) (c b)) rfl
        (by linarith) (by linarith) (by linarith) (da x) (by linarith [db y]) (hc.ne n2)
        (hc.ne n5)).elim
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact Or.inl ⟨j, i, hne, by rw [(hf i).2.2, (hf j).2.2, hij]⟩

/-- **One pair strictly farther apart than the others**: two robots meet in the next round (the
argument of Lemma 14 of the source, p. 14:12). -/
theorem far_meet {c c' : DefectedView.Config 4} (h : RoundStep (4 - 2) prog c c')
    (hc : Function.Injective c) {a b x y : Fin 4} (hF : Four a b x y)
    (hL : Longest (c a) (c b) (c x) (c y)) : ∃ i, Acc c' i := by
  obtain ⟨f, hf⟩ := round_injective (n := 4) (by norm_num) h hc
  have meet : ∀ i j, i ≠ j → f i = f j → ∃ i, Acc c' i := fun i j hne hij =>
    ⟨j, i, hne, by rw [(hf i).2.2, (hf j).2.2, hij]⟩
  have hcov := four_cover a b x y hF
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := id hF
  obtain ⟨l1, l2, l3, l4, l5⟩ := hL
  have c1 := dist_comm (c a) (c b)
  have fa : f a = b := by
    have := (hf a).2.1 b
    rcases hcov (f a) with e | e | e | e
    · exact absurd e (hf a).1
    · exact e
    · rw [e] at this
      linarith
    · rw [e] at this
      linarith
  have fb : f b = a := by
    have := (hf b).2.1 a
    rcases hcov (f b) with e | e | e | e
    · exact e
    · exact absurd e (hf b).1
    · rw [e] at this
      linarith
    · rw [e] at this
      linarith
  rcases hcov (f x) with e | e | e | e
  · exact meet x b n4.symm (e.trans fb.symm)
  · exact meet x a n2.symm (e.trans fa.symm)
  · exact absurd e (hf x).1
  rcases hcov (f y) with e' | e' | e' | e'
  · exact meet y b n5.symm (e'.trans fb.symm)
  · exact meet y a n3.symm (e'.trans fa.symm)
  · obtain ⟨-, -, s3, s4⟩ := four_erase hF c
    refine ⟨y, x, n6, ?_⟩
    rw [(hf x).2.2, (hf y).2.2, e, e', s3, s4, point_mid l1 l3, point_mid l2 l4]
  · exact absurd e' (hf y).1

/-! ## The program gathers four robots or more within four rounds -/

theorem acc_of_not_injective {c : DefectedView.Config n} (h : ¬ Function.Injective c) :
    ∃ i, Acc c i := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact ⟨j, i, hne, hij⟩

/-- Within two rounds two robots share a point. -/
theorem acc_within_two (hn : 4 ≤ n) {start : DefectedView.Config n}
    {pos : ℕ → DefectedView.Config n} (h : IsRun (n - 2) prog start pos) :
    ∃ t ≤ 2, ∃ i, Acc (pos t) i := by
  by_cases h0 : Function.Injective (pos 0)
  swap
  · exact ⟨0, by norm_num, acc_of_not_injective h0⟩
  rcases Nat.lt_or_ge 4 n with h5 | h5
  · exact ⟨1, by norm_num, five_meet h5 (h.2 0) h0⟩
  obtain rfl : n = 4 := le_antisymm h5 hn
  rcases four_step (h.2 0) h0 with k | ⟨a, b, x, y, hF, hL⟩
  · exact ⟨1, by norm_num, k⟩
  by_cases h1 : Function.Injective (pos 1)
  · exact ⟨2, le_refl _, far_meet (h.2 1) h1 hF hL⟩
  · exact ⟨1, by norm_num, acc_of_not_injective h1⟩

/-- **The program gathers every team of four robots or more within four rounds**, from every start,
whatever views and frames the adversary chooses. -/
theorem prog_gathersWithin (hn : 4 ≤ n) (start : DefectedView.Config n) :
    GathersWithin (n - 2) prog start 4 := by
  intro pos h
  obtain ⟨t, ht, i, hi⟩ := acc_within_two hn h
  have hg : Gathered (pos (t + 2)) := acc_gathers hn (h.2 t) (h.2 (t + 1)) hi
  have hstay : ∀ d, pos (t + 2 + d) = pos (t + 2) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hs := gathered_stays (by omega) (h.2 (t + 2 + d)) (by rw [ih]; exact hg)
      exact hs.trans ih
  have hall : ∀ u, 4 ≤ u → pos u = pos (t + 2) := by
    intro u hu
    have := hstay (u - (t + 2))
    rwa [Nat.add_sub_cancel' (by omega)] at this
  refine ⟨by rw [hall 4 le_rfl]; exact hg, fun u hu => ?_⟩
  rw [hall u hu, hall 4 le_rfl]

/-! ## The upper rows -/

/-- **Theorem 17 of [Kim2023Gathering]** (p. 14:13) as the survey's row: one program without colours
gathers every four robots in O(1) rounds. -/
theorem obligation_Kim2023Gathering_defected_distance_fsync_0 :
    Claims.gathering.obligation_Kim2023Gathering_defected_distance_fsync_0
      model_defected_distance_fsync model_defected_distance_fsync_assumptions := by
  refine ⟨prog, 0, ⟨(⟨4, fun _ => 0⟩ : DefectedView.World), show 3 ≤ 4 by norm_num,
    show (4 : ℕ) = 4 from rfl⟩, fun _ _ => Nat.zero_le _, trivial, ⟨⟨4, ?_⟩, ?_⟩, ?_⟩
  · rintro w ⟨-, hw⟩
    have hw' : w.n = 4 := hw
    exact (Nat.sInf_le (prog_gathersWithin hw'.ge w.start)).trans (by norm_num)
  · rintro w ⟨-, hw⟩
    have hw' : w.n = 4 := hw
    exact ⟨4, prog_gathersWithin hw'.ge w.start⟩
  · rintro w ⟨-, hw⟩ pos hpos
    have hw' : w.n = 4 := hw
    exact ⟨4, prog_gathersWithin hw'.ge w.start pos hpos⟩

/-- **The survey's time row** (upper half): one program without colours gathers every team of four
robots or more in O(1) rounds (four rounds are enough). -/
theorem obligation_optimal_time_defected_distance_fsync_upper :
    Claims.gathering.obligation_optimal_time_defected_distance_fsync_upper
      model_defected_distance_fsync model_defected_distance_fsync_assumptions := by
  refine ⟨prog, 0, ⟨(⟨4, fun _ => 0⟩ : DefectedView.World), show 3 ≤ 4 by norm_num,
    show (4 : ℕ) ≤ 4 from le_rfl⟩, fun _ _ => Nat.zero_le _, trivial, ⟨⟨4, ?_⟩, ?_⟩, ?_⟩
  · rintro w ⟨-, hw⟩
    have hw' : 4 ≤ w.n := hw
    exact (Nat.sInf_le (prog_gathersWithin hw' w.start)).trans (by norm_num)
  · rintro w ⟨-, hw⟩
    have hw' : 4 ≤ w.n := hw
    exact ⟨4, prog_gathersWithin hw' w.start⟩
  · rintro w ⟨-, hw⟩ pos hpos
    have hw' : 4 ≤ w.n := hw
    exact ⟨4, prog_gathersWithin hw' w.start pos hpos⟩

/-- **The survey's colour row**: no colours are needed by teams of four robots or more. -/
theorem obligation_optimal_colours_defected_distance_fsync :
    Claims.gathering.obligation_optimal_colours_defected_distance_fsync
      model_defected_distance_fsync model_defected_distance_fsync_assumptions := by
  refine ⟨⟨prog, 0, ⟨(⟨4, fun _ => 0⟩ : DefectedView.World), show 3 ≤ 4 by norm_num,
    show (4 : ℕ) ≤ 4 from le_rfl⟩, fun _ _ => Nat.zero_le _, trivial, trivial, ?_⟩,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩
  rintro w ⟨-, hw⟩ pos hpos
  have hw' : 4 ≤ w.n := hw
  exact ⟨4, prog_gathersWithin hw' w.start pos hpos⟩

/-! ## Three robots: Theorem 18 -/

/-- The point of the plane with the coordinates of `z`. -/
def cx (z : ℂ) : P := !₂[z.re, z.im]

theorem cx_inj : Function.Injective cx := fun a b h => by
  have h0 := congrArg (fun p : P => p 0) h
  have h1 := congrArg (fun p : P => p 1) h
  exact Complex.ext (by simpa [cx] using h0) (by simpa [cx] using h1)

theorem dist_cx (a b : ℂ) : dist (cx a) (cx b) = ‖a - b‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp [cx, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring_nf

/-- The frame centred at `o` whose local-to-global map is `v ↦ o + u * v` (`σ = 1`), or
`v ↦ o + u * conj v` (`σ = -1`, a reflected frame). -/
theorem exists_frame (o u : ℂ) (hu : u ≠ 0) (σ : ℝ) (hσ : σ * σ = 1) :
    ∃ F : Frame, F.origin = cx o ∧
      ∀ v : P, F.toGlobal v = cx (o + u * ((v 0 : ℂ) + (σ * v 1 : ℝ) * Complex.I)) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsq : u.re * u.re + u.im * u.im = ‖u‖ * ‖u‖ := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  have h1 : u.re / ‖u‖ * (u.re / ‖u‖) + u.im / ‖u‖ * (u.im / ‖u‖) = 1 := by
    field_simp
    nlinarith [hsq]
  refine ⟨⟨cx o, ‖u‖⁻¹, inv_pos.2 hr,
    !![u.re / ‖u‖, u.im / ‖u‖; -(σ * (u.im / ‖u‖)), σ * (u.re / ‖u‖)], ?_⟩, rfl, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h1 + (u.im / ‖u‖ * (u.im / ‖u‖)) * hσ
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(u.re / ‖u‖ * (u.im / ‖u‖)) * hσ
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(u.re / ‖u‖ * (u.im / ‖u‖)) * hσ
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h1 + (u.re / ‖u‖ * (u.re / ‖u‖)) * hσ
  · intro v
    ext i
    fin_cases i
    · simp [Frame.toGlobal, cx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · simp [Frame.toGlobal, cx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

/-- The third root of unity. -/
def om : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem om_sq : om ^ 2 = -om - 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [om, sq]
    nlinarith
  · simp [om, sq]
    ring

theorem om_cube : om ^ 3 = 1 := by
  linear_combination (om - 1) * om_sq

theorem om_ne_one : om - 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [om] at this
  norm_num at this

theorem om_ne_zero : om ≠ 0 := by
  intro h
  have := om_cube
  rw [h] at this
  norm_num at this

theorem norm_om : ‖om‖ = 1 := by
  have h := congrArg norm om_cube
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

theorem norm_om_two : ‖1 - om ^ 2‖ = ‖1 - om‖ := by
  have h : (1 : ℂ) - om ^ 2 = (1 - om) * -(om ^ 2) := by
    linear_combination (-1 : ℂ) * om_cube
  rw [h, norm_mul, norm_neg, norm_pow, norm_om, one_pow, mul_one]

/-- The three robots at the corners of the equilateral triangle `μ, μω, μω²`. -/
def tri (μ : ℂ) (i : Fin 3) : P := cx (μ * om ^ (i : ℕ))

theorem om_next (i : Fin 3) : om ^ ((i + 1 : Fin 3) : ℕ) = om ^ (i : ℕ) * om := by
  fin_cases i
  · simp
  · simp [sq]
  · show om ^ 0 = om ^ 2 * om
    rw [← pow_succ, om_cube, pow_zero]

theorem om_next2 (i : Fin 3) : om ^ ((i + 2 : Fin 3) : ℕ) = om ^ (i : ℕ) * om ^ 2 := by
  fin_cases i
  · simp
  · show om ^ 0 = om ^ 1 * om ^ 2
    rw [← pow_add, om_cube, pow_zero]
  · show om ^ 1 = om ^ 2 * om ^ 2
    rw [← pow_add]
    linear_combination (-om) * om_cube

theorem fin3_other : ∀ i l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by decide

theorem dist_next (μ : ℂ) (i : Fin 3) :
    dist (tri μ i) (tri μ (i + 1)) = ‖μ * om ^ (i : ℕ)‖ * ‖1 - om‖ := by
  rw [tri, tri, dist_cx, om_next, ← norm_mul]
  congr 1
  ring

theorem dist_next2 (μ : ℂ) (i : Fin 3) :
    dist (tri μ i) (tri μ (i + 2)) = ‖μ * om ^ (i : ℕ)‖ * ‖1 - om‖ := by
  rw [tri, tri, dist_cx, om_next2, ← norm_om_two, ← norm_mul]
  congr 1
  ring

theorem tri_injective {μ : ℂ} (hμ : μ ≠ 0) : Function.Injective (tri μ) := by
  have hpos : ∀ i : Fin 3, 0 < ‖μ * om ^ (i : ℕ)‖ * ‖1 - om‖ := fun i =>
    mul_pos (norm_pos_iff.2 (mul_ne_zero hμ (pow_ne_zero _ om_ne_zero)))
      (norm_pos_iff.2 fun h => om_ne_one (by linear_combination -h))
  intro l i h
  by_contra hne
  rcases fin3_other i l hne with e | e
  · have := dist_next μ i
    rw [← e, h, dist_self] at this
    exact (hpos i).ne this
  · have := dist_next2 μ i
    rw [← e, h, dist_self] at this
    exact (hpos i).ne this

/-- What every robot observes in every round: one single robot at the local point `(1, 0)`. -/
def obs1 : Obs := ⟨false, {(!₂[1, 0], false)}⟩

/-- **One round of the adversary**: every robot sees the next corner at the local point `(1, 0)`, so
all make the same move, and the triangle is turned and scaled by `1 + z (ω - 1)`. -/
theorem tri_step (alg : Program) (σ : ℝ) (hσ : σ * σ = 1) {μ : ℂ} (hμ : μ ≠ 0) :
    RoundStep 1 alg (tri μ)
      (tri (μ * (1 + ((alg obs1 0 : ℂ) + (σ * alg obs1 1 : ℝ) * Complex.I) * (om - 1)))) := by
  have hinj := tri_injective hμ
  have hu : ∀ i : Fin 3, μ * om ^ (i : ℕ) * (om - 1) ≠ 0 := fun i =>
    mul_ne_zero (mul_ne_zero hμ (pow_ne_zero _ om_ne_zero)) om_ne_one
  choose F hF hG using fun i : Fin 3 =>
    exists_frame (μ * om ^ (i : ℕ)) (μ * om ^ (i : ℕ) * (om - 1)) (hu i) σ hσ
  have hne : ∀ i : Fin 3, i + 1 ≠ i := by decide
  have hoff : ∀ i j : Fin 3, j ∈ offRobots (tri μ) i ↔ j ≠ i := by
    intro i j
    simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinj.ne_iff
  refine ⟨F, fun i => {i + 1}, hF, fun i => ⟨?_, ?_, ?_⟩, fun i => ?_⟩
  · intro j hj
    rw [Finset.mem_singleton.1 hj]
    exact (hoff i _).2 (hne i)
  · have : 0 < (offRobots (tri μ) i).card := Finset.card_pos.2 ⟨i + 1, (hoff i _).2 (hne i)⟩
    rw [Finset.card_singleton]
    omega
  · intro j hj l hl hlj
    rw [Finset.mem_singleton.1 hj]
    rcases fin3_other i l ((hoff i l).1 hl) with e | e
    · exact absurd (Finset.mem_singleton.2 e) hlj
    · rw [e, dist_next, dist_next2]
  · have hloc : (F i).toLocal (tri μ (i + 1)) = !₂[1, 0] := by
      have : tri μ (i + 1) = (F i).toGlobal !₂[1, 0] := by
        rw [hG i, tri, om_next]
        congr 1
        simp
        ring
      rw [this, Frame.toLocal_toGlobal]
    have hobs : observe (F i) (tri μ) i {i + 1} = obs1 := by
      have ha : (observe (F i) (tri μ) i {i + 1}).accompanied = false :=
        observe_accompanied_false fun ⟨j, hj, hji⟩ => hj (hinj hji)
      have hs : (observe (F i) (tri μ) i {i + 1}).seen = {(!₂[1, 0], false)} := by
        show Finset.image _ _ = _
        rw [Finset.image_singleton, hloc]
        congr 2
        rw [decide_eq_false_iff_not, not_lt]
        exact Finset.card_filter_le _ _
      have hmk : ∀ o : Obs, o.accompanied = false → o.seen = {(!₂[1, 0], false)} → o = obs1 := by
        rintro ⟨a, s⟩ rfl rfl
        rfl
      exact hmk _ ha hs
    show tri _ i = (F i).toGlobal (alg (observe (F i) (tri μ) i {i + 1}))
    rw [hobs, hG i, tri]
    congr 1
    ring

/-- One of the two chiralities keeps the triangle from shrinking to its centre. -/
theorem exists_chirality (a b : ℝ) : ∃ σ : ℝ, σ * σ = 1 ∧
    1 + ((a : ℂ) + (σ * b : ℝ) * Complex.I) * (om - 1) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := h 1 (by norm_num)
  have h2 := h (-1) (by norm_num)
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp [om] at r1 i1 r2 i2
  have ha : a * √3 = 0 := by linarith
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hs.ne'
  rw [ha0] at r1 r2
  linarith

/-- **Every program fails on three robots** at the corners of an equilateral triangle. -/
theorem three_fail (alg : Program) : ¬ Gathers 1 alg (tri 1) := by
  intro h
  obtain ⟨σ, hσ, hne⟩ := exists_chirality (alg obs1 0) (alg obs1 1)
  set lam : ℂ := 1 + ((alg obs1 0 : ℂ) + (σ * alg obs1 1 : ℝ) * Complex.I) * (om - 1) with hlam
  obtain ⟨T, hT, -⟩ := h (fun t => tri (lam ^ t)) ⟨by simp, fun t => by
    have := tri_step alg σ hσ (pow_ne_zero t hne)
    rw [← hlam, ← pow_succ] at this
    exact this⟩
  have := tri_injective (pow_ne_zero T hne) (hT 0 1)
  exact absurd this (by decide)

/-- **Theorem 18 of [Kim2023Gathering]** (p. 14:14): no program gathers three robots in the
distance-based `(3, 1)`-defected view. -/
theorem obligation_lb_Kim2023Gathering_defected_distance_fsync_0 :
    Claims.gathering.obligation_lb_Kim2023Gathering_defected_distance_fsync_0
      model_defected_distance_fsync model_defected_distance_fsync_assumptions := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact three_fail alg (hall (⟨3, tri 1⟩ : DefectedView.World)
    ⟨⟨show 3 ≤ 3 from le_rfl, show (3 : ℕ) = 3 from rfl⟩, trivial⟩)

/-- **The class of the impossibility is met**: three idle robots that start at one point are
gathered. -/
theorem lb_met : QuestionOnT.Met model_defected_distance_fsync (fun _ => True) (Bound.exact 3) := by
  refine ⟨fun _ => (0 : P), 0, (⟨3, fun _ => 0⟩ : DefectedView.World),
    ⟨show 3 ≤ 3 from le_rfl, show (3 : ℕ) = 3 from rfl⟩, trivial, ?_⟩
  intro pos h
  have hc := isRun_stay (fun _ => rfl) h
  exact ⟨0, fun i j => by rw [hc], fun t _ => by rw [hc, hc]⟩

end

end MobilityMatters.Survey.Gathering.RowsDefectedDistanceFsync
