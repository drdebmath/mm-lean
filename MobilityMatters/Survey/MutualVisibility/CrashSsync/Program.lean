module

public import MobilityMatters.Survey.MutualVisibility.CrashSsyncModel
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Mutual visibility with a beacon, a movement budget and mobility faults: a repaired program

Hub task 7029.  Program for the variant `crash_ssync` over the accepted model `CrashSsyncModel.lean`
(hub task 6908): opaque robots with lights, non-rigid fair SSYNC, a common reference point `P*`, a
movement budget, any number of mobility faults.

**Source.** [Shukla2026BudgetConstrained] Theorem 1, p. 20 (12 colours, O(n) epochs); algorithm
pp. 7-15; Lemmas 3, 10, 11, 14, 20 to 23.  **The program `beaconProg` is ours, not the printed
one.**  The printed rules fail in two ways (G1 and G2 in `CrashSsyncModel.lean`, found by hand;
both reproduced by the simulator of this task).

**The program.**  Four colours 0, 1, 2, 3; the colour is the number of moves made.

| colour | condition | new colour | move |
|---|---|---|---|
| 0 | eligible | 1 | small step towards a point beside `P*` |
| 1, 2 | eligible | 2, 3 | small step towards `P*` |
| 0, 1, 2 | not eligible | unchanged | none |
| 3 | always | 3 | none; terminates |

*Eligible*: no robot in sight has a smaller colour, and none in sight with the same colour is
farther from `P*`.  *Small step*: at most a 64th of the least positive number among the remaining
budget, the distances to `P*` and to the robots in sight, and the clearances of the triangles
formed by the robot with two of these points.  `P*` counts as a point here, also when all robots
are on one line: so a line that misses `P*` never turns into a line through `P*`, which repairs
G1.  There are no phases and no terminal or non-terminal robots, and the robot with the least
colour that is farthest from `P*` is always eligible, which repairs G2.

**Why final sight holds** (`bp_sight`).  Suppose at the end `m` is between `x` and `b`, and `b` is
mobile.  Collinear triples are never created, so the three were always in line.  The line misses
`P*` (`bp_first_off`), and `m` moved in each of the three rounds in which `b` moved
(`bp_side_run`).  After the first such round nobody is between `m` and `b` (`bp_between_rest`), so
in the second and third round both were eligible in sight of each other: they had one distance
from `P*` both times.  But `x` acted before the first of these rounds (`bp_line`), alone among the
three, hence without moving, hence it is immobile; and with `x` at rest a tie cannot survive a
joint radial move (`bp_tie_break`).

| source | Lean name | status |
|---|---|---|
| (ours) the program, instead of pp. 7-15 | `beaconProg` | DEFINITION |
| Lemmas 3 and 11, pp. 10 and 16: non-collinear triples stay so, `P*` included | `bp_keep`, `bp_keep_run` | PROVED for `beaconProg` |
| Lemma 21, p. 19: disjoint paths | `DisjointPathsStmt`, `disjointPaths` | PROVED for `beaconProg` |
| Lemma 23, p. 19: budget | `BudgetStmt`, `budget` | PROVED for `beaconProg` |
| Lemma 22, p. 19: O(n) epochs; here all robots have the last colour after `3k` epochs | `ProgressStmt`, `progress` | PROVED for `beaconProg` |
| termination rule, p. 15; here one epoch later, faulty robots included | `TerminationStmt`, `termination` | PROVED for `beaconProg` |
| Lemma 14, p. 17: a tie is broken | `bp_tie_break` | PROVED in the form used here (the third robot stands still) |
| Lemma 20, p. 18: final sight | `FinalSightStmt`, `finalSight` | PROVED for `beaconProg` |
| Lemma 10, p. 15: at most four moves; here three | `MovesStmt`, `moves` | PROVED for `beaconProg` |
| assembly of the six obligations | `theorem1_of_obligations` | PROVED (hypotheses: `DisjointPathsStmt`, `BudgetStmt`, `ProgressStmt`, `TerminationStmt`, `FinalSightStmt`, `MovesStmt`) |
| Theorem 1, p. 20, as `shuklaTheorem1` | `shukla_theorem1` | PROVED, by our program, at the model with its approved readings; no hypothesis left |
| the printed algorithm, pp. 7-15 | none | NOT STATED |
| rows `obligation_Shukla2026BudgetConstrained_crash_ssync_0`, `obligation_optimal_colours_crash_ssync` | none here | they follow by `cs_row_of_theorem1` and `cs_optimal_of_theorem1`; not booked in this task |

**Stronger than the source**: 4 colours instead of 12, 3 moves instead of 4; the epoch bound is
`3k + 1`.  Whether fewer than four colours suffice is open here (the lower bound of the model is
two).

**Tests** (evidence only, not part of any proof): an exact rational simulator with an adversary that
solves for the stops that keep a triple in line; the numbers are in the notes of hub task 7029.
-/

namespace MobilityMatters.Survey.MutualVisibility.CrashSsync

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

noncomputable section
open Classical

/-! ## Plane geometry: orientation, clearance, small moves -/

/-- Twice the signed area of the triangle `a b c`; it is zero exactly when the points are
collinear. -/
def bpCr (a b c : P) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The inner product of `a - b` and `c - b`. -/
def bpIp (a b c : P) : ℝ := (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)

/-- The perimeter of a triangle. -/
def bpPer (a b c : P) : ℝ := dist a b + dist b c + dist a c

/-- The clearance of a triangle: twice its area over its perimeter.  It is at most half of the least
altitude, which is the quantity of [Shukla2026BudgetConstrained], p. 7. -/
def bpAlt (a b c : P) : ℝ := |bpCr a b c| / bpPer a b c

/-- The squared distance in coordinates. -/
theorem bp_dist_sq (a b : P) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A cross product is at most the product of the lengths. -/
theorem bp_det_le (a b c d : P) :
    |(a 0 - b 0) * (c 1 - d 1) - (a 1 - b 1) * (c 0 - d 0)| ≤ dist a b * dist c d := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg dist_nonneg dist_nonneg)
  rw [mul_pow, bp_dist_sq, bp_dist_sq]
  nlinarith [sq_nonneg ((a 0 - b 0) * (c 0 - d 0) + (a 1 - b 1) * (c 1 - d 1))]

/-- An inner product is at most the product of the lengths. -/
theorem bp_ip_le (a b c d : P) :
    |(a 0 - b 0) * (c 0 - d 0) + (a 1 - b 1) * (c 1 - d 1)| ≤ dist a b * dist c d := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg dist_nonneg dist_nonneg)
  rw [mul_pow, bp_dist_sq, bp_dist_sq]
  nlinarith [sq_nonneg ((a 0 - b 0) * (c 1 - d 1) - (a 1 - b 1) * (c 0 - d 0))]

/-- Swapping two corners changes the sign of the area. -/
theorem bpCr_swap (a b c : P) : bpCr a c b = -bpCr a b c := by simp only [bpCr]; ring
/-- A cyclic change of the corners keeps the area. -/
theorem bpCr_rot (a b c : P) : bpCr b c a = bpCr a b c := by simp only [bpCr]; ring
/-- The clearance is symmetric. -/
theorem bpAlt_swap (a b c : P) : bpAlt a c b = bpAlt a b c := by
  rw [bpAlt, bpAlt, bpCr_swap, abs_neg, bpPer, bpPer, dist_comm c b]; congr 1; ring
/-- The clearance is invariant under a cyclic change. -/
theorem bpAlt_rot (a b c : P) : bpAlt b c a = bpAlt a b c := by
  rw [bpAlt, bpAlt, bpCr_rot, bpPer, bpPer, dist_comm c a, dist_comm b a]; congr 1; ring

/-- The perimeter of a proper triangle is positive. -/
theorem bpPer_pos {a b c : P} (h : bpCr a b c ≠ 0) : 0 < bpPer a b c := by
  have h1 : 0 ≤ dist a b := dist_nonneg
  have h2 : 0 ≤ dist b c := dist_nonneg
  have h3 : 0 ≤ dist a c := dist_nonneg
  rcases h1.eq_or_lt with h0 | h0
  · exact absurd (by rw [dist_eq_zero.1 h0.symm]; simp [bpCr]) h
  · simp only [bpPer]; linarith

/-- The clearance of a proper triangle is positive. -/
theorem bpAlt_pos {a b c : P} (h : bpCr a b c ≠ 0) : 0 < bpAlt a b c :=
  div_pos (abs_pos.2 h) (bpPer_pos h)

/-- Area is clearance times perimeter. -/
theorem bpAlt_mul {a b c : P} (h : bpCr a b c ≠ 0) :
    bpAlt a b c * bpPer a b c = |bpCr a b c| := div_mul_cancel₀ _ (bpPer_pos h).ne'

/-- **Lemmas 3 and 11, one round.**  If the three corners of a proper triangle move by at most a
sixteenth of its clearance, the triangle stays proper. -/
theorem bp_keep {a b c a' b' c' : P} (h : bpCr a b c ≠ 0) (ha : dist a' a ≤ bpAlt a b c / 16)
    (hb : dist b' b ≤ bpAlt a b c / 16) (hc : dist c' c ≤ bpAlt a b c / 16) :
    bpCr a' b' c' ≠ 0 := by
  have hm := bpAlt_mul h
  have hp := bpAlt_pos h
  have hP := bpPer_pos h
  set H := bpAlt a b c
  have hA : 0 ≤ dist a b := dist_nonneg
  have hC : 0 ≤ dist a c := dist_nonneg
  have hB : 0 ≤ dist b c := dist_nonneg
  have hper : dist a b + dist a c ≤ bpPer a b c := by simp only [bpPer]; linarith
  have hcr : |bpCr a b c| ≤ dist a b * dist a c := by
    have := bp_det_le b a c a
    rwa [dist_comm b a, dist_comm c a] at this
  have hHA : H ≤ dist a b := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left (show dist a c ≤ bpPer a b c by linarith) hA,
      mul_lt_mul_of_pos_right hlt hP]
  -- the six error terms
  have e1 := bp_det_le b a c' c
  have e2 := bp_det_le b a a' a
  have e3 := bp_det_le b' b c a
  have e4 := bp_det_le a' a c a
  have e5 := bp_det_le b' b c' c
  have e6 := bp_det_le b' b a' a
  have e7 := bp_det_le a' a c' c
  rw [dist_comm b a] at e1 e2
  rw [dist_comm c a] at e3 e4
  have key : bpCr a' b' c' = bpCr a b c
      + ((b 0 - a 0) * (c' 1 - c 1) - (b 1 - a 1) * (c' 0 - c 0))
      - ((b 0 - a 0) * (a' 1 - a 1) - (b 1 - a 1) * (a' 0 - a 0))
      + ((b' 0 - b 0) * (c 1 - a 1) - (b' 1 - b 1) * (c 0 - a 0))
      - ((a' 0 - a 0) * (c 1 - a 1) - (a' 1 - a 1) * (c 0 - a 0))
      + ((b' 0 - b 0) * (c' 1 - c 1) - (b' 1 - b 1) * (c' 0 - c 0))
      - ((b' 0 - b 0) * (a' 1 - a 1) - (b' 1 - b 1) * (a' 0 - a 0))
      - ((a' 0 - a 0) * (c' 1 - c 1) - (a' 1 - a 1) * (c' 0 - c 0)) := by
    simp only [bpCr]; ring
  have da : 0 ≤ dist a' a := dist_nonneg
  have db : 0 ≤ dist b' b := dist_nonneg
  have dc : 0 ≤ dist c' c := dist_nonneg
  have H16 : 0 ≤ H / 16 := by positivity
  have f1 := abs_le.1 (e1.trans (mul_le_mul_of_nonneg_left hc hA))
  have f2 := abs_le.1 (e2.trans (mul_le_mul_of_nonneg_left ha hA))
  have f3 := abs_le.1 (e3.trans (mul_le_mul_of_nonneg_right hb hC))
  have f4 := abs_le.1 (e4.trans (mul_le_mul_of_nonneg_right ha hC))
  have f5 := abs_le.1 (e5.trans (mul_le_mul hb hc dc H16))
  have f6 := abs_le.1 (e6.trans (mul_le_mul hb ha da H16))
  have f7 := abs_le.1 (e7.trans (mul_le_mul ha hc dc H16))
  have g : H * H ≤ H * bpPer a b c := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have g' : H * (dist a b + dist a c) ≤ H * bpPer a b c := mul_le_mul_of_nonneg_left hper hp.le
  have g0 : 0 < H * bpPer a b c := mul_pos hp hP
  intro h0
  rw [h0] at key
  have r1 : dist a b * (H / 16) + dist a c * (H / 16) = H * (dist a b + dist a c) / 16 := by ring
  have r2 : H / 16 * dist a c = dist a c * (H / 16) := mul_comm _ _
  have r3 : H / 16 * (H / 16) = H * H / 256 := by ring
  rw [r2] at f3 f4
  rw [r3] at f5 f6 f7
  have : |bpCr a b c| ≤ H * bpPer a b c / 2 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2, f5.1, f5.2, f6.1, f6.2, f7.1, f7.2]
  linarith

/-- The clearance seen by a robot: replacing two corners by nearer points on the same rays at most
doubles the clearance (proof of Lemma 3, p. 11). -/
theorem bpAlt_hat {p x y x' y' : P} {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hx : x' - p = α • (x - p)) (hy : y' - p = β • (y - p)) (h : bpCr p x y ≠ 0) :
    bpCr p x' y' ≠ 0 ∧ bpAlt p x' y' ≤ 2 * bpAlt p x y := by
  have c0 : ∀ i, x' i - p i = α * (x i - p i) := fun i => by
    simpa using congrArg (fun q : P => q i) hx
  have c1 : ∀ i, y' i - p i = β * (y i - p i) := fun i => by
    simpa using congrArg (fun q : P => q i) hy
  have hc : bpCr p x' y' = α * β * bpCr p x y := by
    simp only [bpCr, c0, c1]; ring
  have hc0 : bpCr p x' y' ≠ 0 := by rw [hc]; exact mul_ne_zero (mul_pos hα hβ).ne' h
  refine ⟨hc0, ?_⟩
  have dx : dist p x' = α * dist p x := by
    rw [dist_comm, dist_eq_norm, hx, norm_smul, Real.norm_of_nonneg hα.le, dist_comm p x,
      dist_eq_norm]
  have dy : dist p y' = β * dist p y := by
    rw [dist_comm, dist_eq_norm, hy, norm_smul, Real.norm_of_nonneg hβ.le, dist_comm p y,
      dist_eq_norm]
  have hP := bpPer_pos h
  have hP' := bpPer_pos hc0
  rw [bpAlt, bpAlt, ← mul_div_assoc, div_le_div_iff₀ hP' hP, hc, abs_mul,
    abs_of_pos (mul_pos hα hβ)]
  have hX : 0 ≤ dist p x := dist_nonneg
  have hY : 0 ≤ dist p y := dist_nonneg
  have t1 : bpPer p x y ≤ 2 * (dist p x + dist p y) := by
    have := dist_triangle x p y
    rw [dist_comm x p] at this
    simp only [bpPer]; linarith
  have t2 : α * dist p x + β * dist p y ≤ bpPer p x' y' := by
    have : 0 ≤ dist x' y' := dist_nonneg
    simp only [bpPer, dx, dy]; linarith
  have s1 : α * β * dist p x ≤ α * dist p x := by
    have := mul_le_mul_of_nonneg_left hβ1 (mul_nonneg hα.le hX); nlinarith
  have s2 : α * β * dist p y ≤ β * dist p y := by
    have := mul_le_mul_of_nonneg_left hα1 (mul_nonneg hβ.le hY); nlinarith
  have s3 : α * β * bpPer p x y ≤ 2 * bpPer p x' y' := by
    have := mul_le_mul_of_nonneg_left t1 (mul_pos hα hβ).le
    nlinarith
  have := mul_le_mul_of_nonneg_left s3 (abs_nonneg (bpCr p x y))
  nlinarith

/-- A point is strictly between two others iff the three are collinear and the angle is flat. -/
theorem bp_sbtw_iff (x y z : P) : Sbtw ℝ x y z ↔ bpCr x y z = 0 ∧ bpIp x y z < 0 := by
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  constructor
  · rintro ⟨⟨s, ⟨h0, h1⟩, rfl⟩, hne⟩
    have hd : 0 < (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 := by
      rw [← bp_dist_sq]; exact pow_pos (dist_pos.2 hne.symm) 2
    have e : ∀ i, (AffineMap.lineMap x z s : P) i = s * (z i - x i) + x i := fun i => by
      simp [AffineMap.lineMap_apply]
    refine ⟨by simp only [bpCr, e]; ring, ?_⟩
    have : bpIp x (AffineMap.lineMap x z s) z =
        -(s * (1 - s) * ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2)) := by
      simp only [bpIp, e]; ring
    rw [this]
    have := mul_pos (mul_pos h0 (sub_pos.2 h1)) hd
    linarith
  · rintro ⟨hc, hi⟩
    simp only [bpCr, bpIp] at hc hi
    have hD : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
        - ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1)) := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hu : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rcases (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1))).eq_or_lt with h | h
      · exfalso
        have a0 : x 0 - y 0 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
        have a1 : x 1 - y 1 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
        rw [a0, a1] at hi; simp at hi
      · exact h
    refine ⟨⟨((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
        - ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1))), ⟨div_pos hu hD, ?_⟩, ?_⟩, ?_⟩
    · rw [div_lt_one hD]; linarith
    · ext i
      have e : ∀ s : ℝ, (AffineMap.lineMap x z s : P) i = s * (z i - x i) + x i := fun s => by
        simp [AffineMap.lineMap_apply]
      rw [e, div_mul_eq_mul_div, div_add' _ _ _ hD.ne', div_eq_iff hD.ne']
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; linear_combination (x 1 - y 1) * hc
      · simp only [Fin.mk_one, Fin.isValue]; linear_combination (-(x 0 - y 0)) * hc
    · rintro rfl
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Small moves do not change the order of three collinear points. -/
theorem bp_order {x y z x' y' z' : P} (hc : bpCr x y z = 0) (hxy : x ≠ y) (hzy : z ≠ y)
    (hx : dist x' x ≤ dist x y / 64) (hy : dist y' y ≤ dist x y / 64)
    (hy2 : dist y' y ≤ dist z y / 64) (hz : dist z' z ≤ dist z y / 64) :
    bpIp x y z < 0 ↔ bpIp x' y' z' < 0 := by
  have X : 0 < dist x y := dist_pos.2 hxy
  have Z : 0 < dist z y := dist_pos.2 hzy
  set dX := dist x y
  set dZ := dist z y
  have hsq : bpIp x y z ^ 2 = (dX * dZ) ^ 2 := by
    rw [mul_pow, bp_dist_sq, bp_dist_sq]
    simp only [bpCr] at hc
    simp only [bpIp]
    have : (x 0 - y 0) * (z 1 - y 1) - (x 1 - y 1) * (z 0 - y 0) = 0 := by linear_combination -hc
    linear_combination (-((x 0 - y 0) * (z 1 - y 1) - (x 1 - y 1) * (z 0 - y 0))) * this
  have e1 := bp_ip_le x' x z y
  have e2 := bp_ip_le y' y z y
  have e3 := bp_ip_le x y z' z
  have e4 := bp_ip_le x y y' y
  have e5 := bp_ip_le x' x z' z
  have e6 := bp_ip_le x' x y' y
  have e7 := bp_ip_le y' y z' z
  have e8 := bp_ip_le y' y y' y
  have key : bpIp x' y' z' = bpIp x y z
      + ((x' 0 - x 0) * (z 0 - y 0) + (x' 1 - x 1) * (z 1 - y 1))
      - ((y' 0 - y 0) * (z 0 - y 0) + (y' 1 - y 1) * (z 1 - y 1))
      + ((x 0 - y 0) * (z' 0 - z 0) + (x 1 - y 1) * (z' 1 - z 1))
      - ((x 0 - y 0) * (y' 0 - y 0) + (x 1 - y 1) * (y' 1 - y 1))
      + ((x' 0 - x 0) * (z' 0 - z 0) + (x' 1 - x 1) * (z' 1 - z 1))
      - ((x' 0 - x 0) * (y' 0 - y 0) + (x' 1 - x 1) * (y' 1 - y 1))
      - ((y' 0 - y 0) * (z' 0 - z 0) + (y' 1 - y 1) * (z' 1 - z 1))
      + ((y' 0 - y 0) * (y' 0 - y 0) + (y' 1 - y 1) * (y' 1 - y 1)) := by
    simp only [bpIp]; ring
  have da : 0 ≤ dist x' x := dist_nonneg
  have db : 0 ≤ dist y' y := dist_nonneg
  have dc : 0 ≤ dist z' z := dist_nonneg
  have X6 : 0 ≤ dX / 64 := by positivity
  have f1 := abs_le.1 (e1.trans (mul_le_mul_of_nonneg_right hx Z.le))
  have f2 := abs_le.1 (e2.trans (mul_le_mul_of_nonneg_right hy Z.le))
  have f3 := abs_le.1 (e3.trans (mul_le_mul_of_nonneg_left hz X.le))
  have f4 := abs_le.1 (e4.trans (mul_le_mul_of_nonneg_left hy2 X.le))
  have f5 := abs_le.1 (e5.trans (mul_le_mul hx hz dc X6))
  have f6 := abs_le.1 (e6.trans (mul_le_mul hx hy2 db X6))
  have f7 := abs_le.1 (e7.trans (mul_le_mul hy hz dc X6))
  have f8 := abs_le.1 (e8.trans (mul_le_mul hy hy2 db X6))
  have hp : 0 < dX * dZ := mul_pos X Z
  have r1 : dX / 64 * dZ = dX * dZ / 64 := by ring
  have r2 : dX * (dZ / 64) = dX * dZ / 64 := by ring
  have r3 : dX / 64 * (dZ / 64) = dX * dZ / 4096 := by ring
  rw [r1] at f1 f2
  rw [r2] at f3 f4
  rw [r3] at f5 f6 f7 f8
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · refine iff_of_false (by rw [h]; exact not_lt.2 hp.le) (not_lt.2 ?_)
    rw [key, h]
    linarith [f1.1, f2.2, f3.1, f4.2, f5.1, f6.2, f7.2, f8.1]
  · refine iff_of_true (by rw [h]; linarith) ?_
    rw [key, h]
    linarith [f1.2, f2.1, f3.2, f4.1, f5.2, f6.1, f7.1, f8.2]

/-- A target close to `B` lies on the same side of the line `a b` as `B`. -/
theorem bp_side {a b B Q : P} (h : bpCr a b B ≠ 0) (hQ : dist Q B ≤ bpAlt a b B / 2) :
    0 < bpCr a b Q * bpCr a b B := by
  have hm := bpAlt_mul h
  have hp := bpAlt_pos h
  have e := bp_det_le b a Q B
  have k : bpCr a b Q = bpCr a b B + ((b 0 - a 0) * (Q 1 - B 1) - (b 1 - a 1) * (Q 0 - B 0)) := by
    simp only [bpCr]; ring
  have hper : dist b a ≤ bpPer a b B := by
    have h1 : 0 ≤ dist b B := dist_nonneg
    have h2 : 0 ≤ dist a B := dist_nonneg
    simp only [bpPer]; rw [dist_comm b a]; linarith
  have e' : |(b 0 - a 0) * (Q 1 - B 1) - (b 1 - a 1) * (Q 0 - B 0)| ≤ |bpCr a b B| / 2 := by
    refine e.trans ((mul_le_mul hper hQ dist_nonneg (bpPer_pos h).le).trans ?_)
    linarith [mul_comm (bpAlt a b B) (bpPer a b B)]
  rw [k]
  rcases lt_or_gt_of_ne h with h0 | h0
  · rw [abs_of_neg h0, abs_le] at e'
    exact mul_pos_of_neg_of_neg (by linarith) h0
  · rw [abs_of_pos h0, abs_le] at e'
    exact mul_pos (by linarith) h0

/-- **The ends leave the line** (the repair of G1).  If the ends of a line that misses `B` move
towards targets close to `B`, one of them properly, the middle robot is no longer between them. -/
theorem bp_side_break {a m b a' b' Qa Qb B : P} {κa κb : ℝ} (hs : Sbtw ℝ a m b)
    (h : bpCr a b B ≠ 0) (ha : a' = a + κa • (Qa - a)) (hb : b' = b + κb • (Qb - b))
    (h0a : 0 ≤ κa) (h0b : 0 < κb) (hQa : dist Qa B ≤ bpAlt a b B / 2)
    (hQb : dist Qb B ≤ bpAlt a b B / 2) : ¬ Sbtw ℝ a' m b' := by
  intro hs'
  have h1 := bp_side h hQa
  have h2 := bp_side h hQb
  have hm := ((bp_sbtw_iff _ _ _).1 hs).1
  obtain ⟨⟨s, ⟨s0, s1⟩, rfl⟩, -⟩ := (sbtw_iff_mem_image_Ioo_and_ne).1 hs'
  have e : ∀ i, (AffineMap.lineMap a' b' s : P) i = s * (b' i - a' i) + a' i := fun i => by
    simp [AffineMap.lineMap_apply]
  have ea : ∀ i, a' i = a i + κa * (Qa i - a i) := fun i => by rw [ha]; simp
  have eb : ∀ i, b' i = b i + κb * (Qb i - b i) := fun i => by rw [hb]; simp
  have k : (1 - s) * κa * bpCr a b Qa + s * κb * bpCr a b Qb = 0 := by
    have : bpCr a b (AffineMap.lineMap a' b' s) =
        (1 - s) * κa * bpCr a b Qa + s * κb * bpCr a b Qb := by
      simp only [bpCr, e, ea, eb]; ring
    rw [← this, ← neg_eq_zero, ← bpCr_swap]; exact hm
  have p1 : 0 ≤ (1 - s) * κa * (bpCr a b Qa * bpCr a b B) :=
    mul_nonneg (mul_nonneg (by linarith) h0a) h1.le
  have p2 : 0 < s * κb * (bpCr a b Qb * bpCr a b B) := mul_pos (mul_pos s0 h0b) h2
  have : ((1 - s) * κa * bpCr a b Qa + s * κb * bpCr a b Qb) * bpCr a b B = 0 := by
    rw [k, zero_mul]
  nlinarith

/-- **Leaving a line through `B`**: a tilted move of `p` ends off the line through `B` and `q`. -/
theorem bp_tilt_break {B q p p' Q : P} {κ : ℝ} (hqB : q ≠ B) (hc : bpCr B q p = 0)
    (hp : p' = p + κ • (Q - p)) (hκ : 0 < κ) (hQ : bpCr p B Q ≠ 0) : bpCr B q p' ≠ 0 := by
  intro h'
  have ep : ∀ i, p' i = p i + κ * (Q i - p i) := fun i => by rw [hp]; simp
  have k : κ * bpCr B q Q = 0 := by
    have : bpCr B q p' = (1 - κ) * bpCr B q p + κ * bpCr B q Q := by
      simp only [bpCr, ep]; ring
    rw [h', hc] at this; linarith
  have k' : bpCr B q Q = 0 := (mul_eq_zero.1 k).resolve_left hκ.ne'
  have hd : 0 < (q 0 - B 0) ^ 2 + (q 1 - B 1) ^ 2 := by
    rw [← bp_dist_sq]; exact pow_pos (dist_pos.2 hqB) 2
  apply hQ
  have : ((q 0 - B 0) ^ 2 + (q 1 - B 1) ^ 2) * bpCr p B Q = 0 := by
    simp only [bpCr] at hc k' ⊢
    linear_combination ((q 0 - B 0) * (Q 0 - B 0) + (q 1 - B 1) * (Q 1 - B 1)) * hc
      - ((q 0 - B 0) * (p 0 - B 0) + (q 1 - B 1) * (p 1 - B 1)) * k'
  exact (mul_eq_zero.1 this).resolve_left hd.ne'

/-- **A tie is broken once** (Lemma 14 repaired): two robots at one distance from `B` move radially
and end at one distance; then a robot `a` on their line, which stands still, is no longer on it. -/
theorem bp_tie_break {B a m b m' b' : P} {κ₁ κ₂ : ℝ} (hc : bpCr a m b = 0) (hoff : bpCr m b B ≠ 0)
    (hm : m' = m + κ₁ • (B - m)) (hb : b' = b + κ₂ • (B - b)) (h1 : 0 < κ₁) (h1' : κ₁ < 1)
    (h2' : κ₂ < 1) (ht : dist m B = dist b B) (ht' : dist m' B = dist b' B) :
    bpCr a m' b' ≠ 0 := by
  have em : ∀ i, m' i = m i + κ₁ * (B i - m i) := fun i => by rw [hm]; simp
  have eb : ∀ i, b' i = b i + κ₂ * (B i - b i) := fun i => by rw [hb]; simp
  have dm : dist m' B = (1 - κ₁) * dist m B := by
    rw [dist_eq_norm, dist_eq_norm, show m' - B = (1 - κ₁) • (m - B) by
      rw [hm, sub_smul, one_smul, smul_sub, smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg (by linarith)]
  have db : dist b' B = (1 - κ₂) * dist b B := by
    rw [dist_eq_norm, dist_eq_norm, show b' - B = (1 - κ₂) • (b - B) by
      rw [hb, sub_smul, one_smul, smul_sub, smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg (by linarith)]
  have hmB : 0 < dist m B := by
    refine dist_pos.2 ?_
    rintro rfl
    exact hoff (by simp [bpCr])
  have hκ : κ₁ = κ₂ := by
    rw [dm, db, ← ht] at ht'
    have := mul_right_cancel₀ hmB.ne' ht'
    linarith
  subst hκ
  intro h'
  have : (1 - κ₁) * κ₁ * bpCr m b B = 0 := by
    simp only [bpCr, em, eb] at h' hc ⊢
    linear_combination (1 - κ₁) * hc - h'
  exact hoff ((mul_eq_zero.1 this).resolve_left (mul_pos (by linarith) h1).ne')

/-- The middle one of three points is not the farthest from `B`. -/
theorem bp_mid_lt {x y z B : P} (h : Sbtw ℝ x y z) (hx : dist x B ≤ dist y B) :
    dist y B < dist z B := by
  rcases lt_max_iff.1 (h.dist_lt_max_dist B) with h1 | h1
  · exact absurd hx (not_le.2 h1)
  · exact h1

/-- Two points on the line `x y` are on one line with `x`. -/
theorem bp_col_trans {x y u v : P} (hxy : x ≠ y) (hu : bpCr x y u = 0) (hv : bpCr x y v = 0) :
    bpCr x u v = 0 := by
  have hd : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [← bp_dist_sq]; exact pow_pos (dist_pos.2 hxy.symm) 2
  have : ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * bpCr x u v = 0 := by
    simp only [bpCr] at hu hv ⊢
    linear_combination (-((y 0 - x 0) * (v 0 - x 0) + (y 1 - x 1) * (v 1 - x 1))) * hu
      + ((y 0 - x 0) * (u 0 - x 0) + (y 1 - x 1) * (u 1 - x 1)) * hv
  exact (mul_eq_zero.1 this).resolve_left hd.ne'

/-- One of three distinct collinear points is between the other two. -/
theorem bp_tri {x y z : P} (hc : bpCr x y z = 0) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Sbtw ℝ x y z ∨ Sbtw ℝ y x z ∨ Sbtw ℝ x z y := by
  have sq : ∀ u v w : P, bpCr u v w = 0 → ¬ bpIp u v w < 0 → bpIp u v w = dist u v * dist w v := by
    intro u v w h hn
    refine (sq_eq_sq₀ (not_lt.1 hn) (mul_nonneg dist_nonneg dist_nonneg)).1 ?_
    rw [mul_pow, bp_dist_sq, bp_dist_sq]
    simp only [bpCr] at h
    simp only [bpIp]
    have : (u 0 - v 0) * (w 1 - v 1) - (u 1 - v 1) * (w 0 - v 0) = 0 := by linear_combination -h
    linear_combination (-((u 0 - v 0) * (w 1 - v 1) - (u 1 - v 1) * (w 0 - v 0))) * this
  have c1 : bpCr y x z = 0 := by simp only [bpCr] at hc ⊢; linear_combination -hc
  have c2 : bpCr x z y = 0 := by rw [bpCr_swap, hc, neg_zero]
  simp only [bp_sbtw_iff, hc, c1, c2, true_and]
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have e1 := sq _ _ _ hc (not_lt.2 n1)
  have e2 := sq _ _ _ c1 (not_lt.2 n2)
  have e3 := sq _ _ _ c2 (not_lt.2 n3)
  have s1 : bpIp x y z + bpIp y x z = dist x y ^ 2 := by
    rw [bp_dist_sq]; simp only [bpIp]; ring
  have s2 : bpIp y x z + bpIp x z y = dist x z ^ 2 := by
    rw [bp_dist_sq]; simp only [bpIp]; ring
  rw [e1, e2] at s1
  rw [e2, e3] at s2
  rw [dist_comm z y, dist_comm y x, dist_comm z x] at s1
  rw [dist_comm y x, dist_comm z x] at s2
  have p1 : 0 < dist x y := dist_pos.2 hxy
  have p2 : 0 < dist x z := dist_pos.2 hxz
  have p3 : 0 < dist y z := dist_pos.2 hyz
  have q1 : dist y z + dist x z = dist x y := by
    apply mul_left_cancel₀ p1.ne'; nlinarith
  have q2 : dist x y + dist y z = dist x z := by
    apply mul_left_cancel₀ p2.ne'; nlinarith
  linarith

/-! ## The program -/

/-- A quarter turn. -/
def bpTurn (v : P) : P := !₂[-(v 1), v 0]

/-- The points a robot sees, `P*` included. -/
def bpPts {c : ℕ} (v : CSView c) : Finset P := insert v.beacon (v.seen.image Prod.fst)

/-- The positive ones among: the remaining budget, the distances to the points in sight, and the
clearances of the triangles with two points in sight ([Shukla2026BudgetConstrained], pp. 7-8). -/
def bpVals {c : ℕ} (v : CSView c) : Finset ℝ :=
  (insert v.left ((bpPts v).image (dist v.own) ∪
    (bpPts v ×ˢ bpPts v).image fun x => bpAlt v.own x.1 x.2)).filter (0 < ·)

/-- The clearance of a view: the least of these numbers. -/
def bpClear {c : ℕ} (v : CSView c) : ℝ :=
  if h : (bpVals v).Nonempty then (bpVals v).min' h else 1

/-- The point aimed at: `P*`, and before the first move a point beside `P*`, so that the robot
leaves its line through `P*`. -/
def bpAim (v : CSView 4) : P :=
  if v.ownLight = 0 then
    v.beacon + (bpClear v / (4 * dist v.own v.beacon)) • bpTurn (v.beacon - v.own)
  else v.beacon

/-- The destination: a step of at most a 64th of the clearance towards the aim. -/
def bpDest (v : CSView 4) : P :=
  v.own + (bpClear v / (128 * dist v.own v.beacon)) • (bpAim v - v.own)

/-- A robot may act if no robot in sight has a smaller colour, and none with its own colour is
farther from `P*`. -/
def bpElig (v : CSView 4) : Prop :=
  ∀ x ∈ v.seen, v.ownLight ≤ x.2 ∧
    (x.2 = v.ownLight → dist x.1 v.beacon ≤ dist v.own v.beacon)

/-- **The repaired program (ours, not the printed one)**, with the four colours 0, 1, 2, 3: the
colour counts the moves made.  An eligible robot with a colour below 3 adds one to its colour and
makes one small step; a robot with colour 3 terminates; every other robot waits. -/
def beaconProg : CSAlgo where
  c := 4
  init := 0
  compute v := if v.ownLight ≠ 3 ∧ bpElig v then (v.ownLight + 1, bpDest v)
    else (v.ownLight, v.own)
  halt v := decide (v.ownLight = 3)

/-- What the program guarantees about the clearance `μ` and the aim `Q` of a robot at `p` with
colour `c` and remaining budget `l` that has the points `V` in sight. -/
structure BpAim (b p : P) (c : ℕ) (l : ℝ) (V : P → Prop) (μ : ℝ) (Q : P) : Prop where
  /-- The clearance is positive. -/
  pos : 0 < μ
  /-- It is at most the remaining budget. -/
  budget : μ ≤ l
  /-- It is at most the distance to every point in sight. -/
  far : ∀ x, V x → x ≠ p → μ ≤ dist p x
  /-- It is at most the clearance of every proper triangle in sight. -/
  alt : ∀ x y, V x → V y → bpCr p x y ≠ 0 → μ ≤ bpAlt p x y
  /-- The aim is close to `P*`. -/
  near : dist Q b ≤ μ / 4
  /-- From the second move on the aim is `P*`. -/
  radial : c ≠ 0 → Q = b
  /-- The first aim is off the line through `P*`. -/
  tilt : c = 0 → bpCr p b Q ≠ 0

/-- The clearance of a view is positive. -/
theorem bpClear_pos {c : ℕ} (v : CSView c) : 0 < bpClear v := by
  unfold bpClear
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  · exact one_pos

/-- The clearance of a view is at most each of its numbers. -/
theorem bpClear_le {c : ℕ} (v : CSView c) {x : ℝ} (hx : x ∈ bpVals v) : bpClear v ≤ x := by
  unfold bpClear
  rw [dite_eq_left ⟨x, hx⟩]
  exact Finset.min'_le _ _ hx

/-- The guarantee in local coordinates. -/
theorem bpAim_local (v : CSView 4) (hl : 0 < v.left) (hne : v.own ≠ v.beacon) :
    BpAim v.beacon v.own v.ownLight.val v.left (· ∈ bpPts v) (bpClear v) (bpAim v) := by
  have hρ : 0 < dist v.own v.beacon := dist_pos.2 hne
  have hμ := bpClear_pos v
  have hd := bp_dist_sq v.beacon v.own
  refine ⟨hμ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bpClear_le v (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hl⟩)
  · intro x hx hxp
    refine bpClear_le v (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), dist_pos.2 hxp.symm⟩)
  · intro x y hx hy h
    exact bpClear_le v (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)), bpAlt_pos h⟩)
  · unfold bpAim
    split_ifs with h
    · have ht : ‖bpTurn (v.beacon - v.own)‖ = dist v.own v.beacon := by
        rw [← dist_zero_right, ← sq_eq_sq₀ dist_nonneg dist_nonneg, bp_dist_sq, bp_dist_sq]
        simp [bpTurn]; ring
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ht, Real.norm_of_nonneg (by positivity)]
      apply le_of_eq; field_simp
    · rw [dist_self]; linarith
  · intro h
    unfold bpAim
    rw [ite_eq_right]
    intro h0; rw [h0] at h; exact h rfl
  · intro h
    have h0 : v.ownLight = 0 := Fin.ext h
    unfold bpAim
    rw [ite_eq_left h0]
    have : bpCr v.own v.beacon (v.beacon + (bpClear v / (4 * dist v.own v.beacon)) •
        bpTurn (v.beacon - v.own)) =
        bpClear v / (4 * dist v.own v.beacon) * dist v.beacon v.own ^ 2 := by
      rw [hd]; simp [bpCr, bpTurn]; ring
    rw [this]
    have : 0 < dist v.beacon v.own := by rwa [dist_comm]
    positivity

/-- The rule of an eligible robot with a colour below 3. -/
theorem bp_compute_act {v : CSView 4} (h : v.ownLight ≠ 3 ∧ bpElig v) :
    @Eq (Fin 4 × P) (beaconProg.compute v) (v.ownLight + 1, bpDest v) := ite_eq_left h

/-- The rule of a robot that waits. -/
theorem bp_compute_idle {v : CSView 4} (h : ¬ (v.ownLight ≠ 3 ∧ bpElig v)) :
    @Eq (Fin 4 × P) (beaconProg.compute v) (v.ownLight, v.own) := ite_eq_right h

/-- A robot terminates exactly with colour 3. -/
theorem bp_halt_view (v : CSView 4) : beaconProg.halt v = true ↔ v.ownLight = 3 := by
  unfold beaconProg; simp

/-! ## Frames -/

/-- Local coordinates, written out. -/
theorem bp_toLocal_apply (F : Frame) (x : P) (i : Fin 2) : F.toLocal x i =
    F.scale * (F.R i 0 * (x 0 - F.origin 0) + F.R i 1 * (x 1 - F.origin 1)) := by
  simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A frame scales areas by the square of its unit. -/
theorem bpCr_toLocal (F : Frame) (x y z : P) :
    |bpCr (F.toLocal x) (F.toLocal y) (F.toLocal z)| = F.scale * (F.scale * |bpCr x y z|) := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  have hdet : |F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    linear_combination (F.R 0 1 * F.R 0 1 + F.R 1 1 * F.R 1 1) * h00 + h11
      - (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) * h01
  have : bpCr (F.toLocal x) (F.toLocal y) (F.toLocal z) =
      F.scale * (F.scale * ((F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0) * bpCr x y z)) := by
    simp only [bpCr, bp_toLocal_apply]; ring
  rw [this, abs_mul, abs_mul, abs_mul, hdet, one_mul, abs_of_pos F.scale_pos]

/-- A frame scales clearances by its unit. -/
theorem bpAlt_toLocal (F : Frame) (x y z : P) :
    bpAlt (F.toLocal x) (F.toLocal y) (F.toLocal z) = F.scale * bpAlt x y z := by
  have : bpPer (F.toLocal x) (F.toLocal y) (F.toLocal z) = F.scale * bpPer x y z := by
    simp only [bpPer, MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal]; ring
  rw [bpAlt, bpAlt, this, bpCr_toLocal, mul_div_mul_left _ _ F.scale_pos.ne', mul_div_assoc]

/-- The guarantee in global coordinates. -/
theorem BpAim.global {F : Frame} {b p Q : P} {c : ℕ} {l μ : ℝ} {V V' : P → Prop}
    (h : BpAim (F.toLocal b) (F.toLocal p) c (F.scale * l) V' μ (F.toLocal Q))
    (hV : ∀ x, V x → V' (F.toLocal x)) : BpAim b p c l V (μ / F.scale) Q := by
  have hs := F.scale_pos
  have hd := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F
  have hinj : ∀ x y, F.toLocal x = F.toLocal y → x = y := fun x y e => by
    rw [← F.toGlobal_toLocal x, e, F.toGlobal_toLocal]
  have hcr : ∀ x y z, bpCr x y z ≠ 0 ↔ bpCr (F.toLocal x) (F.toLocal y) (F.toLocal z) ≠ 0 := by
    intro x y z
    rw [← abs_pos, ← abs_pos (a := bpCr (F.toLocal x) _ _), bpCr_toLocal]
    constructor
    · intro h; positivity
    · intro h; exact (mul_pos_iff_of_pos_left hs).1 ((mul_pos_iff_of_pos_left hs).1 h)
  refine ⟨div_pos h.pos hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hs, mul_comm]; exact h.budget
  · intro x hx hne
    rw [div_le_iff₀ hs, mul_comm, ← hd]
    exact h.far _ (hV x hx) fun e => hne (hinj _ _ e)
  · intro x y hx hy hc
    rw [div_le_iff₀ hs, mul_comm, ← bpAlt_toLocal]
    exact h.alt _ _ (hV x hx) (hV y hy) ((hcr _ _ _).1 hc)
  · have := h.near
    rw [hd] at this
    rw [div_div, mul_comm F.scale 4, ← div_div, le_div_iff₀ hs, mul_comm]; exact this
  · exact fun hc => hinj _ _ (h.radial hc)
  · exact fun hc => (hcr _ _ _).2 (h.tilt hc)

/-- A frame maps a point on a line to the point with the same parameter. -/
theorem bp_toLocal_step (F : Frame) (p Q : P) (r : ℝ) :
    F.toLocal (p + r • (Q - p)) = F.toLocal p + r • (F.toLocal Q - F.toLocal p) := by
  ext i
  simp only [bp_toLocal_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The points in sight of robot `i`: `P*`, itself, and the robots it sees. -/
def bpVis {k : ℕ} (b : P) (p : Config k) (i : Fin k) (x : P) : Prop :=
  x = b ∨ ∃ j, (j = i ∨ SeesOpaque p i j) ∧ x = p j

/-- The computed destination of robot `i` in global coordinates. -/
theorem bpDest_global {k : ℕ} (b : P) (F : Frame) (s : CSState k 4) (i : Fin k)
    (hl : 0 < s.left i) (hne : s.pos i ≠ b) :
    ∃ μ Q, BpAim b (s.pos i) (s.light i).val (s.left i) (bpVis b s.pos i) μ Q ∧
      F.toGlobal (bpDest (csView b F s i)) =
        s.pos i + (μ / (128 * dist (s.pos i) b)) • (Q - s.pos i) := by
  have hs := F.scale_pos
  have hloc : (csView b F s i).own ≠ (csView b F s i).beacon := fun e => hne (by
    rw [← F.toGlobal_toLocal (s.pos i), show F.toLocal (s.pos i) = F.toLocal b from e,
      F.toGlobal_toLocal])
  have h := bpAim_local (csView b F s i) (mul_pos hs hl) hloc
  rw [← F.toLocal_toGlobal (bpAim (csView b F s i))] at h
  refine ⟨_, _, BpAim.global (F := F) h ?_, ?_⟩
  · rintro x (rfl | ⟨j, hj, rfl⟩)
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(F.toLocal (s.pos j), s.light j), ?_, rfl⟩)
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
  · rw [← F.toGlobal_toLocal (s.pos i + _), bp_toLocal_step, F.toLocal_toGlobal]
    congr 1
    show F.toLocal (s.pos i) + (_ / (128 * dist (F.toLocal (s.pos i)) (F.toLocal b))) • _ = _
    rw [MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal, div_div,
      show F.scale * (128 * dist (s.pos i) b) = 128 * (F.scale * dist (s.pos i) b) by ring]
    rfl

/-- The destination of an eligible robot with a colour below 3. -/
theorem bp_dest_act {k : ℕ} (b : P) (F : Frame) (s : CSState k beaconProg.c) (i : Fin k)
    (h : s.light i ≠ (3 : Fin 4) ∧ bpElig (csView b F s i)) :
    csDest beaconProg b F s i = F.toGlobal (bpDest (csView b F s i)) := by
  have e : (beaconProg.compute (csView b F s i)).2 = bpDest (csView b F s i) :=
    congrArg Prod.snd (bp_compute_act (v := csView b F s i) h)
  rw [csDest, e]

/-- A robot that waits stays where it is. -/
theorem bp_dest_idle {k : ℕ} (b : P) (F : Frame) (s : CSState k beaconProg.c) (i : Fin k)
    (h : ¬ (s.light i ≠ (3 : Fin 4) ∧ bpElig (csView b F s i))) :
    csDest beaconProg b F s i = s.pos i := by
  have e : (beaconProg.compute (csView b F s i)).2 = F.toLocal (s.pos i) :=
    congrArg Prod.snd (bp_compute_idle (v := csView b F s i) h)
  rw [csDest, e, F.toGlobal_toLocal]

/-! ## One round of a run -/

section Run

variable (w : CSWorld) (a : CSAdv w.k)

/-- Positions at time `t`. -/
def bpPos (t : ℕ) : Config w.k := (csRun beaconProg w a t).pos
/-- The colour of a robot at time `t`, as a number. -/
def bpCol (t : ℕ) (i : Fin w.k) : ℕ := ((csRun beaconProg w a t).light i).val
/-- The remaining budget at time `t`. -/
def bpLeft (t : ℕ) : Fin w.k → ℝ := (csRun beaconProg w a t).left
/-- The robots and `P*` (as `none`) at time `t`. -/
def bpPt (t : ℕ) (o : Option (Fin w.k)) : P := o.elim w.beacon (bpPos w a t)

/-- Robot `i` acts in round `t`: it is active, has a colour below 3 and is eligible. -/
def bpAct (t : ℕ) (i : Fin w.k) : Prop :=
  i ∈ a.active t ∧ bpCol w a t i < 3 ∧ ∀ j, (j = i ∨ SeesOpaque (bpPos w a t) i j) →
    bpCol w a t i ≤ bpCol w a t j ∧ (bpCol w a t j = bpCol w a t i →
      dist (bpPos w a t j) w.beacon ≤ dist (bpPos w a t i) w.beacon)

variable {w a}

/-- Eligibility in global coordinates: it does not depend on the frame. -/
theorem bp_elig_iff (t : ℕ) (F : Frame) (i : Fin w.k) :
    bpElig (csView w.beacon F (csRun beaconProg w a t) i) ↔
      ∀ j, (j = i ∨ SeesOpaque (bpPos w a t) i j) →
        bpCol w a t i ≤ bpCol w a t j ∧ (bpCol w a t j = bpCol w a t i →
          dist (bpPos w a t j) w.beacon ≤ dist (bpPos w a t i) w.beacon) := by
  have hd := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F
  constructor
  · intro h j hj
    obtain ⟨h1, h2⟩ := h (F.toLocal (bpPos w a t j), (csRun beaconProg w a t).light j)
      (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    refine ⟨h1, fun e => ?_⟩
    have := h2 (Fin.ext e)
    change dist (F.toLocal _) (F.toLocal _) ≤ dist (F.toLocal _) (F.toLocal _) at this
    rw [hd, hd] at this
    exact le_of_mul_le_mul_left this F.scale_pos
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := h j (Finset.mem_filter.1 hj).2
    refine ⟨h1, fun e => ?_⟩
    change dist (F.toLocal _) (F.toLocal _) ≤ dist (F.toLocal _) (F.toLocal _)
    rw [hd, hd]
    exact mul_le_mul_of_nonneg_left (h2 (congrArg Fin.val e)) F.scale_pos.le

/-- In a run a robot terminates exactly with colour 3. -/
theorem bp_halt_iff (t : ℕ) (F : Frame) (i : Fin w.k) :
    beaconProg.halt (csView w.beacon F (csRun beaconProg w a t) i) = true ↔ bpCol w a t i = 3 := by
  exact (bp_halt_view _).trans Fin.ext_iff

/-- Colours are at most 3. -/
theorem bp_col_le (t : ℕ) (i : Fin w.k) : bpCol w a t i ≤ 3 :=
  Nat.lt_succ_iff.1 ((csRun beaconProg w a t).light i).isLt

/-- The light after one round, unfolded. -/
theorem bp_light_succ (t : ℕ) (i : Fin w.k) : (csRun beaconProg w a (t + 1)).light i =
    if i ∈ a.active t ∧ ¬ (csRun beaconProg w a t).halted i ∧ beaconProg.halt
      (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i) = false
    then (beaconProg.compute (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i)).1
    else (csRun beaconProg w a t).light i := rfl

/-- A robot that has terminated has colour 3. -/
theorem bp_halted_col : ∀ (t : ℕ) (i : Fin w.k), (csRun beaconProg w a t).halted i →
    bpCol w a t i = 3
  | 0, _, h => h.elim
  | t + 1, i, h => by
    have h3 : bpCol w a t i = 3 := by
      rcases h with h | ⟨-, h⟩
      · exact bp_halted_col t i h
      · exact (bp_halt_iff t _ i).1 h
    have := (bp_halt_iff t (a.frames t i) i).2 h3
    rw [bpCol, bp_light_succ, ite_eq_right]
    · exact h3
    · rintro ⟨-, -, h'⟩; rw [this] at h'; exact absurd h' (by decide)

/-- The engine's acting robots with a rule are the robots of `bpAct`. -/
theorem bp_act_iff (t : ℕ) (i : Fin w.k) : bpAct w a t i ↔
    (i ∈ a.active t ∧ ¬ (csRun beaconProg w a t).halted i ∧ beaconProg.halt
      (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i) = false) ∧
    ((csRun beaconProg w a t).light i ≠ (3 : Fin 4) ∧
      bpElig (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i)) := by
  have h3 : (csRun beaconProg w a t).light i ≠ (3 : Fin 4) ↔ bpCol w a t i < 3 := by
    have := bp_col_le (a := a) t i
    constructor
    · intro h
      have : bpCol w a t i ≠ 3 := fun e => h (Fin.ext e)
      omega
    · intro h e
      have : bpCol w a t i = 3 := congrArg Fin.val e
      omega
  rw [bpAct, h3, bp_elig_iff, ← Bool.not_eq_true, bp_halt_iff]
  constructor
  · rintro ⟨h1, h2, h⟩
    exact ⟨⟨h1, fun hh => by have := bp_halted_col t i hh; omega, by omega⟩, h2, h⟩
  · rintro ⟨⟨h1, -, -⟩, h2, h⟩
    exact ⟨h1, h2, h⟩

/-- An acting robot adds one to its colour. -/
theorem bp_col_act {t : ℕ} {i : Fin w.k} (h : bpAct w a t i) :
    bpCol w a (t + 1) i = bpCol w a t i + 1 := by
  obtain ⟨h1, h2⟩ := (bp_act_iff t i).1 h
  rw [bpCol, bp_light_succ, ite_eq_left h1]
  have : ∀ x : Fin 4, x ≠ 3 → (x + 1).val = x.val + 1 := by decide
  exact (congrArg (fun q : Fin 4 × P => q.1.val) (bp_compute_act h2)).trans (this _ h2.1)

/-- Every other robot keeps its colour. -/
theorem bp_col_idle {t : ℕ} {i : Fin w.k} (h : ¬ bpAct w a t i) :
    bpCol w a (t + 1) i = bpCol w a t i := by
  rw [bpCol, bp_light_succ]
  split_ifs with h1
  · exact congrArg (fun q : Fin 4 × P => q.1.val)
      (bp_compute_idle fun h2 => h ((bp_act_iff t i).2 ⟨h1, h2⟩))
  · rfl

/-- The position after one round, unfolded. -/
theorem bp_pos_succ (t : ℕ) (i : Fin w.k) : bpPos w a (t + 1) i =
    if (i ∈ a.active t ∧ ¬ (csRun beaconProg w a t).halted i ∧ beaconProg.halt
      (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i) = false) ∧
      ¬ a.faults.Immobile t i
    then AffineMap.lineMap (bpPos w a t i)
      (csDest beaconProg w.beacon (a.frames t i) (csRun beaconProg w a t) i) (a.reach t i)
    else bpPos w a t i := rfl

/-- An acting mobile robot moves towards its destination. -/
theorem bp_pos_act {t : ℕ} {i : Fin w.k} (h : bpAct w a t i) (hm : ¬ a.faults.Immobile t i) :
    bpPos w a (t + 1) i = AffineMap.lineMap (bpPos w a t i)
      ((a.frames t i).toGlobal (bpDest (csView w.beacon (a.frames t i) (csRun beaconProg w a t) i)))
      (a.reach t i) := by
  obtain ⟨h1, h2⟩ := (bp_act_iff t i).1 h
  rw [bp_pos_succ, ite_eq_left ⟨h1, hm⟩]
  rw [bp_dest_act _ _ _ _ h2]

/-- Every other robot stands still. -/
theorem bp_pos_idle {t : ℕ} {i : Fin w.k} (h : ¬ (bpAct w a t i ∧ ¬ a.faults.Immobile t i)) :
    bpPos w a (t + 1) i = bpPos w a t i := by
  rw [bp_pos_succ]
  split_ifs with h1
  · rw [bp_dest_idle _ _ _ _ fun h2 => h ⟨(bp_act_iff t i).2 ⟨h1.1, h2⟩, h1.2⟩]
    exact AffineMap.lineMap_same_apply _ _
  · rfl

/-- The distance travelled is taken from the budget. -/
theorem bp_left_succ (t : ℕ) (i : Fin w.k) : bpLeft w a (t + 1) i =
    bpLeft w a t i - dist (bpPos w a t i) (bpPos w a (t + 1) i) := rfl

/-- **The move of one robot in one round.** -/
theorem bp_move (ha : CSAdmitted beaconProg w a) {t : ℕ} {i : Fin w.k} (hl : 0 < bpLeft w a t i)
    (hne : bpPos w a t i ≠ w.beacon) :
    ∃ (μ : ℝ) (Q : P) (κ : ℝ), BpAim w.beacon (bpPos w a t i) (bpCol w a t i) (bpLeft w a t i)
        (bpVis w.beacon (bpPos w a t) i) μ Q ∧ 0 ≤ κ ∧ κ < 1 ∧
      bpPos w a (t + 1) i = bpPos w a t i + κ • (Q - bpPos w a t i) ∧
      dist (bpPos w a (t + 1) i) (bpPos w a t i) ≤ μ / 64 := by
  obtain ⟨μ, Q, hQ, hd⟩ := bpDest_global w.beacon (a.frames t i) (csRun beaconProg w a t) i hl hne
  change _ = bpPos w a t i + (μ / (128 * dist (bpPos w a t i) w.beacon)) • (Q - bpPos w a t i) at hd
  by_cases h : bpAct w a t i ∧ ¬ a.faults.Immobile t i
  · have hr := (ha.2.2 t i).1
    have hρ : 0 < dist (bpPos w a t i) w.beacon := dist_pos.2 hne
    have hμ := hQ.pos
    have hμρ : μ ≤ dist (bpPos w a t i) w.beacon := hQ.far _ (Or.inl rfl) hne.symm
    have hκ0 : 0 ≤ a.reach t i * (μ / (128 * dist (bpPos w a t i) w.beacon)) :=
      mul_nonneg hr.1 (by positivity)
    have hκ1 : a.reach t i * (μ / (128 * dist (bpPos w a t i) w.beacon)) ≤
        μ / (128 * dist (bpPos w a t i) w.beacon) := mul_le_of_le_one_left (by positivity) hr.2
    have hκ2 : μ / (128 * dist (bpPos w a t i) w.beacon) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have e : bpPos w a (t + 1) i = bpPos w a t i +
        (a.reach t i * (μ / (128 * dist (bpPos w a t i) w.beacon))) • (Q - bpPos w a t i) := by
      rw [bp_pos_act h.1 h.2]
      rw [hd, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
        add_comm]
    refine ⟨μ, Q, a.reach t i * (μ / (128 * dist (bpPos w a t i) w.beacon)), hQ, hκ0,
      hκ1.trans_lt hκ2, e, ?_⟩
    rw [e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0, ← dist_eq_norm]
    have hQp : dist Q (bpPos w a t i) ≤ 2 * dist (bpPos w a t i) w.beacon := by
      have h1 := dist_triangle Q w.beacon (bpPos w a t i)
      have h2 := hQ.near
      rw [dist_comm w.beacon] at h1
      linarith
    calc _ ≤ μ / (128 * dist (bpPos w a t i) w.beacon) * (2 * dist (bpPos w a t i) w.beacon) :=
          mul_le_mul hκ1 hQp dist_nonneg (by positivity)
      _ = μ / 64 := by field_simp; norm_num
  · refine ⟨μ, Q, 0, hQ, le_rfl, one_pos, by rw [bp_pos_idle h, zero_smul, add_zero], ?_⟩
    rw [bp_pos_idle h, dist_self]
    have := hQ.pos
    positivity

/-- An acting robot that is still mobile after the round has moved. -/
theorem bp_act_moves (ha : CSAdmitted beaconProg w a) {t : ℕ} {i : Fin w.k}
    (hl : 0 < bpLeft w a t i) (hne : bpPos w a t i ≠ w.beacon) (h : bpAct w a t i)
    (hm : ¬ a.faults.Immobile (t + 1) i) : bpPos w a (t + 1) i ≠ bpPos w a t i := by
  have hm' : ¬ a.faults.Immobile t i := fun h => hm ⟨h.1, h.2.trans (Nat.le_succ t)⟩
  have hp := bp_pos_act h hm'
  obtain ⟨μ, Q, hQ, hd⟩ := bpDest_global w.beacon (a.frames t i) (csRun beaconProg w a t) i hl hne
  change _ = bpPos w a t i + (μ / (128 * dist (bpPos w a t i) w.beacon)) • (Q - bpPos w a t i) at hd
  have hρ : 0 < dist (bpPos w a t i) w.beacon := dist_pos.2 hne
  have hμ := hQ.pos
  have hμρ : μ ≤ dist (bpPos w a t i) w.beacon := hQ.far _ (Or.inl rfl) hne.symm
  rcases (ha.2.2 t i).2 with ⟨h1, h2⟩ | h1
  · exact absurd ⟨h1, h2.le⟩ hm
  · dsimp only at h1
    rw [bp_dest_act _ _ _ _ ((bp_act_iff t i).1 h).2] at h1
    change NonRigidMove w.δ (bpPos w a t i) _ (AffineMap.lineMap (bpPos w a t i) _ _) at h1
    rw [← hp] at h1
    rcases h1.2 with h2 | h2
    · rw [h2, hd]
      intro e
      have e' := smul_eq_zero.1 (add_eq_left.1 e)
      rcases e' with e' | e'
      · have : 0 < μ / (128 * dist (bpPos w a t i) w.beacon) := by positivity
        exact this.ne' e'
      · have := hQ.near
        rw [sub_eq_zero.1 e'] at this
        change dist (bpPos w a t i) _ ≤ _ at this
        linarith
    · intro e
      rw [e, dist_self] at h2
      exact absurd w.δ_pos (not_lt.2 h2)

/-- Every other point, `P*` included, has a point in sight on the way to it. -/
theorem bp_hat {k : ℕ} {b : P} {p : Config k} (hp : Function.Injective p) (hb : ∀ i, p i ≠ b)
    (i : Fin k) (y : Option (Fin k)) (hy : y ≠ some i) :
    ∃ (x : P) (α : ℝ), bpVis b p i x ∧ x ≠ p i ∧ 0 < α ∧ α ≤ 1 ∧
      x - p i = α • (y.elim b p - p i) := by
  cases y with
  | none => exact ⟨b, 1, Or.inl rfl, (hb i).symm, one_pos, le_rfl, (one_smul _ _).symm⟩
  | some j =>
    have hij : i ≠ j := fun e => hy (by rw [e])
    obtain ⟨l, hli, hsee, s, r, hs, hr, hsr, h⟩ :=
      Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV.exists_sees_on_segment p hp i j hij
    have e := Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV.seg_sub_aux hsr h
    have hne : p l ≠ p i := fun e => hli (hp e)
    refine ⟨p l, r, Or.inr ⟨l, Or.inr hsee, rfl⟩, hne, hr.lt_of_ne ?_, by linarith, e⟩
    rintro rfl
    rw [zero_smul, sub_eq_zero] at e
    exact hne e

/-- The invariant of a run: robots and `P*` are at distinct points and every budget is positive. -/
def bpGood (w : CSWorld) (a : CSAdv w.k) (t : ℕ) : Prop :=
  Function.Injective (bpPt w a t) ∧ ∀ i, 0 < bpLeft w a t i

/-- Robots are at distinct points. -/
theorem bpGood.inj {t : ℕ} (h : bpGood w a t) : Function.Injective (bpPos w a t) := fun i j e =>
  Option.some.inj (h.1 (show bpPt w a t (some i) = bpPt w a t (some j) from e))

/-- No robot is at `P*`. -/
theorem bpGood.ne {t : ℕ} (h : bpGood w a t) (i : Fin w.k) : bpPos w a t i ≠ w.beacon := fun e =>
  absurd (h.1 (show bpPt w a t (some i) = bpPt w a t none from e)) (by simp)

/-- **Every step is small** against all distances and all proper triangles, hidden robots and `P*`
included (the estimate of Lemmas 3, 11 and 21). -/
theorem bp_small (ha : CSAdmitted beaconProg w a) {t : ℕ} (h : bpGood w a t) :
    (∀ x y, x ≠ y → dist (bpPt w a (t + 1) x) (bpPt w a t x) ≤
      dist (bpPt w a t x) (bpPt w a t y) / 64) ∧
    ∀ x y z, bpCr (bpPt w a t x) (bpPt w a t y) (bpPt w a t z) ≠ 0 →
      dist (bpPt w a (t + 1) x) (bpPt w a t x) ≤
        bpAlt (bpPt w a t x) (bpPt w a t y) (bpPt w a t z) / 16 := by
  constructor
  · intro x y hxy
    cases x with
    | none =>
      show dist w.beacon w.beacon ≤ _
      rw [dist_self]; positivity
    | some i =>
      obtain ⟨μ, Q, κ, hQ, -, -, -, hd⟩ := bp_move ha (h.2 i) (h.ne i)
      obtain ⟨x, α, hv, hne, hα, hα1, e⟩ := bp_hat h.inj h.ne i y hxy.symm
      have h1 := hQ.far x hv hne
      have h2 : dist (bpPos w a t i) x = α * dist (bpPos w a t i) (bpPt w a t y) := by
        rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hα.le, dist_comm,
          dist_eq_norm]; rfl
      have h3 : α * dist (bpPos w a t i) (bpPt w a t y) ≤ dist (bpPos w a t i) (bpPt w a t y) :=
        mul_le_of_le_one_left dist_nonneg hα1
      show dist (bpPos w a (t + 1) i) (bpPos w a t i) ≤
        dist (bpPos w a t i) (bpPt w a t y) / 64
      linarith
  · intro x y z hc
    have hp := bpAlt_pos hc
    cases x with
    | none =>
      show dist w.beacon w.beacon ≤ _
      rw [dist_self]; positivity
    | some i =>
      obtain ⟨μ, Q, κ, hQ, -, -, -, hd⟩ := bp_move ha (h.2 i) (h.ne i)
      have hy : y ≠ some i := by rintro rfl; exact hc (by simp [bpCr])
      have hz : z ≠ some i := by rintro rfl; exact hc (by simp [bpCr])
      obtain ⟨x, α, hv, -, hα, hα1, e⟩ := bp_hat h.inj h.ne i y hy
      obtain ⟨x', β, hv', -, hβ, hβ1, e'⟩ := bp_hat h.inj h.ne i z hz
      obtain ⟨c0, c1⟩ := bpAlt_hat hα hα1 hβ hβ1 e e' hc
      have h1 := hQ.alt x x' hv hv' c0
      change bpAlt (bpPos w a t i) x x' ≤ 2 * bpAlt (bpPt w a t (some i)) (bpPt w a t y)
        (bpPt w a t z) at c1
      change dist (bpPos w a (t + 1) i) (bpPos w a t i) ≤ _
      linarith

/-- The aim of robot `i` is close to `P*` against every proper triangle with `P*`. -/
theorem bp_aim_near {t : ℕ} (h : bpGood w a t) {i : Fin w.k} {μ : ℝ} {Q : P}
    (hQ : BpAim w.beacon (bpPos w a t i) (bpCol w a t i) (bpLeft w a t i)
        (bpVis w.beacon (bpPos w a t) i) μ Q) (j : Fin w.k)
    (hc : bpCr (bpPos w a t i) (bpPos w a t j) w.beacon ≠ 0) :
    dist Q w.beacon ≤ bpAlt (bpPos w a t i) (bpPos w a t j) w.beacon / 2 := by
  have hj : some j ≠ some i := by
    intro e; rw [Option.some.inj e] at hc; exact hc (by simp [bpCr])
  obtain ⟨x, α, hv, -, hα, hα1, e⟩ := bp_hat h.inj h.ne i (some j) hj
  obtain ⟨c0, c1⟩ := bpAlt_hat hα hα1 one_pos le_rfl e (one_smul ℝ _).symm hc
  have h1 := hQ.alt x _ hv (Or.inl rfl) c0
  have h2 := hQ.near
  change bpAlt (bpPos w a t i) x w.beacon ≤
    2 * bpAlt (bpPos w a t i) (bpPos w a t j) w.beacon at c1
  linarith

/-- The invariant holds at all times. -/
theorem bp_good (ha : CSAdmitted beaconProg w a) : ∀ t, bpGood w a t
  | 0 => by
    refine ⟨?_, fun i => w.budget_pos⟩
    have hb : ∀ i, w.start i ≠ w.beacon := fun i e =>
      w.outside (e ▸ subset_convexHull ℝ _ ⟨i, rfl⟩)
    intro x y e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact absurd (Eq.symm e) (hb j)
    | some i =>
      cases y with
      | none => exact absurd e (hb i)
      | some j => exact congrArg some (w.inj e)
  | t + 1 => by
    have h := bp_good ha t
    refine ⟨fun x y e => ?_, fun i => ?_⟩
    · by_contra hxy
      have h1 := (bp_small ha h).1 x y hxy
      have h2 := (bp_small ha h).1 y x (Ne.symm hxy)
      have h3 := dist_triangle (bpPt w a t x) (bpPt w a (t + 1) x) (bpPt w a t y)
      rw [dist_comm (bpPt w a t x) (bpPt w a (t + 1) x)] at h3
      rw [e] at h1 h3
      rw [dist_comm (bpPt w a t y) (bpPt w a t x)] at h2
      have : 0 < dist (bpPt w a t x) (bpPt w a t y) := dist_pos.2 fun e => hxy (h.1 e)
      linarith
    · obtain ⟨μ, Q, κ, hQ, -, -, -, hd⟩ := bp_move ha (h.2 i) (h.ne i)
      have := hQ.budget
      have := h.2 i
      rw [bp_left_succ, dist_comm]
      linarith

/-- **Lemmas 3, 11 and 20 repaired**: a triple of robots, or two robots and `P*`, that is not
collinear stays so. -/
theorem bp_keep_run (ha : CSAdmitted beaconProg w a) {s t : ℕ} (hst : s ≤ t)
    {x y z : Option (Fin w.k)} (h : bpCr (bpPt w a s x) (bpPt w a s y) (bpPt w a s z) ≠ 0) :
    bpCr (bpPt w a t x) (bpPt w a t y) (bpPt w a t z) ≠ 0 := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    have hs := (bp_small ha (bp_good ha t)).2
    refine bp_keep ih (hs x y z ih) ?_ ?_
    · have := hs y z x (by rwa [bpCr_rot])
      rwa [bpAlt_rot] at this
    · have := hs z x y (by rwa [← bpCr_rot])
      rwa [← bpAlt_rot] at this

/-- Betweenness can only be lost. -/
theorem bp_back (ha : CSAdmitted beaconProg w a) {s t : ℕ} (hst : s ≤ t)
    {x y z : Option (Fin w.k)} (h : Sbtw ℝ (bpPt w a t x) (bpPt w a t y) (bpPt w a t z)) :
    Sbtw ℝ (bpPt w a s x) (bpPt w a s y) (bpPt w a s z) := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    have hg := bp_good ha t
    have hs := (bp_small ha hg).1
    have hxy : x ≠ y := fun e => h.left_ne (by rw [e])
    have hzy : z ≠ y := fun e => h.right_ne (by rw [e])
    obtain ⟨h1, h2⟩ := (bp_sbtw_iff _ _ _).1 h
    have hc : bpCr (bpPt w a t x) (bpPt w a t y) (bpPt w a t z) = 0 := by
      by_contra hne
      exact bp_keep_run ha (Nat.le_succ t) hne h1
    refine ih ((bp_sbtw_iff _ _ _).2 ⟨hc, (bp_order hc (fun e => hxy (hg.1 e))
      (fun e => hzy (hg.1 e)) (hs x y hxy) ?_ ?_ (hs z y hzy)).2 h2⟩)
    · have := hs y x hxy.symm; rwa [dist_comm (bpPt w a t y) (bpPt w a t x)] at this
    · have := hs y z hzy.symm; rwa [dist_comm (bpPt w a t y) (bpPt w a t z)] at this

/-- `P*` is never between two robots. -/
theorem bp_outside (ha : CSAdmitted beaconProg w a) (t : ℕ) (i j : Fin w.k) :
    ¬ Sbtw ℝ (bpPos w a t i) w.beacon (bpPos w a t j) := by
  intro h
  have h0 := bp_back ha (Nat.zero_le t) (x := some i) (y := none) (z := some j) h
  have hs : w.beacon ∈ segment ℝ (w.start i) (w.start j) := mem_segment_iff_wbtw.2 h0.wbtw
  exact w.outside ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
    (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j)) hs)

/-! ## Colours and moves in time -/

/-- Colours do not decrease in a round. -/
theorem bp_col_succ_le (t : ℕ) (i : Fin w.k) : bpCol w a t i ≤ bpCol w a (t + 1) i := by
  by_cases h : bpAct w a t i
  · rw [bp_col_act h]; omega
  · rw [bp_col_idle h]

/-- Colours do not decrease. -/
theorem bp_col_mono {s t : ℕ} (hst : s ≤ t) (i : Fin w.k) : bpCol w a s i ≤ bpCol w a t i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (bp_col_succ_le t i)

/-- All robots start with colour 0. -/
theorem bp_col_zero (i : Fin w.k) : bpCol w a 0 i = 0 := rfl

/-- A robot whose colour does not change does not act and does not move. -/
theorem bp_rest {s t : ℕ} (hst : s ≤ t) {i : Fin w.k} (h : bpCol w a t i = bpCol w a s i) :
    bpPos w a t i = bpPos w a s i ∧ ∀ r, s ≤ r → r < t → ¬ bpAct w a r i := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨rfl, fun r h1 h2 => absurd h1 (by omega)⟩
  | succ t hs ih =>
    have h1 := bp_col_mono (a := a) hs i
    have h2 := bp_col_succ_le (a := a) t i
    have hn : ¬ bpAct w a t i := fun hc => by have := bp_col_act hc; omega
    obtain ⟨e, h3⟩ := ih (by omega)
    refine ⟨(bp_pos_idle fun hc => hn hc.1).trans e, fun r hr hr' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h4 | rfl
    · exact h3 r hr h4
    · exact hn

/-- A robot with a colour above `c` acted with colour `c`. -/
theorem bp_act_at {c : ℕ} {i : Fin w.k} : ∀ {t : ℕ}, c < bpCol w a t i →
    ∃ s < t, bpAct w a s i ∧ bpCol w a s i = c
  | 0, h => absurd h (Nat.not_lt_zero c)
  | t + 1, h => by
    by_cases h1 : c < bpCol w a t i
    · obtain ⟨s, hs, h2⟩ := bp_act_at h1
      exact ⟨s, by omega, h2⟩
    · by_cases h2 : bpAct w a t i
      · have := bp_col_act h2
        exact ⟨t, by omega, h2, by omega⟩
      · rw [bp_col_idle h2] at h; exact absurd h h1

/-- A mobility fault is permanent. -/
theorem bp_immobile_mono {s t : ℕ} (hst : s ≤ t) {i : Fin w.k} (h : a.faults.Immobile s i) :
    a.faults.Immobile t i := ⟨h.1, h.2.trans hst⟩

/-- A robot that moves acts and is mobile. -/
theorem bp_moved_act {t : ℕ} {i : Fin w.k} (h : bpPos w a (t + 1) i ≠ bpPos w a t i) :
    bpAct w a t i ∧ ¬ a.faults.Immobile t i := by
  by_contra hn; exact h (bp_pos_idle hn)

/-- `bp_act_moves` in an admitted run. -/
theorem bp_act_moves' (ha : CSAdmitted beaconProg w a) {t : ℕ} {i : Fin w.k}
    (h : bpAct w a t i) (hm : ¬ a.faults.Immobile (t + 1) i) :
    bpPos w a (t + 1) i ≠ bpPos w a t i :=
  bp_act_moves ha ((bp_good ha t).2 i) ((bp_good ha t).ne i) h hm

/-- The first robot on the way from `q` to `p`. -/
theorem bp_nbr (ha : CSAdmitted beaconProg w a) (t : ℕ) {q p : Fin w.k} (hqp : q ≠ p) :
    ∃ l, SeesOpaque (bpPos w a t) q l ∧
      (l = p ∨ Sbtw ℝ (bpPos w a t q) (bpPos w a t l) (bpPos w a t p)) := by
  have hi := (bp_good ha t).inj
  obtain ⟨l, hl, hs, hm⟩ :=
    Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV.exists_sees_on_segment _ hi q p hqp
  by_cases hlp : l = p
  · exact ⟨l, hs, Or.inl hlp⟩
  · exact ⟨l, hs, Or.inr ⟨mem_segment_iff_wbtw.1 hm, fun e => hl (hi e), fun e => hlp (hi e)⟩⟩

/-- An acting robot has a smaller colour than every farther robot in sight. -/
theorem bp_act_lt {t : ℕ} {q l : Fin w.k} (h : bpAct w a t q) (hs : SeesOpaque (bpPos w a t) q l)
    (hd : dist (bpPos w a t q) w.beacon < dist (bpPos w a t l) w.beacon) :
    bpCol w a t q + 1 ≤ bpCol w a t l := by
  obtain ⟨h1, h2⟩ := h.2.2 l (Or.inr hs)
  by_contra hn
  exact absurd (h2 (by omega)) (not_le.2 hd)

/-! ## Lines through `P*` -/

/-- On a ray from `P*` an acting robot has a smaller colour than every robot behind it, if colours
do not decrease outwards. -/
theorem bp_ray_act (ha : CSAdmitted beaconProg w a) {t : ℕ}
    (H : ∀ q p, Sbtw ℝ w.beacon (bpPos w a t q) (bpPos w a t p) → bpCol w a t q ≤ bpCol w a t p)
    {q p : Fin w.k} (h : Sbtw ℝ w.beacon (bpPos w a t q) (bpPos w a t p)) (hq : bpAct w a t q) :
    bpCol w a t q + 1 ≤ bpCol w a t p := by
  have hqp : q ≠ p := fun e => h.ne_right (by rw [e])
  obtain ⟨l, hs, hl⟩ := bp_nbr ha t hqp
  have h0 : dist w.beacon w.beacon ≤ dist (bpPos w a t q) w.beacon := by
    rw [dist_self]; exact dist_nonneg
  rcases hl with rfl | hl
  · exact bp_act_lt hq hs (bp_mid_lt h h0)
  · exact (bp_act_lt hq hs (bp_mid_lt (h.trans_right_left hl) h0)).trans (H _ _ (h.trans_right hl))

/-- On a ray from `P*` the colours do not decrease outwards. -/
theorem bp_ray (ha : CSAdmitted beaconProg w a) : ∀ (t : ℕ) (q p : Fin w.k),
    Sbtw ℝ w.beacon (bpPos w a t q) (bpPos w a t p) → bpCol w a t q ≤ bpCol w a t p
  | 0, _, _, _ => le_rfl
  | t + 1, q, p, h => by
    have h' := bp_back ha (Nat.le_succ t) (x := none) (y := some q) (z := some p) h
    have h1 := bp_col_succ_le (a := a) t p
    by_cases hq : bpAct w a t q
    · have := bp_ray_act ha (bp_ray ha t) h' hq
      rw [bp_col_act hq]; omega
    · rw [bp_col_idle hq]; exact (bp_ray ha t q p h').trans h1

/-- A first move leaves the line through `P*` and a robot that stands still. -/
theorem bp_tilt_run (ha : CSAdmitted beaconProg w a) {t : ℕ} {p q : Fin w.k}
    (h0 : bpCol w a t p = 0) (hp : bpPos w a (t + 1) p ≠ bpPos w a t p)
    (hq : bpPos w a (t + 1) q = bpPos w a t q)
    (hc : bpCr w.beacon (bpPos w a t q) (bpPos w a t p) = 0) :
    bpCr w.beacon (bpPos w a (t + 1) q) (bpPos w a (t + 1) p) ≠ 0 := by
  have hg := bp_good ha t
  obtain ⟨μ, Q, κ, hQ, h1, -, e, -⟩ := bp_move ha (hg.2 p) (hg.ne p)
  have hκ : 0 < κ := h1.lt_of_ne fun h => hp (by rw [e, ← h, zero_smul, add_zero])
  rw [hq]
  exact bp_tilt_break (hg.ne q) hc e hκ (hQ.tilt h0)

/-- While `b` makes its first move, no other robot on its line through `P*` moves, and `b` leaves
that line. -/
theorem bp_first_ray (ha : CSAdmitted beaconProg w a) {t : ℕ} {b q : Fin w.k} (hqb : q ≠ b)
    (h0 : bpCol w a t b = 0) (hb : bpPos w a (t + 1) b ≠ bpPos w a t b)
    (hc : bpCr w.beacon (bpPos w a t q) (bpPos w a t b) = 0) :
    bpPos w a (t + 1) q = bpPos w a t q ∧
      bpCr w.beacon (bpPos w a (t + 1) q) (bpPos w a (t + 1) b) ≠ 0 := by
  have hg := bp_good ha t
  have hbA := (bp_moved_act hb).1
  have hst : bpPos w a (t + 1) q = bpPos w a t q := by
    by_contra hq
    obtain ⟨hqA, hqI⟩ := bp_moved_act hq
    rcases bp_tri hc (hg.ne q).symm (fun e => hqb (hg.inj e)) (hg.ne b).symm with h | h | h
    · have := bp_ray_act ha (bp_ray ha t) h hqA
      omega
    · exact bp_outside ha t q b h
    · have h1 := bp_ray_act ha (bp_ray ha t) h hbA
      obtain ⟨s, hs, hsA, hs0⟩ := bp_act_at (a := a) (c := 0) (i := q) (t := t) (by omega)
      have hm := bp_act_moves' ha hsA fun hI => hqI (bp_immobile_mono (by omega) hI)
      have c1 := bp_col_mono (a := a) (show s + 1 ≤ t by omega) b
      have c2 := bp_col_succ_le (a := a) s b
      have hbs := (bp_rest (Nat.le_succ s) (show bpCol w a (s + 1) b = bpCol w a s b by omega)).1
      have hcs : bpCr w.beacon (bpPos w a s b) (bpPos w a s q) = 0 := by
        by_contra hne
        have := bp_keep_run ha hs.le (x := none) (y := some b) (z := some q) hne
        exact this (by rw [bpCr_swap]; exact neg_eq_zero.2 hc)
      have := bp_keep_run ha (show s + 1 ≤ t by omega) (x := none) (y := some b) (z := some q)
        (bp_tilt_run ha hs0 hm hbs hcs)
      exact this (by rw [bpCr_swap]; exact neg_eq_zero.2 hc)
  exact ⟨hst, bp_tilt_run ha h0 hb hst hc⟩

/-- If `b` makes its first move and stays on a line with `a'` and `m`, that line misses `P*`. -/
theorem bp_first_off (ha : CSAdmitted beaconProg w a) {t : ℕ} {a' m b : Fin w.k}
    (h0 : bpCol w a t b = 0) (hb : bpPos w a (t + 1) b ≠ bpPos w a t b)
    (h1 : Sbtw ℝ (bpPos w a (t + 1) a') (bpPos w a (t + 1) m) (bpPos w a (t + 1) b)) :
    bpCr (bpPos w a t a') (bpPos w a t b) w.beacon ≠ 0 := by
  intro hc
  have h := bp_back ha (Nat.le_succ t) (x := some a') (y := some m) (z := some b) h1
  have ham : a' ≠ m := fun e => h.left_ne (by rw [e])
  have hmb : m ≠ b := fun e => h.ne_right (by rw [e])
  have hab : a' ≠ b := fun e => h.left_ne_right (by rw [e])
  have hg := bp_good ha t
  have hl := ((bp_sbtw_iff _ _ _).1 h).1
  change bpCr (bpPos w a t a') (bpPos w a t m) (bpPos w a t b) = 0 at hl
  have ca : bpCr w.beacon (bpPos w a t a') (bpPos w a t b) = 0 := by rw [← bpCr_rot]; exact hc
  have cm : bpCr w.beacon (bpPos w a t m) (bpPos w a t b) = 0 := by
    have : bpCr (bpPos w a t b) w.beacon (bpPos w a t m) = 0 :=
      bp_col_trans (x := bpPos w a t b) (y := bpPos w a t a') (fun e => hab (hg.inj e.symm))
        (by simp only [bpCr] at hc ⊢; linear_combination -hc)
        (by simp only [bpCr] at hl ⊢; linear_combination hl)
    simp only [bpCr] at this ⊢; linear_combination this
  obtain ⟨sa, -⟩ := bp_first_ray ha hab h0 hb ca
  obtain ⟨sm, hne⟩ := bp_first_ray ha hmb h0 hb cm
  apply hne
  have hl' := ((bp_sbtw_iff _ _ _).1 h1).1
  rw [sa, sm] at hl'
  rw [sm]
  have : bpCr (bpPos w a t m) w.beacon (bpPos w a (t + 1) b) = 0 := by
    refine bp_col_trans (x := bpPos w a t m) (y := bpPos w a t a') (fun e => ham (hg.inj e.symm))
      ?_ ?_
    · have : bpCr (bpPos w a t a') w.beacon (bpPos w a t m) = 0 :=
        bp_col_trans (x := bpPos w a t a') (y := bpPos w a t b) (fun e => hab (hg.inj e)) hc
          (by rw [bpCr_swap, hl, neg_zero])
      rwa [bpCr_rot] at this
    · simp only [bpCr] at hl' ⊢; linear_combination -hl'
  simp only [bpCr] at this ⊢; linear_combination -this

/-! ## Lines that miss `P*` -/

/-- If an end of a line that misses `P*` moves and the middle robot does not, the line is broken. -/
theorem bp_side_run (ha : CSAdmitted beaconProg w a) {t : ℕ} {x m b : Fin w.k}
    (h : Sbtw ℝ (bpPos w a t x) (bpPos w a t m) (bpPos w a t b))
    (hoff : bpCr (bpPos w a t x) (bpPos w a t b) w.beacon ≠ 0)
    (hm : bpPos w a (t + 1) m = bpPos w a t m) (hb : bpPos w a (t + 1) b ≠ bpPos w a t b) :
    ¬ Sbtw ℝ (bpPos w a (t + 1) x) (bpPos w a (t + 1) m) (bpPos w a (t + 1) b) := by
  have hg := bp_good ha t
  obtain ⟨μ, Q, κ, hQ, h1, -, e, -⟩ := bp_move ha (hg.2 x) (hg.ne x)
  obtain ⟨μ', Q', κ', hQ', h1', -, e', -⟩ := bp_move ha (hg.2 b) (hg.ne b)
  have hκ : 0 < κ' := h1'.lt_of_ne fun h => hb (by rw [e', ← h, zero_smul, add_zero])
  have hoff' : bpCr (bpPos w a t b) (bpPos w a t x) w.beacon ≠ 0 := fun h =>
    hoff (by simp only [bpCr] at h ⊢; linear_combination -h)
  have hQ2 := bp_aim_near hg hQ' x hoff'
  rw [show bpAlt (bpPos w a t b) (bpPos w a t x) w.beacon =
    bpAlt (bpPos w a t x) (bpPos w a t b) w.beacon by rw [← bpAlt_swap, bpAlt_rot]] at hQ2
  rw [hm]
  exact bp_side_break h hoff e e' h1 hκ (bp_aim_near hg hQ b hoff) hQ2

/-- **Who is behind has moved more.**  Let `m` and `b` keep colour 0 up to time `t`, let `x` in
the direction of `b` (or `b` itself) also stand still and be no farther from `P*` than `m`.  Then
up to time `t` the colours do not decrease along the line from `m` away from `b`, and an acting
robot has a smaller colour than every robot behind it. -/
theorem bp_line (ha : CSAdmitted beaconProg w a) {t : ℕ} {m b x : Fin w.k}
    (hx : ∀ s ≤ t, (x = b ∨ Sbtw ℝ (bpPos w a s m) (bpPos w a s x) (bpPos w a s b)) ∧
      dist (bpPos w a s x) w.beacon ≤ dist (bpPos w a s m) w.beacon) :
    ∀ s ≤ t, ∀ q p, (q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q)) →
      Sbtw ℝ (bpPos w a s b) (bpPos w a s q) (bpPos w a s p) →
      bpCol w a s q ≤ bpCol w a s p ∧ (bpAct w a s q → bpCol w a s q + 1 ≤ bpCol w a s p) := by
  -- distances grow outwards
  have D0 : ∀ s ≤ t, ∀ p, Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s p) →
      dist (bpPos w a s m) w.beacon < dist (bpPos w a s p) w.beacon := by
    intro s hs p h
    obtain ⟨h1, h2⟩ := hx s hs
    rcases h1 with rfl | h1
    · exact bp_mid_lt h h2
    · exact bp_mid_lt (h.trans_left_right h1.symm) h2
  have D : ∀ s ≤ t, ∀ q p, (q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q)) →
      Sbtw ℝ (bpPos w a s b) (bpPos w a s q) (bpPos w a s p) →
      dist (bpPos w a s q) w.beacon < dist (bpPos w a s p) w.beacon := by
    rintro s hs q p (rfl | hq) h
    · exact D0 s hs p h
    · exact bp_mid_lt (h.trans_left_right hq) (D0 s hs q hq).le
  have S : ∀ s ≤ t, (∀ q p, (q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q)) →
      Sbtw ℝ (bpPos w a s b) (bpPos w a s q) (bpPos w a s p) → bpCol w a s q ≤ bpCol w a s p) →
      ∀ q p, (q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q)) →
      Sbtw ℝ (bpPos w a s b) (bpPos w a s q) (bpPos w a s p) →
      bpAct w a s q → bpCol w a s q + 1 ≤ bpCol w a s p := by
    intro s hs H q p hq h hA
    have hqp : q ≠ p := fun e => h.ne_right (by rw [e])
    obtain ⟨l, hl, hlp⟩ := bp_nbr ha s hqp
    rcases hlp with rfl | hlp
    · exact bp_act_lt hA hl (D s hs _ _ hq h)
    · have h1 := h.trans_right_left hlp
      refine (bp_act_lt hA hl (D s hs _ _ hq h1)).trans (H l p (Or.inr ?_) (h.trans_right hlp))
      rcases hq with rfl | hq
      · exact h1
      · exact h1.trans_left hq
  have W : ∀ s ≤ t, ∀ q p, (q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q)) →
      Sbtw ℝ (bpPos w a s b) (bpPos w a s q) (bpPos w a s p) → bpCol w a s q ≤ bpCol w a s p := by
    intro s
    induction s with
    | zero => intro _ q p _ _; exact le_rfl
    | succ s ih =>
      intro hs q p hq h
      have hs' : s ≤ t := by omega
      have h' := bp_back ha (Nat.le_succ s) (x := some b) (y := some q) (z := some p) h
      have hq' : q = m ∨ Sbtw ℝ (bpPos w a s b) (bpPos w a s m) (bpPos w a s q) :=
        hq.imp id fun hq => bp_back ha (Nat.le_succ s) (x := some b) (y := some m) (z := some q) hq
      have h1 := bp_col_succ_le (a := a) s p
      by_cases hA : bpAct w a s q
      · have := S s hs' (ih hs') q p hq' h' hA
        rw [bp_col_act hA]; omega
      · rw [bp_col_idle hA]; exact (ih hs' q p hq' h').trans h1
  exact fun s hs q p hq h => ⟨W s hs q p hq h, S s hs (W s hs) q p hq h⟩

/-- While `m` and `b` have colour 0, no robot between them acts. -/
theorem bp_between_rest (ha : CSAdmitted beaconProg w a) {t : ℕ} {m b : Fin w.k}
    (hm : bpCol w a t m = 0) (hb : bpCol w a t b = 0) :
    ∀ s ≤ t, ∀ z, Sbtw ℝ (bpPos w a s m) (bpPos w a s z) (bpPos w a s b) →
      bpCol w a s z = 0 ∧ ¬ bpAct w a s z := by
  have N : ∀ s ≤ t, (∀ z, Sbtw ℝ (bpPos w a s m) (bpPos w a s z) (bpPos w a s b) →
      bpCol w a s z = 0) → ∀ z, Sbtw ℝ (bpPos w a s m) (bpPos w a s z) (bpPos w a s b) →
      ¬ bpAct w a s z := by
    intro s hs C z h hA
    have cm := bp_col_mono (a := a) hs m
    have cb := bp_col_mono (a := a) hs b
    have hz := C z h
    obtain ⟨l₁, s₁, h₁⟩ := bp_nbr ha s (q := z) (p := m) fun e => h.ne_left (by rw [e])
    obtain ⟨l₂, s₂, h₂⟩ := bp_nbr ha s (q := z) (p := b) fun e => h.ne_right (by rw [e])
    have c₁ : bpCol w a s l₁ = 0 := by
      rcases h₁ with rfl | h₁
      · omega
      · exact C _ (h.trans_left h₁.symm)
    have c₂ : bpCol w a s l₂ = 0 := by
      rcases h₂ with rfl | h₂
      · omega
      · exact C _ (h.trans_right h₂)
    have h3 : Sbtw ℝ (bpPos w a s l₁) (bpPos w a s z) (bpPos w a s b) := by
      rcases h₁ with rfl | h₁
      · exact h
      · exact h.trans_left_right h₁.symm
    have h4 : Sbtw ℝ (bpPos w a s l₁) (bpPos w a s z) (bpPos w a s l₂) := by
      rcases h₂ with rfl | h₂
      · exact h3
      · exact h3.trans_right_left h₂
    have d₁ := (hA.2.2 l₁ (Or.inr s₁)).2 (by omega)
    have d₂ := (hA.2.2 l₂ (Or.inr s₂)).2 (by omega)
    exact absurd (bp_mid_lt h4 d₁) (not_lt.2 d₂)
  have C : ∀ s ≤ t, ∀ z, Sbtw ℝ (bpPos w a s m) (bpPos w a s z) (bpPos w a s b) →
      bpCol w a s z = 0 := by
    intro s
    induction s with
    | zero => intro _ z _; rfl
    | succ s ih =>
      intro hs z h
      have h' := bp_back ha (Nat.le_succ s) (x := some m) (y := some z) (z := some b) h
      rw [bp_col_idle (N s (by omega) (ih (by omega)) z h')]
      exact ih (by omega) z h'
  exact fun s hs z h => ⟨C s hs z h, N s hs (C s hs) z h⟩

/-- If no robot is between two robots, they see each other. -/
theorem bp_sees_of {t : ℕ} (hi : Function.Injective (bpPos w a t)) {i j : Fin w.k}
    (h : ∀ z, ¬ Sbtw ℝ (bpPos w a t i) (bpPos w a t z) (bpPos w a t j)) :
    SeesOpaque (bpPos w a t) i j := fun l hli hlj hl =>
  h l ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ _ _ hl), fun e => hli (hi e),
    fun e => hlj (hi e)⟩

/-- **Final sight** (Lemma 20 repaired).  A robot that has made its three moves and is still mobile
is not at the end of a line of three robots. -/
theorem bp_sight (ha : CSAdmitted beaconProg w a) {T : ℕ} {x m b : Fin w.k}
    (h3 : bpCol w a T b = 3) (hmob : ¬ a.faults.Immobile T b) :
    ¬ Sbtw ℝ (bpPos w a T x) (bpPos w a T m) (bpPos w a T b) := by
  intro hT
  have S : ∀ s ≤ T, Sbtw ℝ (bpPos w a s x) (bpPos w a s m) (bpPos w a s b) := fun s hs =>
    bp_back ha hs (x := some x) (y := some m) (z := some b) hT
  -- the three moves of `b`
  obtain ⟨t₁, l₁, A₁, c₁⟩ := bp_act_at (a := a) (c := 0) (i := b) (t := T) (by omega)
  obtain ⟨t₂, l₂, A₂, c₂⟩ := bp_act_at (a := a) (c := 1) (i := b) (t := T) (by omega)
  obtain ⟨t₃, l₃, A₃, c₃⟩ := bp_act_at (a := a) (c := 2) (i := b) (t := T) (by omega)
  have M : ∀ t < T, bpAct w a t b → bpPos w a (t + 1) b ≠ bpPos w a t b := fun t ht hA =>
    bp_act_moves' ha hA fun hI => hmob (bp_immobile_mono (by omega) hI)
  have o₁ : t₁ < t₂ := by
    by_contra hn; have := bp_col_mono (a := a) (not_lt.1 hn) b; omega
  have o₂ : t₂ < t₃ := by
    by_contra hn; have := bp_col_mono (a := a) (not_lt.1 hn) b; omega
  -- the line misses `P*`
  have off₁ := bp_first_off ha c₁ (M t₁ l₁ A₁) (S (t₁ + 1) l₁)
  have off : ∀ s, t₁ ≤ s → bpCr (bpPos w a s x) (bpPos w a s b) w.beacon ≠ 0 := fun s hs =>
    bp_keep_run ha hs (x := some x) (y := some b) (z := none) off₁
  -- `m` moves whenever `b` does
  have mm : ∀ t, t₁ ≤ t → t < T → bpAct w a t b → bpPos w a (t + 1) m ≠ bpPos w a t m :=
    fun t h1 h2 hA hst => bp_side_run ha (S t h2.le) (off t h1) hst (M t h2 hA) (S (t + 1) h2)
  have m₁ := mm t₁ le_rfl l₁ A₁
  have m₂ := mm t₂ o₁.le l₂ A₂
  have m₃ := mm t₃ (o₁.trans o₂).le l₃ A₃
  have B₁ := (bp_moved_act m₁).1
  have B₂ := (bp_moved_act m₂).1
  have B₃ := (bp_moved_act m₃).1
  have e₁ := bp_col_act B₁
  have e₂ := bp_col_act B₂
  have e₃ := B₃.2.1
  have g₁ := bp_col_mono (a := a) (show t₁ + 1 ≤ t₂ by omega) m
  have g₂ := bp_col_mono (a := a) (show t₂ + 1 ≤ t₃ by omega) m
  have k₁ : bpCol w a t₁ m = 0 := by omega
  have k₂ : bpCol w a t₂ m = 1 := by omega
  have k₃ : bpCol w a t₃ m = 2 := by omega
  have R := bp_between_rest ha k₁ c₁
  have offm : bpCr (bpPos w a t₁ m) (bpPos w a t₁ b) w.beacon ≠ 0 := by
    intro hc
    have hl := ((bp_sbtw_iff _ _ _).1 (S t₁ l₁.le)).1
    apply off₁
    have hbm : bpPos w a t₁ b ≠ bpPos w a t₁ m := (S t₁ l₁.le).right_ne
    have : bpCr (bpPos w a t₁ b) w.beacon (bpPos w a t₁ x) = 0 :=
      bp_col_trans hbm (by simp only [bpCr] at hc ⊢; linear_combination -hc)
        (by simp only [bpCr] at hl ⊢; linear_combination -hl)
    simp only [bpCr] at this ⊢; linear_combination this
  -- after `t₁` nobody is between `m` and `b`
  have E : ∀ s, t₁ < s → ∀ z, ¬ Sbtw ℝ (bpPos w a s m) (bpPos w a s z) (bpPos w a s b) := by
    intro s hs z h
    have h1 := bp_back ha (show t₁ + 1 ≤ s from hs) (x := some m) (y := some z) (z := some b) h
    have h0 := bp_back ha hs.le (x := some m) (y := some z) (z := some b) h
    exact bp_side_run ha h0 offm (bp_pos_idle fun hc => (R t₁ le_rfl z h0).2 hc.1)
      (M t₁ l₁ A₁) h1
  -- so they are tied when they act together again
  have tie : ∀ s, t₁ < s → bpAct w a s b → bpAct w a s m → bpCol w a s m = bpCol w a s b →
      dist (bpPos w a s m) w.beacon = dist (bpPos w a s b) w.beacon := by
    intro s hs h1 h2 hc
    have hi := (bp_good ha s).inj
    refine le_antisymm ((h1.2.2 m (Or.inr (bp_sees_of hi fun z h => E s hs z h.symm))).2 hc)
      ((h2.2.2 b (Or.inr (bp_sees_of hi (E s hs)))).2 hc.symm)
  have T₂ := tie t₂ o₁ A₂ B₂ (by omega)
  have T₃ := tie t₃ (o₁.trans o₂) A₃ B₃ (by omega)
  -- `x` is immobile: it acted alone before `t₁`
  have hbm : m ≠ b := fun e => (S t₁ l₁.le).ne_right (by rw [e])
  obtain ⟨y, sy, hy⟩ := bp_nbr ha t₁ hbm
  have cy : bpCol w a t₁ y = 0 := by
    rcases hy with rfl | hy
    · exact c₁
    · exact (R t₁ le_rfl y hy).1
  have dy := (B₁.2.2 y (Or.inr sy)).2 (by omega)
  have still : ∀ z, bpCol w a t₁ z = 0 → ∀ s ≤ t₁, bpPos w a t₁ z = bpPos w a s z := by
    intro z hz s hs
    have := bp_col_mono (a := a) hs z
    exact (bp_rest hs (by omega)).1
  have L := (bp_line ha (t := t₁) (m := m) (b := b) (x := y) (fun s hs => by
    rw [← still y cy s hs, ← still m k₁ s hs, ← still b c₁ s hs]; exact ⟨hy, dy⟩) t₁ le_rfl m x
    (Or.inl rfl) (S t₁ l₁.le).symm).2 B₁
  obtain ⟨r, lr, Ar, cr⟩ := bp_act_at (a := a) (c := 0) (i := x) (t := t₁) (by omega)
  have hI : a.faults.Immobile (r + 1) x := by
    by_contra hI
    have hr' : r + 1 ≤ t₁ := lr
    have offr : bpCr (bpPos w a r b) (bpPos w a r x) w.beacon ≠ 0 := by
      intro hc
      have hl := ((bp_sbtw_iff _ _ _).1 (S r (by omega))).1
      have : bpCr (bpPos w a r b) (bpPos w a r m) w.beacon = 0 :=
        bp_col_trans (S r (by omega)).left_ne_right.symm
          (by simp only [bpCr] at hl ⊢; linear_combination hl) hc
      rw [← still b c₁ r lr.le, ← still m k₁ r lr.le] at this
      apply offm
      simp only [bpCr] at this ⊢; linear_combination -this
    exact bp_side_run ha (S r (by omega)).symm offr
      ((still m k₁ _ hr').symm.trans (still m k₁ r lr.le)) (bp_act_moves' ha Ar hI)
      (S (r + 1) (by omega)).symm
  have hx : bpPos w a (t₂ + 1) x = bpPos w a t₂ x :=
    bp_pos_idle fun hc => hc.2 (bp_immobile_mono (by omega) hI)
  -- the tie at `t₂` cannot be repeated at `t₃`
  have hg := bp_good ha t₂
  obtain ⟨μ, Q, κ, hQ, q1, q2, e, -⟩ := bp_move ha (hg.2 m) (hg.ne m)
  obtain ⟨μ', Q', κ', hQ', q1', q2', e', -⟩ := bp_move ha (hg.2 b) (hg.ne b)
  have hκ : 0 < κ := q1.lt_of_ne fun h => m₂ (by rw [e, ← h, zero_smul, add_zero])
  rw [hQ.radial (by omega)] at e
  rw [hQ'.radial (by omega)] at e'
  have pm := (bp_rest (a := a) (i := m) (show t₂ + 1 ≤ t₃ by omega) (by omega)).1
  have cb := bp_col_act A₂
  have pb := (bp_rest (a := a) (i := b) (show t₂ + 1 ≤ t₃ by omega) (by omega)).1
  rw [pm, pb] at T₃
  have hoff := bp_keep_run ha o₁.le (x := some m) (y := some b) (z := none) offm
  have hf := bp_tie_break ((bp_sbtw_iff _ _ _).1 (S t₂ l₂.le)).1 hoff e e' hκ q2 q2' T₂ T₃
  rw [← hx] at hf
  exact hf ((bp_sbtw_iff _ _ _).1 (S (t₂ + 1) l₂)).1

/-! ## Progress and termination -/

/-- If nobody acts in the rounds `s, …, r - 1`, nothing changes. -/
theorem bp_quiet {s r : ℕ} (hsr : s ≤ r) (h : ∀ t, s ≤ t → t < r → ∀ i, ¬ bpAct w a t i) :
    bpCol w a r = bpCol w a s ∧ bpPos w a r = bpPos w a s := by
  induction r, hsr using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ r hr ih =>
    obtain ⟨h1, h2⟩ := ih fun t h1 h2 => h t h1 (by omega)
    have hn := h r hr (Nat.lt_succ_self r)
    exact ⟨(funext fun i => bp_col_idle (hn i)).trans h1,
      (funext fun i => bp_pos_idle fun hc => hn i hc.1).trans h2⟩

/-- In every epoch some robot acts, unless all colours are 3 (Lemma 22 repaired). -/
theorem bp_epoch {s u : ℕ} (h : RoundEpoch a.active s u) :
    (∀ i, bpCol w a u i = 3) ∨ ∑ i, bpCol w a s i + 1 ≤ ∑ i, bpCol w a u i := by
  by_cases hA : ∃ r, s ≤ r ∧ r < u ∧ ∃ i, bpAct w a r i
  · obtain ⟨r, h1, h2, i, hi⟩ := hA
    refine Or.inr (Nat.succ_le_of_lt (Finset.sum_lt_sum
      (fun j _ => bp_col_mono (h1.trans h2.le) j) ⟨i, Finset.mem_univ i, ?_⟩))
    have e1 := bp_col_mono (a := a) h1 i
    have e2 := bp_col_act hi
    have e3 := bp_col_mono (a := a) (show r + 1 ≤ u from h2) i
    omega
  · left
    have hq : ∀ t, s ≤ t → t < u → ∀ i, ¬ bpAct w a t i := fun t h1 h2 i hi =>
      hA ⟨t, h1, h2, i, hi⟩
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    rw [(bp_quiet h.1 hq).1] at hj
    obtain ⟨i₀, -, h0⟩ := Finset.exists_min_image Finset.univ (bpCol w a s) ⟨j, Finset.mem_univ j⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => bpCol w a s i = bpCol w a s i₀)
      (fun i => dist (bpPos w a s i) w.beacon) ⟨i₀, by simp⟩
    have hi' := (Finset.mem_filter.1 hi).2
    obtain ⟨r, h1, h2, hr⟩ := h.2 i
    obtain ⟨q1, q2⟩ := bp_quiet h1 fun t h3 h4 => hq t h3 (h4.trans h2)
    refine hq r h1 h2 i ⟨hr, ?_, fun l _ => ?_⟩
    · have := h0 j (Finset.mem_univ j)
      have := bp_col_le (a := a) s j
      rw [q1]; omega
    · rw [q1, q2]
      refine ⟨by rw [hi']; exact h0 l (Finset.mem_univ l), fun e => ?_⟩
      exact hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ l, e.trans hi'⟩)

/-- `m` epochs raise the sum of the colours by `m`, unless all colours are 3. -/
theorem bp_epochs : ∀ {m s t : ℕ}, EpochsBetween a.active m s t →
    (∀ i, bpCol w a t i = 3) ∨ ∑ i, bpCol w a s i + m ≤ ∑ i, bpCol w a t i
  | 0, _, _, h => Or.inr ((add_zero _).trans_le (Finset.sum_le_sum fun i _ => bp_col_mono h i))
  | m + 1, s, t, ⟨u, hu, h⟩ => by
    rcases bp_epoch hu with h1 | h1
    · left; intro i
      have := bp_col_mono (a := a) h.le i
      have := bp_col_le (a := a) t i
      have := h1 i
      omega
    · rcases bp_epochs h with h2 | h2
      · exact Or.inl h2
      · right; omega

/-- The last of several epochs, split off. -/
theorem bp_last_epoch {k : ℕ} {σ : ℕ → Set (Fin k)} : ∀ {m s t : ℕ},
    EpochsBetween σ (m + 1) s t → ∃ u v, EpochsBetween σ m s u ∧ RoundEpoch σ u v ∧ v ≤ t
  | 0, s, _, ⟨u, hu, h⟩ => ⟨s, u, le_rfl, hu, h⟩
  | _ + 1, _, _, ⟨u, hu, h⟩ => by
    obtain ⟨u', v, h1, h2, h3⟩ := bp_last_epoch h
    exact ⟨u', v, ⟨u, hu, h1⟩, h2, h3⟩

/-- Termination is permanent. -/
theorem bp_halted_mono {s t : ℕ} (hst : s ≤ t) {i : Fin w.k}
    (h : (csRun beaconProg w a s).halted i) : (csRun beaconProg w a t).halted i := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact Or.inl ih

end Run

/-! ## The obligations -/

/-- Lemma 21: in every round the paths of two robots are disjoint. -/
def DisjointPathsStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ t i j, i ≠ j → Disjoint (segment ℝ (bpPos w a t i) (bpPos w a (t + 1) i))
    (segment ℝ (bpPos w a t j) (bpPos w a (t + 1) j))

/-- Lemma 23: no robot overspends its budget. -/
def BudgetStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ t i, 0 ≤ bpLeft w a t i

/-- Lemma 22: after `3k` epochs every robot, faulty or not, has the last colour. -/
def ProgressStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ T, EpochsBetween a.active (3 * w.k) 0 T → ∀ i, bpCol w a T i = 3

/-- Termination (p. 15): one epoch after all robots have the last colour, all have terminated. -/
def TerminationStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ u v, (∀ i, bpCol w a u i = 3) → RoundEpoch a.active u v → ∀ T ≥ v, ∀ i,
    (csRun beaconProg w a T).halted i

/-- Lemma 20: once all robots have the last colour, every mobile robot sees every other robot. -/
def FinalSightStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ T, (∀ i, bpCol w a T i = 3) → ∀ i, ¬ a.faults.Immobile T i →
    ∀ j, j ≠ i → SeesOpaque (bpPos w a T) i j

/-- Lemma 10, sharper: every robot moves at most three times. -/
def MovesStmt : Prop := ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted beaconProg w a →
  ∀ i, {t | bpPos w a (t + 1) i ≠ bpPos w a t i}.encard ≤ 3

/-- **The assembly**: the six obligations give [Shukla2026BudgetConstrained] Theorem 1 as stated in
`shuklaTheorem1`, with four colours and `3k + 1` epochs. -/
theorem theorem1_of_obligations (hD : DisjointPathsStmt) (hB : BudgetStmt) (hP : ProgressStmt)
    (hT : TerminationStmt) (hS : FinalSightStmt) (hM : MovesStmt) : shuklaTheorem1 := by
  have key : ∀ w, CSTimeBound beaconProg w (3 * w.k + 1) := by
    intro w a ha T hE
    obtain ⟨u, v, h1, h2, h3⟩ := bp_last_epoch hE
    have hu := hP w a ha u h1
    have hall : ∀ i, bpCol w a T i = 3 := fun i => by
      have := bp_col_mono (a := a) (h2.1.trans h3) i
      have := bp_col_le (a := a) T i
      have := hu i
      omega
    exact ⟨hD w a ha, hB w a ha, hT w a ha u v hu h2 T h3, hS w a ha T hall⟩
  refine ⟨beaconProg, by show 4 ≤ 12; norm_num, fun w a ha => ?_, ⟨3, fun w => ?_⟩,
    fun w a ha i => (hM w a ha i).trans (by norm_num)⟩
  · obtain ⟨T, hE⟩ := exists_epochsBetween (σ := a.active) (fun i t => ha.2.1 i t) (3 * w.k + 1) 0
    exact ⟨T, key w a ha T hE⟩
  · exact ⟨3 * w.k + 1, by omega, key w⟩

/-! ## The obligations proved -/

/-- Paths are disjoint in every round. -/
theorem disjointPaths : DisjointPathsStmt := by
  intro w a ha t i j hij
  have hs := (bp_small ha (bp_good ha t)).1
  have h1 := hs (some i) (some j) (by simpa using hij)
  have h2 := hs (some j) (some i) (by simpa using hij.symm)
  change dist (bpPos w a (t + 1) i) (bpPos w a t i) ≤ dist (bpPos w a t i) (bpPos w a t j) / 64
    at h1
  change dist (bpPos w a (t + 1) j) (bpPos w a t j) ≤ dist (bpPos w a t j) (bpPos w a t i) / 64
    at h2
  have hpos : 0 < dist (bpPos w a t i) (bpPos w a t j) :=
    dist_pos.2 fun e => hij ((bp_good ha t).inj e)
  rw [Set.disjoint_left]
  intro x hx hy
  have g1 := dist_add_dist_of_mem_segment hx
  have g2 := dist_add_dist_of_mem_segment hy
  have g3 : 0 ≤ dist x (bpPos w a (t + 1) i) := dist_nonneg
  have g4 : 0 ≤ dist x (bpPos w a (t + 1) j) := dist_nonneg
  have g5 := dist_triangle (bpPos w a t i) x (bpPos w a t j)
  rw [dist_comm x (bpPos w a t j)] at g5
  rw [dist_comm] at h1 h2
  rw [dist_comm (bpPos w a t j) (bpPos w a t i)] at h2
  linarith

/-- The budget is kept. -/
theorem budget : BudgetStmt := fun _ _ ha t i => ((bp_good ha t).2 i).le

/-- All robots have the last colour after `3k` epochs. -/
theorem progress : ProgressStmt := by
  intro w a _ T hE
  rcases bp_epochs hE with h | h
  · exact h
  · by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hlt : ∑ i, bpCol w a T i < ∑ _i : Fin w.k, 3 :=
      Finset.sum_lt_sum (fun i _ => bp_col_le T i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (bp_col_le T j) hj⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega

/-- All robots terminate one epoch later. -/
theorem termination : TerminationStmt := by
  intro w a _ u v hu hE T hT i
  obtain ⟨r, h1, h2, h3⟩ := hE.2 i
  have hc : bpCol w a r i = 3 := by
    have := bp_col_mono (a := a) h1 i
    have := bp_col_le (a := a) r i
    have := hu i
    omega
  exact bp_halted_mono (show r + 1 ≤ T by omega) (Or.inr ⟨h3, (bp_halt_iff r _ i).2 hc⟩)

/-- Final sight, from `bp_sight`. -/
theorem finalSight : FinalSightStmt := by
  intro w a ha T hall i hi j _
  refine bp_sees_of (bp_good ha T).inj fun z h => ?_
  exact bp_sight ha (hall i) hi h.symm

/-- At most three moves, one for each colour below 3. -/
theorem moves : MovesStmt := by
  intro w a _ i
  have hm : Set.MapsTo (fun t => bpCol w a t i) {t | bpPos w a (t + 1) i ≠ bpPos w a t i}
      (Finset.range 3 : Set ℕ) := fun t ht => by
    simpa using (bp_moved_act ht).1.2.1
  have hinj : Set.InjOn (fun t => bpCol w a t i) {t | bpPos w a (t + 1) i ≠ bpPos w a t i} := by
    intro t ht t' ht' e
    have h1 := bp_col_act (bp_moved_act ht).1
    have h2 := bp_col_act (bp_moved_act ht').1
    dsimp only at e
    rcases lt_trichotomy t t' with h | h | h
    · have := bp_col_mono (a := a) (show t + 1 ≤ t' from h) i; omega
    · exact h
    · have := bp_col_mono (a := a) (show t' + 1 ≤ t from h) i; omega
  refine (Set.encard_le_encard_of_injOn hm hinj).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact le_rfl

/-- **[Shukla2026BudgetConstrained] Theorem 1, p. 20, as stated in `shuklaTheorem1`**, by the
program `beaconProg` (ours): four colours, `3k + 1` epochs, at most three moves per robot. -/
theorem shukla_theorem1 : shuklaTheorem1 :=
  theorem1_of_obligations disjointPaths budget progress termination finalSight moves

end

end MobilityMatters.Survey.MutualVisibility.CrashSsync
