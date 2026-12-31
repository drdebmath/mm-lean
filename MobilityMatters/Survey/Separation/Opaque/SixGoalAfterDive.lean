module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalDives

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, after the first dive

Hub task #7642 (continues #7633), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the
step from the circle into the disc, here called a dive, is our version of stage 5).

**PARTIAL.  Item (1) of the task is proved, and the bound is ONE: from a round with one robot `z` outside the disc and the three others on the circle, at most one robot dives, once, in the whole time the ends rest; so after the first dive
there is no other.**  This holds for every choice and all colours, so also for ends of one colour and a second colour in the team, and `z` may move.  In all this time `z` stays outside, the three others stay in the disc, and one robot moves
at most 16 times outside.
A state with one robot loose is covered only if it comes from a dive out of a round with three on the circle (a Start window).  **Item (2), the bounds of `sixGoalComeBack_threeIns` and `_outAll` without `SixGoalComeBackPlain`, is proved only from such rounds; from ANY start it stays OPEN.**  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row
is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, and every robot has its view as it is or turned over (`s i = ±1`).  "The circle" is the circle over the ends, "the disc" its closed disc.
"Rational" is `FiveSingleBlindRat`: the angle of the place on the circle is a rational multiple of `π`.  "Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside the disc.  "Dive": on the circle in a round and loose after it.
"Start window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `u` (the ends are level, all others strictly lower and between their columns), the ends rest from `u` to `T`, `z` is between
the ends, in the round `u` it is outside the disc, and the three others are on the circle.  "One" (`SixGoalComeBackOne`): these places in one configuration.  "Near", "Two": `SixGoalComeBackNear`, `SixGoalComeBackTwo` (two robots are on
irrational places, or as good as that).  "Base" (`SixGoalAfterDiveBase`): the round of the first dive.  "In" (`SixGoalAfterDiveIn`): the state while the diver `d` is loose.  "Kept" (`SixGoalAfterDiveKept`): one of the two others,
`x`, `y`, is at its old place, or it has moved once and is on an irrational place.  "Wait" (`SixGoalAfterDiveWait`): `d` is back on the circle, on an irrational place, and `x`, `y` have not moved.

| source | Lean name | status |
|---|---|---|
| **(1) at most one dive while the ends rest**, all robots and all rounds together | `sixGoalAfterDive_oneDive`, `sixGoalAfterDiveDives` | PROVED, hypotheses: Start window |
| **(1) after the first dive no other**; nobody but the first diver is loose; `z` stays outside, the others in the disc | `sixGoalAfterDive_noDive` | PROVED, hypotheses: Start window with `u = t`, `t < T`, and in the round `t + 1` the robot `i` is loose |
| **`z` never comes in and nobody leaves the disc**, whoever dives | `sixGoalAfterDive_places` | PROVED, hypotheses: Start window, `u ≤ t ≤ T` |
| (2) for a Start window, without `SixGoalComeBackPlain`: no way in, and at most 16 moves of one robot outside | `sixGoalAfterDive_counts` | PROVED, hypotheses: Start window, `u ≤ T`, `j` between the ends |
| (2) from any start, for ends of one colour and a second colour | no name | OPEN |
| the round of the first dive leads to In | `sixGoalAfterDive_first`, `sixGoalAfterDive_firstKept` | PROVED, hypotheses: `Chooser χ`, Round; `_first`: One, four robots between the ends, `Pair (-1)` and the ends at rest after the round, `d` leaves the circle; `_firstKept`: Base, `d` does not see `z`, its step to the side is short |
| one round of In, of Wait, and of both and Two | `SixGoalAfterDiveIn.next`, `SixGoalAfterDiveWait.next`, `SixGoalAfterDiveState.next` | PROVED, hypotheses: Base, the state (Wait with One), four robots between the ends, `Chooser χ`, Round, distinct positions and `Pair (-1)` after the round, the ends rest |
| the run: one round, after a dive, and from the start | `sixGoalAfterDive_step`, `sixGoalAfterDive_run`, `sixGoalAfterDive_phase`, `SixGoalAfterDivePhase.places` | PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)`, the ends rest; `_run`: Base and the state; `_phase`: One in the round `u`; `.places`: the phase |
| In: `d` is the highest of the four, and the only one that is loose | `.highX`, `.high`, `.only`, `.out`, `.onX` | PROVED, hypotheses: Base, In (`.onX`: In) |
| In: who sees whom | `.seesEnd`, `.seesXY`, `.seesDX`, `.seesXZ` | PROVED, hypotheses: Base, In, distinct positions; `.seesEnd`: the robot is in the disc; `.seesXZ`: `x` is at its old place |
| In: the moves of `z` (none), of `d` and of `x` | `.restZ`, `.moveD`, `.moveX`, `.flatX`, `.columnXY`, `.columnX`, `.keptX`, `.landOff` | PROVED, hypotheses: Base, In, and where a round is made `Chooser χ`, Round; `.restZ`: four robots between the ends; `.landOff`: `d` moves, `x` and `y` are at their old places after the round, distinct positions after |
| **the dive**: the diver and all it sees between the ends are nearer than `4 / (5 m)` radii to the middle column, `m` the number of colours; it ends at most `1 - 1 / m` radii from the centre, off the lines through its old place | `sixGoalAfterDive_plane`, `sixGoalAfterDive_frame`, `sixGoalAfterDive_column` | PROVED, hypotheses: `_plane`: `Pair`, distinct positions, turned or not, the robot is on the circle, sees both ends and nobody between them off the circle; the others in the statements |
| estimates on the unit circle, two facts on lines | `sixGoalAfterDive_unit...`, `sixGoalAfterDive_lines` | PROVED, hypotheses in the statements |
| the two others changed over; less deep is higher | `SixGoalAfterDiveBase.swap`, `SixGoalAfterDiveIn.swap`, `sixGoalAfterDive_higher` | PROVED, hypotheses in the statements |

## The argument

Take the disc over the ends as unit disc and measure depth below the line of the ends.  Let `m` be the number of colours of the model and `w = 4 / (5 m)`; a dive needs `m ≥ 2`, so `w ≤ 2/5` and `1 - 1/m = 1 - 5w/4`.

*The first dive.*  The diver `d` sees no robot off the circle, so it does not see `z`, and one of `x`, `y` hides it.  All robots that `d` sees between the ends are on places of the chart from half a grid step on, so all three are nearer than `w`
to the middle column, and `d` ends at depth at most `1 - 5w/4`.  The robot `z` is on the line from `d` through the one that hides it, beyond it, so it is deeper than `1 - 5w/4` (`sixGoalAfterDive_unitLine`).  Hence `d` is afterwards strictly
higher than `x`, `y` and `z`.

*While `d` is loose.*  To move, `z` needs two level robots higher than the third (`sixGoalSecond_shape`); but `d` alone is the highest, so `z` rests.  All others see somebody off the circle, so nobody dives.  The robot `x` can move once, along the
circle to an irrational place at most `2w` from the middle column, and is still deeper than `d` (`sixGoalAfterDive_unitDeep`).  The robot `d` has nobody in its column and nobody level with it, so it has no reason to sink; if it moves, it goes to
the circle, to an irrational place.

*After `d` is back.*  If `x` or `y` has moved, two robots are on irrational places, and #7633 applies (`sixGoalDives_next`): nobody dives.  If `d` is now near, the same holds.  Else `x` and `y` are at their old places, and the new place of `d` is on
no line through `z` and one of them (`landOff`), so all three see `z`, and nobody dives.  In this state `z` rests, because its move needs two level robots, both rational or both not, or `d` near; `d` rests, because it is on an irrational place; and
the first move of `x` or `y` gives two robots on irrational places.

## What is not covered

* Item (2) from any start: starts with two or more robots outside the disc, or with a robot loose that did not get there by a dive from a Start window.
* The mirrored case `Pair 1`: a `Pair 1` is a `Pair (-1)` with the ends exchanged (`Pair.swap`), but the Start window and the theorems of this file assume `Pair (-1)` as stated, and `Pair 1` is not stated separately here.
* A round in which the ends move, and so any bound over a whole run; `FiveCircleFlagGoal χ 6 K` for every `K`; Departure and Goal3 are not concluded.
* That a dive happens at all in an admitted run: the bound ONE is an upper bound, nothing here says it is reached.
* Other numbers of robots between the ends than four; fairness is not used; the time `d` stays loose is not bounded.

Nothing here rests on a computation; all rows marked PROVED are proofs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
open MobilityMatters.Survey.Separation.Opaque.SixGoalDives
noncomputable section
open Classical

/-! ## Two estimates in the unit circle -/

section Unit

variable {x y a b A B u Z w : ℝ}

/-- A place of the unit circle at most `2 w` from the middle column is deeper than `1 - 5 w / 4`. -/
theorem sixGoalAfterDive_unitDeep (h : x ^ 2 + y ^ 2 = 1) (y0 : 0 < y) (w0 : 0 < w) (w1 : w ≤ 2 / 5) (hx : |x| ≤ 2 * w) : 1 - 5 / 4 * w < y := by
  have h1 : x ^ 2 ≤ (2 * w) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  by_contra hn
  have hn := not_lt.1 hn
  have h2 : y ^ 2 ≤ (1 - 5 / 4 * w) ^ 2 := pow_le_pow_left₀ y0.le hn 2
  nlinarith

theorem sixGoalAfterDive_unitFlat (h : x ^ 2 + y ^ 2 = 1) (y0 : 0 < y) (w0 : 0 < w) (w1 : w ≤ 2 / 5) (hx : |x| < w) : 1 - 11 / 20 * w ^ 2 ≤ y := by
  have h1 : x ^ 2 ≤ w ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2
  have h3 : w ^ 2 ≤ 4 / 25 := by nlinarith
  by_contra hn
  have hn := not_le.1 hn
  have h2 : y ^ 2 < (1 - 11 / 20 * w ^ 2) ^ 2 := pow_lt_pow_left₀ hn y0.le two_ne_zero
  nlinarith [sq_nonneg w, mul_nonneg (sq_nonneg w) (sub_nonneg.2 h3)]

/-- The loss of depth along the line, on one side. -/
theorem sixGoalAfterDive_unitLoss (w0 : 0 < w) (w1 : w ≤ 2 / 5) (hb : b < w) (h1 : a < b) (h2 : b < u) (hu : u < 1) : (u - b) * (a + b) ≤ 2 * (w * (1 - w)) := by
  have ww : 0 < w * (1 - w) := mul_pos w0 (by linarith)
  by_cases s : a + b ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u - b by linarith) s
    linarith
  · have b0 : 0 < b := by linarith
    have h3 : (u - b) * (a + b) ≤ (1 - b) * (2 * b) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : 0 ≤ (w - b) * (1 - w - b) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- **The robot outside is deep**: `(a, A)` and `(b, B)` are places of the unit circle nearer than `w` to the middle column, and `(u, Z)` is on their line beyond `(b, B)`, between the columns of the ends. -/
theorem sixGoalAfterDive_unitLine (h : a ^ 2 + A ^ 2 = 1) (h' : b ^ 2 + B ^ 2 = 1) (A0 : 0 < A) (B0 : 0 < B) (w0 : 0 < w) (w1 : w ≤ 2 / 5) (ha : |a| < w) (hb : |b| < w)
    (hu : |u| < 1) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (e0 : b = a + t * (u - a)) (e1 : B = A + t * (Z - A)) : 1 - 5 / 4 * w < Z := by
  have LA := sixGoalAfterDive_unitFlat h A0 w0 w1 ha
  have LB := sixGoalAfterDive_unitFlat h' B0 w0 w1 hb
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  have w2 : w ^ 2 ≤ 2 / 5 * w := by nlinarith
  have k : (A + B) * (Z - A) = -((u - a) * (a + b)) := by
    have : t * ((A + B) * (Z - A) + (u - a) * (a + b)) = 0 := by
      have q1 : t * (Z - A) = B - A := by linarith
      have q2 : t * (u - a) = b - a := by linarith
      calc _ = (A + B) * (t * (Z - A)) + (t * (u - a)) * (a + b) := by ring
        _ = 0 := by rw [q1, q2]; linear_combination h' - h
    have := (mul_eq_zero.1 this).resolve_left t0.ne'
    linarith
  have k2 : (A + B) * (B - Z) = (u - b) * (a + b) := by
    have q1 : B - Z = (1 - t) * (A - Z) := by rw [e1]; ring
    have q2 : u - b = (1 - t) * (u - a) := by rw [e0]; ring
    rw [q1, q2]; linear_combination (-(1 - t)) * k
  have k3 : (u - b) * (a + b) ≤ 2 * (w * (1 - w)) := by
    have t1' : 0 < 1 - t := by linarith
    have q1 : b - a = t * (u - a) := by linarith
    have q2 : u - b = (1 - t) * (u - a) := by rw [e0]; ring
    rcases lt_trichotomy a u with c | c | c
    · have p1 := mul_pos t0 (sub_pos.2 c)
      have p2 := mul_pos t1' (sub_pos.2 c)
      exact sixGoalAfterDive_unitLoss w0 w1 b2 (by linarith) (by linarith) u2
    · rw [q2, c]
      have : 0 < w * (1 - w) := mul_pos w0 (by linarith)
      linarith
    · have p1 := mul_pos t0 (sub_pos.2 c)
      have p2 := mul_pos t1' (sub_pos.2 c)
      have := sixGoalAfterDive_unitLoss (a := -a) (b := -b) (u := -u) w0 w1 (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  by_contra hn
  have hn := not_lt.1 hn
  have L0 : 0 ≤ 1 - 11 / 20 * w ^ 2 := by linarith
  have D0 : 5 / 4 * w - 11 / 20 * w ^ 2 ≤ B - Z := by linarith
  have D1 : 0 ≤ 5 / 4 * w - 11 / 20 * w ^ 2 := by linarith
  have h1 : (2 * (1 - 11 / 20 * w ^ 2)) * (5 / 4 * w - 11 / 20 * w ^ 2) ≤ (A + B) * (B - Z) := mul_le_mul (by linarith) D0 D1 (by linarith)
  have h2 : w * (1 - w) < (1 - 11 / 20 * w ^ 2) * (5 / 4 * w - 11 / 20 * w ^ 2) := by
    have h3 : (1 : ℝ) - 11 / 20 * w ^ 2 ≥ 9 / 10 := by linarith
    have h4 : 9 / 10 * (5 / 4 * w - 11 / 20 * w ^ 2) ≤ (1 - 11 / 20 * w ^ 2) * (5 / 4 * w - 11 / 20 * w ^ 2) := mul_le_mul_of_nonneg_right h3 D1
    nlinarith
  linarith

/-- From a place strictly inside a circle a ray meets the circle once. -/
theorem sixGoalAfterDive_unitRay {P Q C s t : ℝ} (P0 : 0 ≤ P) (C0 : 0 < C) (s0 : 0 < s) (t0 : 0 < t) (h : P * s ^ 2 + Q * s = C) (h' : P * t ^ 2 + Q * t = C) : s = t := by
  by_contra hn
  have h1 : (s - t) * (P * (s + t) + Q) = 0 := by linear_combination h - h'
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hn)
  have h3 : C = -(P * (s * t)) := by linear_combination (-1 : ℝ) * h + s * h2
  have := mul_nonneg P0 (mul_pos s0 t0).le
  linarith

/-- Two lines through `z` and `l` are one line. -/
theorem sixGoalAfterDive_lines {z l x y : P} (h : z ≠ l) (h1 : turn z l x = 0) (h2 : turn z l y = 0) : turn x l y = 0 := by
  unfold turn at *
  by_cases h0 : l 0 = z 0
  · have h3 : l 1 - z 1 ≠ 0 := fun h' => h (P_ext h0.symm (by linarith))
    have e1 : x 0 = z 0 := by
      have : (l 1 - z 1) * (x 0 - z 0) = 0 := by rw [h0] at h1; linarith
      linarith [(mul_eq_zero.1 this).resolve_left h3]
    have e2 : y 0 = z 0 := by
      have : (l 1 - z 1) * (y 0 - z 0) = 0 := by rw [h0] at h2; linarith
      linarith [(mul_eq_zero.1 this).resolve_left h3]
    rw [e1, e2, h0]; ring
  · have h3 : l 0 - z 0 ≠ 0 := sub_ne_zero.2 h0
    refine (mul_eq_zero.1 (?_ : (l 0 - z 0) * _ = 0)).resolve_left h3
    linear_combination (y 0 - l 0) * h1 + (l 0 - x 0) * h2

end Unit

/-! ## Where a dive starts and ends -/

section Frame

variable {n m : ℕ} {χ : Choice} {col : Fin n → Fin m} {i : Fin n}

/-- **A place of the chart from half a grid step on is near the middle column**, for every robot in sight. -/
theorem sixGoalAfterDive_column (hm : 0 < m) {D : View m} {a b y : P} (hab : a 0 < b 0) (hC : OnCirc a b y) (ly : y 1 < a 1) {t : ℝ} (t0 : D.alpha / 2 ≤ t) (t1 : t ≤ Real.pi / 2)
    (h : (cp D a b y).2 = -Real.sin t) : |y 0 - midX a b| < 4 / 5 / m * radius a b := by
  have hR := radius_pos' hab
  obtain ⟨c1, c2⟩ := cp_low (D := D) hm hab hC ly
  have a0 := alpha_pos (D := D) hm
  have back : Program.unit a b y = bend (warp D) (cp D a b y) := (bend_back (D := D) hm _).symm
  obtain ⟨w0, w1⟩ := warp_low (D := D) hm t0 t1
  have e2 : -(cp D a b y).2 = Real.sin t := by rw [h, neg_neg]
  have hx : |(Program.unit a b y).1| < 4 / 5 / m := by
    rw [back]
    unfold bend
    rw [ite_eq_left ⟨c1, c2⟩, e2, Real.arcsin_sin (by linarith [Real.pi_pos]) t1]
    show |side (cp D a b y) * 1 * Real.cos _| < _
    rw [mul_one, abs_mul, abs_of_nonneg w0]
    refine lt_of_le_of_lt (mul_le_of_le_one_left w0 ?_) w1
    rcases sixGoalUnseen_side (cp D a b y) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  have hz : |y 0 - midX a b| = |(Program.unit a b y).1| * radius a b := by
    show _ = |(y 0 - midX a b) / radius a b| * radius a b
    rw [abs_div, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  rw [hz]; exact mul_lt_mul_of_pos_right hx hR

/-- **The dive from a full semicircle**: the robot rests, or goes to a place of the circle; or it and all robots in sight between the ends are nearer than `4 / (5 m)` radii to the middle column, it ends at most `1 - 1 / m` radii
from the centre, and off every line through its old place and a robot in sight. -/
theorem sixGoalAfterDive_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {X : P} (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) :
    X = q i ∨ OnCirc (q a) (q b) X ∨ (2 ≤ m ∧ |q i 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) ∧
      (∀ w, w ≠ a → w ≠ b → w ≠ i → SeesOpaque q i w → |q w 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) ∧ turn (q i) (q w) X ≠ 0) ∧
        (X 0 - midX (q a) (q b)) ^ 2 + (X 1 - q a 1) ^ 2 ≤ ((1 - 1 / m) * radius (q a) (q b)) ^ 2) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hL : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at eX
  unfold circleRule5By at eX
  rw [ite_eq_left (Or.inl hL)] at eX
  have hR := radius_pos' hab
  obtain ⟨E, hE⟩ : ∃ E, E = chart (viewAt (q a) (q b) (q i) (globalView col q i)) := ⟨_, rfl⟩
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact Or.inl eX.symm
  | project =>
    rw [h] at eX
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fiveQuiet_slide _ _ _ _
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
    refine Or.inr (Or.inl ?_)
    rw [← eX]
    show OnCirc _ _ (slide _ _ _ _)
    rw [e]; exact h1
  | jump r =>
    rw [h] at eX
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab (globalView col q i) hL' hU
    have G := (dive_good hm hab ha hb hC hlt r0 r1 r2).1
    rw [← hr] at G r0 r1 r2
    rw [← hE] at hL' hU hr
    have hk : 1 < E.k := by
      have : 0 < E.sect (E.idx E.me) := Nat.succ_pos _
      have := hU.2; omega
    have hkm : E.k ≤ m := k_le E
    have hM : (0 : ℝ) < m := by exact_mod_cast hm
    have hK : (0 : ℝ) < E.k := by exact_mod_cast (show 0 < E.k by omega)
    have rm : r ≤ 1 - 1 / m := by
      have h1 : (E.sect (E.idx E.me) : ℝ) + 1 ≤ E.k := by exact_mod_cast hU.2
      have h2 : r ≤ 1 - 1 / E.k := by rw [hr, div_le_iff₀ hK, sub_mul, one_div, inv_mul_cancel₀ hK.ne']; linarith
      have h3 : 1 / (m : ℝ) ≤ 1 / E.k := one_div_le_one_div_of_le hK (by exact_mod_cast hkm)
      linarith
    have a0 := alpha_pos (D := E) hm
    have hI := I_alpha (D := E) hm
    have I2 : (2 : ℝ) ≤ E.I := by
      have : 2 ≤ E.I := by
        have h1 : 1 ≤ E.n := Nat.succ_pos _
        have : 1 ≤ E.n * m := Nat.one_le_iff_ne_zero.2 (by positivity)
        unfold View.I; nlinarith
      exact_mod_cast this
    have ec : ∀ y, cp E (q a) (q b) y = bend (unwarp (viewAt (q a) (q b) (q i) (globalView col q i))) (Program.unit (q a) (q b) y) := fun y => by
      rw [hE]; exact (cp_num (chart_n hm).symm _ _ y).symm
    have ofIdx : ∀ y, OnCirc (q a) (q b) y → y 1 < q a 1 → 0 < E.idx (cp E (q a) (q b) y) → |y 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) := fun y c l i0 => by
      obtain ⟨i1, i2⟩ := idx_spec i0
      have i3 : (1 : ℝ) ≤ E.idx (cp E (q a) (q b) y) := by exact_mod_cast i0
      exact sixGoalAfterDive_column hm hab c l (by nlinarith) (grid_ang (D := E) hm i1.le).2 i2
    refine Or.inr (Or.inr ⟨by omega, ofIdx _ hC hlt ?_, fun w wa wb wi sw => ⟨?_, ?_⟩, ?_⟩)
    · obtain ⟨⟨h1, h2⟩, -⟩ := hU
      have := hL'.1.1.2.2 h1 h2
      rw [ec]; rw [hE] at this ⊢; exact this
    · have hw : OnCirc (q a) (q b) (q w) ∧ q w 1 < q a 1 := by
        rcases hall _ (mem_vis.2 ⟨w, wi, sw, rfl⟩) with h | h | h
        · exact absurd (hq h) wa
        · exact absurd (hq h) wb
        · exact h
      obtain ⟨c1, c2⟩ := cp_low (D := E) hm hab hw.1 hw.2
      have mem : (cp E (q a) (q b) (q w), col w) ∈ E.seen := by
        rw [ec, hE]
        refine Finset.mem_image.2 ⟨(Program.unit (q a) (q b) (q w), col w), Finset.mem_image.2 ⟨(q w, col w), ?_, rfl⟩, rfl⟩
        simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, ⟨wi, sw⟩, rfl⟩
      have oth : (cp E (q a) (q b) (q w), col w) ∈ E.others := Finset.mem_filter.2 ⟨mem, And.intro (fun h => absurd (congrArg Prod.snd h) c2.ne) fun h => absurd (congrArg Prod.snd h) c2.ne⟩
      by_cases A : E.Arc (cp E (q a) (q b) (q w))
      · obtain ⟨A1, A2⟩ := A
        obtain ⟨s, hs⟩ : ∃ s, s = Real.arcsin (-(cp E (q a) (q b) (q w)).2) := ⟨_, rfl⟩
        have b1 : -1 ≤ -(cp E (q a) (q b) (q w)).2 := by linarith
        have b2 : -(cp E (q a) (q b) (q w)).2 ≤ 1 := by unfold OnC at A1; nlinarith [sq_nonneg (cp E (q a) (q b) (q w)).1]
        have s1 : Real.sin s = -(cp E (q a) (q b) (q w)).2 := by rw [hs]; exact Real.sin_arcsin b1 b2
        have s2 : s ≤ Real.pi / 2 := by rw [hs]; exact Real.arcsin_le_pi_div_two _
        have s3 : -(Real.pi / 2) ≤ s := by rw [hs]; exact Real.neg_pi_div_two_le_arcsin _
        refine sixGoalAfterDive_column hm hab hw.1 hw.2 (t := s) ?_ s2 (by rw [s1, neg_neg])
        by_contra hn
        have hn := not_le.1 hn
        have q1 : s ≤ ((E.I : ℝ) - 1) * E.alpha := by nlinarith
        have := Real.sin_le_sin_of_le_of_le_pi_div_two s3 (show ((E.I : ℝ) - 1) * E.alpha ≤ Real.pi / 2 by nlinarith) q1
        linarith
      · exact ofIdx _ hw.1 hw.2 (hL'.1.1.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨oth, A⟩, c1⟩))
    · rw [← eX]
      exact G.2.2 (q i) (Finset.mem_insert_self _ _) (q w) (Finset.mem_insert_of_mem (mem_vis.2 ⟨w, wi, sw, rfl⟩)) (hq.ne wi.symm)
    · have hR' : 0 < radius (q a) (q b) / (8 * m) := by positivity
      have ps : ∀ x, 0 < horiz x (insert (q i) ((globalView col q i).image Prod.fst)) := fun x => by
        by_cases h : q a 0 = x 0
        · exact horiz_pos ⟨q b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
        · exact horiz_pos ⟨q a, Finset.mem_insert_of_mem ha, h⟩
      have p4 : 0 < diveStep m (q a) (q b) (q i) (insert (q i) ((globalView col q i).image Prod.fst)) := by
        have := lt_min (ps (q i)) (ps (mir (q a) (q b) (q i)))
        unfold diveStep; exact lt_min (by positivity) hR'
      have p5 : diveStep m (q a) (q b) (q i) (insert (q i) ((globalView col q i).image Prod.fst)) ≤ radius (q a) (q b) / (8 * m) := min_le_right _ _
      obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m (q a) (q b) (q i) (insert (q i) ((globalView col q i).image Prod.fst)) r)
      obtain ⟨v, hv⟩ : ∃ v, v = chooseTwo (DiveOK m (q a) (q b) (q i) (insert (q i) ((globalView col q i).image Prod.fst)) r) := ⟨_, rfl⟩
      rw [← hv] at w0 w1
      obtain ⟨S, hS⟩ : ∃ S, S = diveStep m (q a) (q b) (q i) (insert (q i) ((globalView col q i).image Prod.fst)) := ⟨_, rfl⟩
      rw [← hS] at p4 p5
      have eX' : X = lower (inL (q a) (q b) r) (inR (q a) (q b) r) (q i 0 + away (q a) (q b) (q i) * v.1 * S) := by rw [← eX, hv, hS]; rfl
      have hin : |q i 0 + away (q a) (q b) (q i) * v.1 * S - midX (q a) (q b)| ≤ r * radius (q a) (q b) := by
        have k1 : |away (q a) (q b) (q i) * v.1 * S| ≤ radius (q a) (q b) / (8 * m) := by
          have : |away (q a) (q b) (q i)| = 1 := by unfold away; split_ifs <;> norm_num
          rw [abs_mul, abs_mul, this, one_mul, abs_of_pos w0, abs_of_pos p4]; nlinarith
        have := abs_add_le (q i 0 - midX (q a) (q b)) (away (q a) (q b) (q i) * v.1 * S)
        rw [show q i 0 + away (q a) (q b) (q i) * v.1 * S - midX (q a) (q b) = q i 0 - midX (q a) (q b) + away (q a) (q b) (q i) * v.1 * S by ring]
        linarith
      have rr : radius (inL (q a) (q b) r) (inR (q a) (q b) r) = r * radius (q a) (q b) := by
        have h1 : inR (q a) (q b) r 0 - inL (q a) (q b) r 0 = 2 * (r * radius (q a) (q b)) := by simp [inL, inR]; ring
        have h2 : radius (inL (q a) (q b) r) (inR (q a) (q b) r) = |inR (q a) (q b) r 0 - inL (q a) (q b) r 0| / 2 := rfl
        rw [h2, h1, abs_of_pos (by positivity)]; ring
      have e : (X 0 - midX (q a) (q b)) ^ 2 + (X 1 - q a 1) ^ 2 = (r * radius (q a) (q b)) ^ 2 := by
        have sq : 0 ≤ (r * radius (q a) (q b)) ^ 2 - (q i 0 + away (q a) (q b) (q i) * v.1 * S - midX (q a) (q b)) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hin 2
          rw [sq_abs] at this; linarith
        have x0 : X 0 = q i 0 + away (q a) (q b) (q i) * v.1 * S := by rw [eX']; simp [lower]
        have x1 : X 1 = q a 1 - √((r * radius (q a) (q b)) ^ 2 - (q i 0 + away (q a) (q b) (q i) * v.1 * S - midX (q a) (q b)) ^ 2) := by
          rw [eX']; simp only [lower, mid_in, rr, in_level]; simp
        rw [x0, x1, sub_sub_cancel_left, neg_sq, Real.sq_sqrt sq]; ring
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right rm hR.le) 2
  | go u =>
    rw [h] at eX
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
    · left
      replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      rw [← eX]
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      exact Or.inr (Or.inl (by rw [← eX]; exact h1))

end Frame
/-! ## The dive in the plane -/

section Dive

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f j : Fin n}

/-- **The dive from a full semicircle, in the plane**, for every choice: who sees both ends and nobody off the circle rests, or goes to a place of the circle; or it and all robots in sight between the ends are nearer than
`4 / (5 m)` radii to the middle column, it ends at most `1 - 1 / m` radii from the centre, and off every line through its old place and one of these robots. -/
theorem sixGoalAfterDive_plane (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j)) (hall : ∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → OnCirc (p e) (p f) (p w)) :
    step5 χ n m col τ s p j = p j ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨ (2 ≤ m ∧ |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) ∧
      (∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → |p w 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) ∧ turn (p j) (p w) (step5 χ n m col τ s p j) ≠ 0) ∧
        (step5 χ n m col τ s p j 0 - midX (p e) (p f)) ^ 2 + (step5 χ n m col τ s p j 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2) := by
  by_cases hj : step5 χ n m col τ s p j = p j
  · exact Or.inl hj
  right
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨a, b, hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have ne' : ∀ {w}, w ≠ e → w ≠ f → w ≠ a ∧ w ≠ b := fun h1 h2 => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> constructor <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa : SeesOpaque p j a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb : SeesOpaque p j b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a).2 sa) ((sv b).2 sb)).1
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have cv : ∀ y, OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ OnCirc (p e) (p f) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap H.lev
  have ab : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s2 : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have mid : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p e) (p f) := by
    rw [k0, k0]; unfold midX; simp only [flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have rad : radius (fl (s j) p a) (fl (s j) p b) = radius (p e) (p f) := by
    rw [k0, k0]; unfold radius; simp only [flip_zero']
    rw [← mul_sub, abs_mul, ab, one_mul]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [abs_sub_comm]
  have dist' : ∀ y : P, Program.flip (s j) y 0 - midX (fl (s j) p a) (fl (s j) p b) = s j * (y 0 - midX (p e) (p f)) := fun y => by rw [mid, flip_zero']; ring
  have dab : ∀ y : P, |Program.flip (s j) y 0 - midX (fl (s j) p a) (fl (s j) p b)| = |y 0 - midX (p e) (p f)| := fun y => by rw [dist', abs_mul, ab, one_mul]
  have hl1 : fl (s j) p a 1 = p e 1 := by
    rw [k0, flip_one']; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    exact H.lev
  rcases sixGoalAfterDive_frame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 ?_, low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2)
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2)) (hr.symm.trans hx.symm) with h | h | ⟨h1, h2, h3, h4⟩
  · refine absurd ?_ hj
    have := congrArg (Program.flip (s j)) h
    rwa [Program.flip_flip (hs j), k0, Program.flip_flip (hs j)] at this
  · exact Or.inl ((cv _).1 h)
  · right
    rw [k0, dab, rad] at h2
    refine ⟨h1, h2, fun w we wf wj sw => ?_, ?_⟩
    · obtain ⟨h5, h6⟩ := h3 w (ne' we wf).1 (ne' we wf).2 wj ((sv w).2 sw)
      rw [k0, dab, rad] at h5
      rw [k0, k0, fiveQuiet_turn_flip] at h6
      exact ⟨h5, fun h => h6 (by rw [h, mul_zero])⟩
    · rw [dist', rad, hl1, flip_one', mul_pow, pow_two (s j), s2, one_mul] at h4
      exact h4

end Dive

/-! ## The state after the first dive -/

section After

variable {n m : ℕ} {p0 p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {e f z d x y i j v : Fin n} {w : ℝ}

/-- **The round of the first dive**: `z` is outside, `d`, `x`, `y` are on the circle, on rational places, `x` and `y` nearer than `w` radii to the middle column; one of these is on the line through `z` and `d`, and `z`, `x`, `y` are on no line.
The robot `d` dives in this round. -/
structure SixGoalAfterDiveBase (p0 : Config n) (e f z d x y : Fin n) (w : ℝ) : Prop where
  one : SixGoalComeBackOne (-1) p0 e f z
  inj : Function.Injective p0
  di : d ≠ e ∧ d ≠ f ∧ d ≠ z
  xi : x ≠ e ∧ x ≠ f ∧ x ≠ z
  yi : y ≠ e ∧ y ≠ f ∧ y ≠ z
  dx : d ≠ x
  dy : d ≠ y
  xy : x ≠ y
  all : ∀ j, j ≠ e → j ≠ f → j = z ∨ j = d ∨ j = x ∨ j = y
  rd : FiveSingleBlindRat (p0 e) (p0 f) (p0 d)
  rx : FiveSingleBlindRat (p0 e) (p0 f) (p0 x)
  ry : FiveSingleBlindRat (p0 e) (p0 f) (p0 y)
  w0 : 0 < w
  w1 : w ≤ 2 / 5
  ux : |sixGoalComeBackU (p0 e) (p0 f) (p0 x)| < w
  uy : |sixGoalComeBackU (p0 e) (p0 f) (p0 y)| < w
  hid : ∃ h, (h = x ∨ h = y) ∧ turn (p0 z) (p0 h) (p0 d) = 0
  nl : turn (p0 z) (p0 x) (p0 y) ≠ 0

theorem SixGoalAfterDiveBase.swap (B : SixGoalAfterDiveBase p0 e f z d x y w) : SixGoalAfterDiveBase p0 e f z d y x w :=
  ⟨B.one, B.inj, B.di, B.yi, B.xi, B.dy, B.dx, B.xy.symm, fun j h1 h2 => (B.all j h1 h2).imp id (Or.imp id Or.symm), B.rd, B.ry, B.rx, B.w0, B.w1, B.uy, B.ux,
    by obtain ⟨h, h1, h2⟩ := B.hid; exact ⟨h, h1.symm, h2⟩, fun h => B.nl (by unfold turn at h ⊢; linarith)⟩

/-- **Kept**: `x` is on the circle, at its old place, or it has moved once: it is on an irrational place at most `2 w` radii from the middle column, hides `z` from no end, and is not on the line through `z` and `y` if `y` has its old place. -/
def SixGoalAfterDiveKept (p0 p : Config n) (e f z x y : Fin n) (w : ℝ) : Prop :=
  OnCirc (p0 e) (p0 f) (p x) ∧ (p x = p0 x ∨ (|sixGoalComeBackU (p0 e) (p0 f) (p x)| ≤ 2 * w ∧ ¬ FiveSingleBlindRat (p0 e) (p0 f) (p x) ∧ turn (p0 e) (p0 z) (p x) ≠ 0 ∧ turn (p0 f) (p0 z) (p x) ≠ 0 ∧
    (p y = p0 y → turn (p0 z) (p0 y) (p x) ≠ 0)))

/-- **The state while `d` is strictly inside**: the ends and `z` have not moved, `d` is less deep than `1 - 5 w / 4` radii and `z` deeper, `d` is in no other column, off the lines through its old place and `x`, `y`; `x`, `y` are Kept. -/
structure SixGoalAfterDiveIn (p0 p : Config n) (e f z d x y : Fin n) (w : ℝ) : Prop where
  pair : Pair (-1) p e f
  ee : p e = p0 e
  ef : p f = p0 f
  zz : p z = p0 z
  loose : SixGoalReturnsLoose p e f d
  dv : sixGoalComeBackV (p0 e) (p0 f) (p d) ≤ 1 - 5 / 4 * w
  zv : 1 - 5 / 4 * w < sixGoalComeBackV (p0 e) (p0 f) (p0 z)
  cx : p d 0 ≠ p x 0
  cy : p d 0 ≠ p y 0
  cz : p d 0 ≠ p z 0
  kx : SixGoalAfterDiveKept p0 p e f z x y w
  ky : SixGoalAfterDiveKept p0 p e f z y x w
  ox : turn (p0 d) (p0 x) (p d) ≠ 0
  oy : turn (p0 d) (p0 y) (p d) ≠ 0

theorem SixGoalAfterDiveIn.swap (S : SixGoalAfterDiveIn p0 p e f z d x y w) : SixGoalAfterDiveIn p0 p e f z d y x w :=
  ⟨S.pair, S.ee, S.ef, S.zz, S.loose, S.dv, S.zv, S.cy, S.cx, S.cz, S.ky, S.kx, S.oy, S.ox⟩

/-- Less deep is higher. -/
theorem sixGoalAfterDive_higher {A C X Y : P} (hR : 0 < radius A C) (h : sixGoalComeBackV A C X < sixGoalComeBackV A C Y) : Y 1 < X 1 := by
  unfold sixGoalComeBackV at h
  have := (div_lt_div_iff_of_pos_right hR).1 h
  linarith

/-- **The state after `d` has come back to the circle**, if `x` and `y` have not moved: `d` is on an irrational place and not near, `x` and `y` are on rational places, and all three see `z`. -/
structure SixGoalAfterDiveWait (p : Config n) (e f z d x y : Fin n) : Prop where
  rd : ¬ FiveSingleBlindRat (p e) (p f) (p d)
  nd : ¬ SixGoalComeBackNear (p e) (p f) (p z) (p d)
  rx : FiveSingleBlindRat (p e) (p f) (p x)
  ry : FiveSingleBlindRat (p e) (p f) (p y)
  sd : SeesOpaque p d z
  sx : SeesOpaque p x z
  sy : SeesOpaque p y z

namespace SixGoalAfterDiveIn

variable (B : SixGoalAfterDiveBase p0 e f z d x y w) (S : SixGoalAfterDiveIn p0 p e f z d x y w)
include B S

theorem highX : p x 1 < p d 1 := by
  have hR := B.one.pos
  have l : p x 1 < p0 e 1 := by rw [← S.ee]; exact S.pair.low x B.xi.1 B.xi.2.1
  refine sixGoalAfterDive_higher hR (S.dv.trans_lt (sixGoalAfterDive_unitDeep (sixGoalComeBack_uvCirc hR S.kx.1) (sixGoalComeBack_uvLow hR l) B.w0 B.w1 ?_))
  rcases S.kx.2 with h | h
  · rw [h]; have := B.ux; have := B.w0; linarith
  · exact h.1

/-- **`d` is strictly higher than the three others.** -/
theorem high (je : j ≠ e) (jf : j ≠ f) (jd : j ≠ d) : p j 1 < p d 1 := by
  rcases B.all j je jf with h | h | h | h
  · rw [h, S.zz]; exact sixGoalAfterDive_higher B.one.pos (S.dv.trans_lt S.zv)
  · exact absurd h jd
  · rw [h]; exact S.highX B
  · rw [h]; exact S.swap.highX B.swap

theorem out : ¬ InDisc (p e) (p f) (p z) := by rw [S.ee, S.ef, S.zz]; exact B.one.out
omit B in
theorem onX : OnCirc (p e) (p f) (p x) := by rw [S.ee, S.ef]; exact S.kx.1

theorem only (h : SixGoalReturnsLoose p e f v) : v = d := by
  rcases B.all v h.1.1 h.1.2 with h1 | h1 | h1 | h1
  · exact absurd h.2.1 (h1 ▸ S.out B)
  · exact h1
  · exact absurd (h1 ▸ S.onX) h.2.2
  · exact absurd (h1 ▸ S.swap.onX) h.2.2

/-- Every robot of the disc sees an end. -/
theorem seesEnd (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : SeesOpaque p j e ∨ SeesOpaque p j f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  obtain ⟨a, b, h1, h2, -, -, h5, -⟩ := sixGoalReturns_blind hp S.pair je jf na nb D
  exact h5 ((S.only B h1).trans (S.only B h2).symm)

/-- `x` and `y` see each other. -/
theorem seesXY (hp : Function.Injective p) : SeesOpaque p x y := by
  by_contra hn
  obtain ⟨l, -, -, -, -, C⟩ := sixGoalCircle_hider hp S.pair (S.pair.low x B.xi.1 B.xi.2.1) hn
  have h1 := S.only B (sixGoalReturns_between hp S.pair (le_of_eq (S.onX)) (le_of_eq (S.swap.onX)) B.xy C)
  obtain ⟨t, t0, t1, -, h2⟩ := C
  have a1 := S.highX B
  have a2 := S.swap.highX B.swap
  rw [h1] at h2
  nlinarith

/-- `d` sees `x`. -/
theorem seesDX (hp : Function.Injective p) : SeesOpaque p d x := by
  by_contra hn
  obtain ⟨l, -, -, ld, -, C⟩ := sixGoalCircle_hider hp S.pair (S.pair.low d B.di.1 B.di.2.1) hn
  exact ld (S.only B (sixGoalReturns_between hp S.pair S.loose.2.1 (le_of_eq (S.onX)) B.dx C))

/-- **`x` at its old place sees `z`**: `d` is higher than both, and `y` is not on the line. -/
theorem seesXZ (hp : Function.Injective p) (h0 : p x = p0 x) : SeesOpaque p x z := by
  by_contra hn
  obtain ⟨l, le, lf, lx, lz, C⟩ := sixGoalCircle_hider hp S.pair (S.pair.low x B.xi.1 B.xi.2.1) hn
  have ln := fiveQuiet_between_turn C
  rcases B.all l le lf with h1 | h1 | h1 | h1
  · exact lz h1
  · obtain ⟨t, t0, t1, -, h2⟩ := C
    have a1 := S.highX B
    have a2 := S.high B B.one.zi.1 B.one.zi.2 B.di.2.2.symm
    rw [h1] at h2
    nlinarith
  · exact lx h1
  · rw [h1, h0, S.zz] at ln
    rcases S.ky.2 with h2 | h2
    · rw [h2] at ln; exact B.nl (by unfold turn at ln ⊢; linarith)
    · exact h2.2.2.2.2 h0 (by unfold turn at ln ⊢; linarith)

/-- **`z` rests**: to move it needs the two highest robots that it sees between the ends on one level. -/
theorem restZ (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p z = p z := by
  by_contra hm
  obtain ⟨g', h', k', B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 B.one.zi) S.pair (S.out B)
  have key : ∀ {g h k : Fin n}, (g ≠ e ∧ g ≠ f) → (h ≠ e ∧ h ≠ f) → (k ≠ e ∧ k ≠ f) → (d = z ∨ d = g ∨ d = h ∨ d = k) → g ≠ k → p g 1 = p k 1 → p h 1 < p g 1 → False := fun {g h k} hg hh hk hd gk lev hl => by
    rcases hd with h1 | h1 | h1 | h1
    · exact B.di.2.2 h1
    · have := S.high B hk.1 hk.2 (fun h2 => gk (h1.symm.trans h2.symm)); rw [h1] at this; linarith
    · have := S.high B hg.1 hg.2 (fun h2 => by rw [h2, h1] at hl; exact lt_irrefl _ hl); rw [h1] at this; linarith
    · have := S.high B hg.1 hg.2 (fun h2 => gk (h2.trans h1)); rw [h1] at this; linarith
  rcases sixGoalSecond_shape B' hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact key Q.ai Q.bi Q.ci (Q.all d B.di.1 B.di.2.1) Q.ac Q.lev Q.hl
  · exact key Q.ai.symm Q.bi.symm Q.ci.symm (Q.all d B.di.2.1 B.di.1) Q.ac Q.lev Q.hl

/-- **`d` rests or goes to the circle**: it has no reason to sink. -/
theorem moveD (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p d = p d ∨ (FiveQuietMove p e f d (step5 χ n m col τ s p d) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p d) ∧ step5 χ n m col τ s p d 1 < p d 1) := by
  refine (sixGoalReturns_quiet hχ hp S.pair hs B.di.1 B.di.2.1 (S.seesEnd B hp B.di.1 B.di.2.1 S.loose.2.1) S.loose).imp id fun ⟨_, _, M⟩ => ?_
  rcases M.kind with ⟨-, h2, h3⟩ | ⟨h1, -⟩
  swap
  · exact absurd h1 S.loose.2.2
  refine ⟨M, h3.resolve_right fun ⟨R, _⟩ => ?_, h2⟩
  have lo := S.pair.low d B.di.1 B.di.2.1
  obtain ⟨x1, x2⟩ := S.pair.strict B.di.1 B.di.2.1
  have lev := S.pair.lev
  rcases R with ⟨k, kd, -, k1, k2⟩ | ⟨k, l, -, -, k1, k2, k3, k4⟩
  · by_cases ke : k = e
    · rw [ke] at k1; linarith
    by_cases kf : k = f
    · rw [kf] at k1; linarith
    rcases B.all k ke kf with h | h | h | h
    · exact S.cz (h ▸ k1.symm)
    · exact kd h
    · exact S.cx (h ▸ k1.symm)
    · exact S.cy (h ▸ k1.symm)
  · by_cases ke : k = e
    · rw [ke] at k1; linarith
    by_cases kf : k = f
    · rw [kf] at k1; linarith
    have := S.high B ke kf (fun h => by rw [h] at k3; exact lt_irrefl _ k3)
    linarith

/-- **`x` rests, or it goes along the circle to an irrational place, and this only from its old place.** -/
theorem moveX (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p x = p x ∨ (p x = p0 x ∧ FiveQuietMove p e f x (step5 χ n m col τ s p x) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p x) ∧ SeesOpaque p x e ∧ SeesOpaque p x f) := by
  have cx := S.onX
  refine (sixGoalReturns_quiet hχ hp S.pair hs B.xi.1 B.xi.2.1 (S.seesEnd B hp B.xi.1 B.xi.2.1 (le_of_eq cx)) S.loose).imp id fun ⟨se, sf, M⟩ => ?_
  obtain ⟨-, -, K2, K3⟩ := M.kind.resolve_left fun h => h.1 cx
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have h0 : p x = p0 x := by
    refine S.kx.2.resolve_right fun ⟨_, h2, h3, h4, _⟩ => ?_
    rcases K3 with h | ⟨u, ux, -, ou, tu⟩
    · rw [S.ee, S.ef] at h; exact h2 h
    have uz : u = z := by
      by_contra uz
      refine ou ?_
      by_cases ue : u = e
      · rw [ue]; exact le_of_eq ce
      by_cases uf : u = f
      · rw [uf]; exact le_of_eq cf
      rcases B.all u ue uf with h | h | h | h
      · exact absurd h uz
      · rw [h]; exact S.loose.2.1
      · exact absurd h ux
      · rw [h]; exact le_of_eq (S.swap.onX)
    rw [uz, S.ee, S.ef, S.zz] at tu
    exact tu.elim h3 h4
  exact ⟨h0, M, K2.resolve_right fun h => S.out B (h z B.xi.2.2.symm (S.seesXZ B hp h0) B.one.zi.1 B.one.zi.2), se, sf⟩

theorem columnXY (hp : Function.Injective p) : p x 0 ≠ p y 0 := fun h =>
  B.xy (hp (sixGoalUnseen_column (S.onX) (S.swap.onX) (S.pair.low x B.xi.1 B.xi.2.1) (S.pair.low y B.yi.1 B.yi.2.1) h))

theorem flatX : |sixGoalComeBackU (p0 e) (p0 f) (p x)| ≤ 2 * w := by
  rcases S.kx.2 with h | h
  · rw [h]; have := B.ux; have := B.w0; linarith
  · exact h.1

/-- Kept stays. -/
theorem keptX (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) : SixGoalAfterDiveKept p0 q e f z x y w := by
  rcases S.moveX B (τ := τ) (col := col) hχ hp hs with h | ⟨h0, M, C, se, sf⟩
  · have h : q x = p x := by rw [es]; exact h
    refine ⟨by rw [h]; exact S.kx.1, ?_⟩
    rw [h]
    refine S.kx.2.imp id fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, fun hy => h5 ?_⟩
    by_contra py
    have := (S.swap.moveX B.swap (τ := τ) (col := col) hχ hp hs).resolve_right fun h => py h.1
    exact py (by rw [← this, ← es]; exact hy)
  · rw [← es] at M C
    have hR := B.one.pos
    have sz := S.seesXZ B hp h0
    have zi := B.one.zi
    refine ⟨by rw [← S.ee, ← S.ef]; exact C, Or.inr ⟨?_, ?_, ?_, ?_, fun hy => ?_⟩⟩
    · have h1 := sixGoalComeBack_uvShort hR (M.short y (S.columnXY B hp).symm)
      have h2 := S.swap.flatX B.swap
      have h3 := B.ux
      rw [← h0] at h3
      have h4 := abs_sub (sixGoalComeBackU (p0 e) (p0 f) (p y)) (sixGoalComeBackU (p0 e) (p0 f) (p x))
      have h5 := abs_sub_abs_le_abs_sub (sixGoalComeBackU (p0 e) (p0 f) (q x)) (sixGoalComeBackU (p0 e) (p0 f) (p x))
      linarith
    · rw [← S.ee, ← S.ef]; exact M.rat C
    · rw [← S.ee, ← S.zz]; exact M.off e z B.xi.1.symm B.xi.2.2.symm zi.1.symm se sz
    · rw [← S.ef, ← S.zz]; exact M.off f z B.xi.2.1.symm B.xi.2.2.symm zi.2.symm sf sz
    · have py : p y = p0 y := by
        by_contra py
        have := (S.swap.moveX B.swap (τ := τ) (col := col) hχ hp hs).resolve_right fun h => py h.1
        exact py (by rw [← this, ← es]; exact hy)
      rw [← S.zz, ← py]; exact M.off z y B.xi.2.2.symm B.xy.symm B.yi.2.2.symm sz (S.seesXY B hp)

/-- `x` does not come into the column of `d` while `d` rests. -/
theorem columnX (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) : p d 0 ≠ q x 0 := by
  rcases S.moveX B (τ := τ) (col := col) hχ hp hs with h | ⟨-, M, -⟩
  · rw [es, h]; exact S.cx
  · rw [← es] at M
    intro h
    have h1 := M.short d S.cx
    rw [← h] at h1
    have := abs_nonneg (p d 0 - p x 0)
    linarith

/-- **If `x` and `y` have their old places, the new place of `d` on the circle is off the line through `z` and `x`.** -/
theorem landOff (hχ : Chooser χ) (hp : Function.Injective p) (hq : Function.Injective q) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (hd : q d ≠ p d)
    (hx : q x = p0 x) (hy : q y = p0 y) : turn (p0 z) (p0 x) (q d) ≠ 0 := by
  intro ln
  obtain ⟨M, C, low⟩ := (S.moveD B (τ := τ) (col := col) hχ hp hs).resolve_left fun h => hd (by rw [es]; exact h)
  rw [← es] at M C low
  have hR := B.one.pos
  have zi := B.one.zi
  have px : p x = p0 x := by
    by_contra h
    have := (S.moveX B (τ := τ) (col := col) hχ hp hs).resolve_right fun h' => h h'.1
    exact h (by rw [← this, ← es]; exact hx)
  have py : p y = p0 y := by
    by_contra h
    have := (S.swap.moveX B.swap (τ := τ) (col := col) hχ hp hs).resolve_right fun h' => h h'.1
    exact h (by rw [← this, ← es]; exact hy)
  have irr := M.rat C
  rw [S.ee, S.ef] at irr C
  by_cases sz : SeesOpaque p d z
  · refine M.off z x B.di.2.2.symm B.dx.symm B.xi.2.2.symm sz (S.seesDX B hp) ?_
    rw [S.zz, px]; exact ln
  obtain ⟨l, le, lf, ld, lz, K⟩ := sixGoalCircle_hider hp S.pair (S.pair.low d B.di.1 B.di.2.1) sz
  have tl := fiveQuiet_between_turn K
  have zd := S.high B zi.1 zi.2 B.di.2.2.symm
  by_cases lx : l = x
  · -- `x` hides `z` from `d`: the new place would be the place of `x`
    rw [lx] at K
    obtain ⟨t, t0, t1, a0, a1⟩ := K
    rw [px] at a0 a1
    rw [S.zz] at a0 a1 zd
    have Z1 : p0 z 1 - p d 1 < 0 := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = (q d 1 - p d 1) / (p0 z 1 - p d 1) := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; exact div_pos_of_neg_of_neg (by linarith) Z1
    have b1 : q d 1 = p d 1 + r * (p0 z 1 - p d 1) := by rw [hr, div_mul_cancel₀ _ Z1.ne]; ring
    have b0 : q d 0 = p d 0 + r * (p0 z 0 - p d 0) := by
      have h1 : (1 - t) * (p0 z 1 - p d 1) * (q d 0 - (p d 0 + r * (p0 z 0 - p d 0))) = 0 := by
        unfold turn at ln; rw [a0, a1, b1] at ln; linear_combination ln
      have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by linarith) Z1.ne)
      linarith
    have cx := S.kx.1
    rw [px] at cx
    have cd : (p d 0 - midX (p0 e) (p0 f)) ^ 2 + (p d 1 - p0 e 1) ^ 2 < radius (p0 e) (p0 f) ^ 2 := by
      have h1 := S.loose.2
      rw [S.ee, S.ef] at h1
      exact lt_of_le_of_ne h1.1 h1.2
    unfold OnCirc at cx C
    rw [a0, a1] at cx
    rw [b0, b1] at C
    have e1 := sixGoalAfterDive_unitRay (P := (p0 z 0 - p d 0) ^ 2 + (p0 z 1 - p d 1) ^ 2)
      (Q := 2 * ((p d 0 - midX (p0 e) (p0 f)) * (p0 z 0 - p d 0) + (p d 1 - p0 e 1) * (p0 z 1 - p d 1)))
      (C := radius (p0 e) (p0 f) ^ 2 - ((p d 0 - midX (p0 e) (p0 f)) ^ 2 + (p d 1 - p0 e 1) ^ 2)) (by positivity) (by linarith) r0 t0 (by linear_combination C) (by linear_combination cx)
    refine B.dx (hq ?_)
    rw [hx]
    exact P_ext (by rw [b0, a0, e1]) (by rw [b1, a1, e1])
  · have ly : l = y := by
      rcases B.all l le lf with h | h | h | h
      · exact absurd h lz
      · exact absurd h ld
      · exact absurd h lx
      · exact h
    rw [ly, S.zz] at tl
    obtain ⟨h, hh, t0⟩ := B.hid
    have on := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => B.one.on k hk.1 hk.2.1 hk.2.2
    rcases hh with hh | hh
    · -- the old and the new place of `d` are behind `x`
      rw [hh] at t0
      have n1 : p0 x ≠ q d := fun h => B.dx (hq (by rw [hx, h]))
      have := sixGoalComeBack_twoPlaces hR (on x B.xi) (on d B.di) C B.one.out (B.inj.ne B.dx.symm) n1 t0 ln
      exact irr (this ▸ B.rd)
    · -- `d` was behind `y`, and is again behind `y`
      rw [hh] at t0
      rw [py] at tl
      exact S.oy (sixGoalAfterDive_lines (B.inj.ne B.yi.2.2.symm) t0 (by unfold turn at tl ⊢; linarith))

end SixGoalAfterDiveIn

end After
/-! ## The rounds after the first dive -/

section Next

variable {n m : ℕ} {p0 p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {e f z d x y i j v : Fin n} {w : ℝ}

/-- **The state after the first dive**: `d` is strictly inside, or `z` is outside and the three others are on the circle, with two spent or in the state Wait. -/
def SixGoalAfterDiveState (p0 p : Config n) (e f z d x y : Fin n) (w : ℝ) : Prop :=
  SixGoalAfterDiveIn p0 p e f z d x y w ∨ (SixGoalComeBackOne (-1) p e f z ∧ (SixGoalComeBackTwo p e f z ∨ SixGoalAfterDiveWait p e f z d x y))

/-- **One round with `d` strictly inside**, for every choice: `d` stays strictly inside at its place, or it is back on the circle, and then two are spent or the state is Wait. -/
theorem SixGoalAfterDiveIn.next (B : SixGoalAfterDiveBase p0 e f z d x y w) (S : SixGoalAfterDiveIn p0 p e f z d x y w) (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (H : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) : SixGoalAfterDiveState p0 q e f z d x y w := by
  have ez : q z = p z := by rw [es]; exact S.restZ B four hχ hp hs
  have kx := S.keptX B hχ hp hs es
  have ky := S.swap.keptX B.swap hχ hp hs es
  have e0 : q e = p0 e := ee.trans S.ee
  have f0 : q f = p0 f := ef.trans S.ef
  have z0 : q z = p0 z := ez.trans S.zz
  by_cases hd : q d = p d
  · refine Or.inl ⟨H, e0, f0, z0, ?_, by rw [hd]; exact S.dv, S.zv, by rw [hd]; exact S.columnX B hχ hp hs es, by rw [hd]; exact S.swap.columnX B.swap hχ hp hs es, by rw [hd, ez]; exact S.cz, kx, ky, by rw [hd]; exact S.ox,
      by rw [hd]; exact S.oy⟩
    unfold SixGoalReturnsLoose
    rw [ee, ef, hd]; exact S.loose
  right
  obtain ⟨M, C, -⟩ := (S.moveD B (τ := τ) (col := col) hχ hp hs).resolve_left fun h => hd (by rw [es]; exact h)
  have irr := M.rat C
  rw [← es] at C irr
  have O : SixGoalComeBackOne (-1) q e f z := ⟨H, B.one.zi, by rw [e0, f0, z0]; exact B.one.out, fun k ke kf kz => by
    rcases B.all k ke kf with h | h | h | h
    · exact absurd h kz
    · rw [h, ee, ef]; exact C
    · rw [h, e0, f0]; exact kx.1
    · rw [h, e0, f0]; exact ky.1⟩
  refine ⟨O, ?_⟩
  rw [← ee, ← ef] at irr
  by_cases hx : q x = p0 x
  swap
  · exact Or.inl (O.start hq B.di B.xi B.dx irr (by rw [e0, f0]; exact (kx.2.resolve_left hx).2.1))
  by_cases hy : q y = p0 y
  swap
  · exact Or.inl (O.start hq B.di B.yi B.dy irr (by rw [e0, f0]; exact (ky.2.resolve_left hy).2.1))
  by_cases nd : SixGoalComeBackNear (q e) (q f) (q z) (q d)
  · exact Or.inl (Or.inl ⟨d, B.di, nd, irr⟩)
  have o1 : turn (q z) (q x) (q d) ≠ 0 := by rw [z0, hx]; exact S.landOff B hχ hp hq hs es hd hx hy
  have o2 : turn (q z) (q y) (q d) ≠ 0 := by rw [z0, hy]; exact S.swap.landOff B.swap hχ hp hq hs es hd hy hx
  have o3 : turn (q z) (q x) (q y) ≠ 0 := by rw [z0, hx, hy]; exact B.nl
  have sw : ∀ {X Y : P}, turn (q z) X Y = 0 → turn (q z) Y X = 0 := fun h => by unfold turn at h ⊢; linarith
  have sees : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → (∀ h, (h ≠ e ∧ h ≠ f ∧ h ≠ z) → h ≠ k → turn (q z) (q h) (q k) ≠ 0) → SeesOpaque q k z := fun k hk h0 => by
    by_contra hn
    obtain ⟨-, h, hh, hk', -, l⟩ := O.hidden hq hk.1 hk.2.1 hk.2.2 hn
    exact h0 h hh hk' l
  refine Or.inr ⟨irr, nd, by rw [e0, f0, hx]; exact B.rx, by rw [e0, f0, hy]; exact B.ry, sees d B.di fun h hh hk l => ?_, sees x B.xi fun h hh hk l => ?_, sees y B.yi fun h hh hk l => ?_⟩ <;>
    rcases (B.all h hh.1 hh.2.1).resolve_left hh.2.2 with h1 | h1 | h1 <;> first | exact hk h1 | rw [h1] at l
  · exact o1 l
  · exact o2 l
  · exact o1 (sw l)
  · exact o3 (sw l)
  · exact o2 (sw l)
  · exact o3 l

/-- **One round in the state Wait**, for every choice: `z` and `d` rest; `x` and `y` rest, or two robots are on irrational places. -/
theorem SixGoalAfterDiveWait.next (B : SixGoalAfterDiveBase p0 e f z d x y w) (O : SixGoalComeBackOne (-1) p e f z) (W : SixGoalAfterDiveWait p e f z d x y) (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ)
    (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (H : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackOne (-1) q e f z ∧ (SixGoalComeBackTwo q e f z ∨ SixGoalAfterDiveWait q e f z d x y) := by
  have hR := O.pos
  have lev := O.pair.lev
  have ratO : ∀ k, k ≠ e → k ≠ f → k ≠ z → k ≠ d → FiveSingleBlindRat (p e) (p f) (p k) := fun k ke kf kz kd => by
    rcases ((B.all k ke kf).resolve_left kz).resolve_left kd with h | h <;> rw [h]
    exacts [W.rx, W.ry]
  have ez : q z = p z := by
    rw [es]
    by_contra hm
    obtain ⟨g', h', k', B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 O.zi) O.pair O.out
    have key : ∀ {E : P} {g h k : Fin n}, (E = p e ∨ E = p f) → (g ≠ e ∧ g ≠ f) → (h ≠ e ∧ h ≠ f) → (k ≠ e ∧ k ≠ f) → g ≠ z → h ≠ z → k ≠ z → (d = z ∨ d = g ∨ d = h ∨ d = k) → g ≠ k → p g 1 = p k 1 →
        turn E (p h) (p z) = 0 → False := fun {E g h k} hE hg hh hk gz hz kz hd gk lv te => by
      rcases hd with h1 | h1 | h1 | h1
      · exact B.di.2.2 h1
      · exact W.rd (h1 ▸ sixGoalUnseen_ratLevel lv.symm (ratO k hk.1 hk.2 kz fun h2 => gk (h1.symm.trans h2.symm)))
      · exact W.nd (h1 ▸ (sixGoalComeBack_keepNear (x := p z) hR lev.symm hE (O.on h hh.1 hh.2 hz) (O.pair.low h hh.1 hh.2) O.out O.midZ (by unfold turn at te ⊢; linarith)).1)
      · exact W.rd (h1 ▸ sixGoalUnseen_ratLevel lv (ratO g hg.1 hg.2 gz fun h2 => gk (h2.trans h1)))
    rcases sixGoalSecond_shape B' hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
    · exact key (Or.inl rfl) Q.ai Q.bi Q.ci Q.az Q.bz Q.cz (Q.all d B.di.1 B.di.2.1) Q.ac Q.lev Q.te
    · exact key (Or.inr rfl) Q.ai.symm Q.bi.symm Q.ci.symm Q.az Q.bz Q.cz (Q.all d B.di.2.1 B.di.1) Q.ac Q.lev Q.te
  have mv := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) (sz : SeesOpaque p k z) => O.seesMove (col := col) (τ := τ) hχ hp hs hk.1 hk.2.1 hk.2.2 sz
  have cc : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → SeesOpaque p k z → OnCirc (p e) (p f) (q k) := fun k hk sz => by
    rw [es]
    rcases mv k hk sz with r | r
    · rw [r]; exact O.on k hk.1 hk.2.1 hk.2.2
    · exact r.2.1
  have O' : SixGoalComeBackOne (-1) q e f z := ⟨H, O.zi, by rw [ee, ef, ez]; exact O.out, fun k ke kf kz => by
    rw [ee, ef]
    rcases (B.all k ke kf).resolve_left kz with h | h | h <;> rw [h]
    exacts [cc d B.di W.sd, cc x B.xi W.sx, cc y B.yi W.sy]⟩
  refine ⟨O', ?_⟩
  have hd : q d = p d := by
    rw [es]
    rcases mv d B.di W.sd with r | ⟨-, -, -, r⟩
    · exact r
    · exact r.elim (fun h => absurd h W.rd) fun h => absurd h.1 W.nd
  have two : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → d ≠ k → SeesOpaque p k z → q k ≠ p k → SixGoalComeBackTwo q e f z := fun k hk dk sz hn => by
    refine O'.start hq B.di hk dk (by rw [ee, ef, hd]; exact W.rd) ?_
    rw [ee, ef, es]
    exact ((mv k hk sz).resolve_left fun h => hn (by rw [es]; exact h)).2.2.1
  by_cases hx : q x = p x
  swap
  · exact Or.inl (two x B.xi B.dx W.sx hx)
  by_cases hy : q y = p y
  swap
  · exact Or.inl (two y B.yi B.dy W.sy hy)
  have qp : q = p := funext fun k => by
    by_cases ke : k = e
    · rw [ke]; exact ee
    by_cases kf : k = f
    · rw [kf]; exact ef
    rcases B.all k ke kf with h | h | h | h <;> rw [h] <;> assumption
  rw [qp]; exact Or.inr W

/-- **The state after the first dive stays, and no robot dives any more**, for every choice, in a round in which the ends rest: who is strictly inside after the round was so before it. -/
theorem SixGoalAfterDiveState.next (B : SixGoalAfterDiveBase p0 e f z d x y w) (S : SixGoalAfterDiveState p0 p e f z d x y w) (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (H : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) :
    SixGoalAfterDiveState p0 q e f z d x y w ∧ ∀ v, SixGoalReturnsLoose q e f v → SixGoalReturnsLoose p e f v := by
  rcases S with S | ⟨O, S⟩
  · refine ⟨S.next B four hχ hp hs es hq H ee ef, fun v hv => ?_⟩
    rcases S.next B four hχ hp hs es hq H ee ef with S' | ⟨O', -⟩
    · rw [S'.only B hv]; exact S.loose
    · exact absurd hv (O'.noLoose v)
  · have h : SixGoalComeBackOne (-1) q e f z ∧ (SixGoalComeBackTwo q e f z ∨ SixGoalAfterDiveWait q e f z d x y) := by
      rcases S with U | W
      · obtain ⟨h1, h2⟩ := sixGoalDives_next hχ hp hs four O U es hq H ee ef
        exact ⟨h1, Or.inl h2⟩
      · exact W.next B O four hχ hp hs es hq H ee ef
    exact ⟨Or.inr h, fun v hv => absurd hv (h.1.noLoose v)⟩

end Next

/-! ## The round of the first dive -/

section First

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {e f z d x y i j v : Fin n} {w : ℝ}

/-- The first of the two robots of the circle that do not dive: it sees `z`, and after the round it is Kept and not in the column of `d`. -/
theorem sixGoalAfterDive_firstKept (B : SixGoalAfterDiveBase p e f z d x y w) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (sd : ¬ SeesOpaque p d z)
    (sh : ∀ r, p r 0 ≠ p d 0 → |q d 0 - p d 0| < |p r 0 - p d 0| / 3) : SixGoalAfterDiveKept p q e f z x y w ∧ q d 0 ≠ q x 0 := by
  have O := B.one
  have hR := O.pos
  have on := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => O.on k hk.1 hk.2.1 hk.2.2
  have low := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => O.pair.low k hk.1 hk.2.1
  have colne : ∀ {i j}, (i ≠ e ∧ i ≠ f ∧ i ≠ z) → (j ≠ e ∧ j ≠ f ∧ j ≠ z) → i ≠ j → p i 0 ≠ p j 0 := fun hi hj ij h => ij (hp (sixGoalUnseen_column (on _ hi) (on _ hj) (low _ hi) (low _ hj) h))
  have sx : SeesOpaque p x z := by
    by_contra hn
    obtain ⟨-, h, hh, hx, nh, l⟩ := O.hidden hp B.xi.1 B.xi.2.1 B.xi.2.2 hn
    rcases (B.all h hh.1 hh.2.1).resolve_left hh.2.2 with h1 | h1 | h1
    · exact (O.hidden hp B.di.1 B.di.2.1 B.di.2.2 sd).1 (h1 ▸ nh)
    · exact hx h1
    · rw [h1] at l; exact B.nl (by unfold turn at l ⊢; linarith)
  have dc := colne B.di B.xi B.dx
  have s1 := sh x dc.symm
  have pos : 0 < |p x 0 - p d 0| := abs_pos.2 (sub_ne_zero.2 dc.symm)
  have a1 := abs_sub_abs_le_abs_sub (p x 0 - p d 0) (q d 0 - p d 0)
  rcases O.seesMove (col := col) (τ := τ) hχ hp hs B.xi.1 B.xi.2.1 B.xi.2.2 sx with r | ⟨M, C, irr, -⟩
  · have r : q x = p x := by rw [es]; exact r
    refine ⟨⟨by rw [r]; exact on x B.xi, Or.inl r⟩, fun h => ?_⟩
    rw [h, r] at s1; linarith
  · rw [← es] at M C irr
    obtain ⟨se, sf⟩ := O.seesEnds hp B.xi.1 B.xi.2.1 B.xi.2.2
    refine ⟨⟨C, Or.inr ⟨?_, irr, M.off e z B.xi.1.symm B.xi.2.2.symm O.zi.1.symm se sx, M.off f z B.xi.2.1.symm B.xi.2.2.symm O.zi.2.symm sf sx, fun _ =>
      M.off z y B.xi.2.2.symm B.xy.symm B.yi.2.2.symm sx (O.seesDisc hp B.xi.1 B.xi.2.1 B.xi.2.2 B.xy.symm (le_of_eq (on y B.yi)))⟩⟩, fun h => ?_⟩
    · have h1 := sixGoalComeBack_uvShort hR (M.short y (colne B.yi B.xi B.xy.symm))
      have h2 := B.uy
      have h3 := B.ux
      have h0 := B.w0
      have h4 := abs_sub (sixGoalComeBackU (p e) (p f) (p y)) (sixGoalComeBackU (p e) (p f) (p x))
      have h5 := abs_sub_abs_le_abs_sub (sixGoalComeBackU (p e) (p f) (q x)) (sixGoalComeBackU (p e) (p f) (p x))
      linarith
    · have s2 := M.short d dc
      rw [← h] at s2
      have h1 := abs_sub_le (p x 0) (q d 0) (p d 0)
      rw [abs_sub_comm (p x 0) (q d 0)] at h1
      rw [abs_sub_comm (p d 0) (p x 0)] at s2
      linarith

/-- **The state after the round of the first dive**, for every choice and all colours: `z` is outside, the three others are on the circle, and `d` leaves it in this round.  Then this is the round of `SixGoalAfterDiveBase`, and after it the
state is `SixGoalAfterDiveIn`. -/
theorem sixGoalAfterDive_first (O : SixGoalComeBackOne (-1) p e f z) (four : (fiveQuietInner e f).card = 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p)
    (H : Pair (-1) q e f) (ee : q e = p e) (ef : q f = p f) (hd : d ≠ e ∧ d ≠ f ∧ d ≠ z) (dv : ¬ OnCirc (p e) (p f) (q d)) :
    ∃ x y w, SixGoalAfterDiveBase p e f z d x y w ∧ SixGoalAfterDiveIn p q e f z d x y w := by
  have hR := O.pos
  have on := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => O.on k hk.1 hk.2.1 hk.2.2
  have low := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => O.pair.low k hk.1 hk.2.1
  obtain ⟨sd, -, rat⟩ := sixGoalDives_diver O hχ hp hs hd (by rw [← es]; exact dv)
  obtain ⟨sde, sdf⟩ := O.seesEnds hp hd.1 hd.2.1 hd.2.2
  have cd := on d hd
  obtain ⟨m2, ud, near, rad⟩ := ((sixGoalAfterDive_plane (χ := χ) (col := col) (τ := τ) hp O.pair hs hd.1 hd.2.1 sde sdf cd (fun k ke kf _ sk => O.on k ke kf fun h => sd (h ▸ sk))).resolve_left
    fun h => dv (by rw [es, h]; exact cd)).resolve_left fun h => dv (by rw [es]; exact h)
  rw [← es] at near rad
  obtain ⟨x, y, xi, yi, dx, dy, xy, all⟩ : ∃ x y, (x ≠ e ∧ x ≠ f ∧ x ≠ z) ∧ (y ≠ e ∧ y ≠ f ∧ y ≠ z) ∧ d ≠ x ∧ d ≠ y ∧ x ≠ y ∧ ∀ j, j ≠ e → j ≠ f → j = z ∨ j = d ∨ j = x ∨ j = y := by
    obtain ⟨g, h, k, B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 O.zi) O.pair O.out
    have g1 := B'.ai; have h1 := B'.bi; have k1 := B'.ci; have g2 := B'.az; have h2 := B'.bz; have k2 := B'.cz; have gh := B'.ab; have gk := B'.ac; have hk := B'.bc
    have al := B'.all
    rcases (al d hd.1 hd.2.1).resolve_left hd.2.2 with r | r | r <;> subst r
    · exact ⟨h, k, ⟨h1.1, h1.2, h2⟩, ⟨k1.1, k1.2, k2⟩, gh, gk, hk, al⟩
    · exact ⟨g, k, ⟨g1.1, g1.2, g2⟩, ⟨k1.1, k1.2, k2⟩, gh.symm, hk, gk, fun j a b => by have := al j a b; tauto⟩
    · exact ⟨g, h, ⟨g1.1, g1.2, g2⟩, ⟨h1.1, h1.2, h2⟩, gk.symm, hk.symm, gh, fun j a b => by have := al j a b; tauto⟩
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 / 5 / m := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 2 / 5 := by rw [hw, div_le_iff₀ (by linarith)]; linarith
  have w5 : 1 - 5 / 4 * w = 1 - 1 / m := by rw [hw]; ring
  have toU : ∀ {X : P}, |X 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → |sixGoalComeBackU (p e) (p f) X| < w := fun h => by
    unfold sixGoalComeBackU
    rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR, hw]; exact h
  have sees := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) (kd : k ≠ d) => O.seesDisc hp hd.1 hd.2.1 hd.2.2 kd (le_of_eq (on k hk))
  obtain ⟨nx, ox⟩ := near x xi.1 xi.2.1 dx.symm (sees x xi dx.symm)
  obtain ⟨ny, oy⟩ := near y yi.1 yi.2.1 dy.symm (sees y yi dy.symm)
  obtain ⟨l, le, lf, ld, lz, t, t0, t1, a0, a1⟩ := sixGoalCircle_hider hp O.pair (low d hd) sd
  have hl : l = x ∨ l = y := ((all l le lf).resolve_left lz).resolve_left ld
  have ul : |sixGoalComeBackU (p e) (p f) (p l)| < w := by
    rcases hl with h | h <;> rw [h]
    exacts [toU nx, toU ny]
  have tl : turn (p z) (p l) (p d) = 0 := by unfold turn; rw [a0, a1]; ring
  have sw : ∀ {X Y : P}, turn (p z) X Y = 0 → turn (p z) Y X = 0 := fun h => by unfold turn at h ⊢; linarith
  have B : SixGoalAfterDiveBase p e f z d x y w := ⟨O, hp, hd, xi, yi, dx, dy, xy, all, rat d hd, rat x xi, rat y yi, w0, w1, toU nx, toU ny, ⟨l, hl, tl⟩, fun h => by
    rcases hl with h1 | h1 <;> rw [h1] at tl
    · exact dy (hp (sixGoalComeBack_twoPlaces hR (on x xi) (on d hd) (on y yi) O.out (hp.ne dx.symm) (hp.ne xy) tl h))
    · exact dx (hp (sixGoalComeBack_twoPlaces hR (on y yi) (on d hd) (on x xi) O.out (hp.ne dy.symm) (hp.ne xy.symm) tl (sw h)))⟩
  have zv : 1 - 5 / 4 * w < sixGoalComeBackV (p e) (p f) (p z) := by
    refine sixGoalAfterDive_unitLine (u := sixGoalComeBackU (p e) (p f) (p z)) (t := t) (sixGoalComeBack_uvCirc hR (on d hd)) (sixGoalComeBack_uvCirc hR (on l ⟨le, lf, lz⟩)) (sixGoalComeBack_uvLow hR (low d hd))
      (sixGoalComeBack_uvLow hR (low l ⟨le, lf, lz⟩)) w0 w1 (toU ud) ul ?_ t0 t1 ?_ ?_
    · unfold sixGoalComeBackU
      rw [abs_div, abs_of_pos hR, div_lt_one hR]; exact O.midZ
    · unfold sixGoalComeBackU; rw [a0]; ring
    · unfold sixGoalComeBackV; rw [a1]; ring
  have moved : step5 χ n m col τ s p d ≠ p d := fun h => dv (by rw [es, h]; exact cd)
  have sh : ∀ r, p r 0 ≠ p d 0 → |q d 0 - p d 0| < |p r 0 - p d 0| / 3 := by
    rw [es]
    rcases sixGoalUnseen_kind hχ hp O.pair hs hd.1 hd.2.1 (Or.inl sde) moved with ⟨-, -, M⟩ | ⟨-, -, -, h | h⟩
    · exact M.short
    · exact h
    · exact absurd h.1 (by rw [← es]; exact dv)
  have cz : p z 0 ≠ p d 0 := fun h => ld (hp (sixGoalUnseen_column (on l ⟨le, lf, lz⟩) cd (low l ⟨le, lf, lz⟩) (low d hd) (by rw [a0, h]; ring)))
  have zz : q z = p z := by
    rw [es]
    by_contra hm
    obtain ⟨g', h', k', B'⟩ := sixGoalInside_base four (fiveQuiet_inner.2 O.zi) O.pair O.out
    rcases sixGoalSecond_shape B' hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
    · exact sd (sixGoalReturns_seers Q hp hd.1 hd.2.1 hd.2.2).1
    · exact sd (sixGoalReturns_seers Q hp hd.2.1 hd.1 hd.2.2).1
  obtain ⟨kx, cx⟩ := sixGoalAfterDive_firstKept B hχ hp hs es sd sh
  obtain ⟨ky, cy⟩ := sixGoalAfterDive_firstKept B.swap hχ hp hs es sd sh
  have im : (0 : ℝ) < 1 - 1 / m := by rw [← w5]; linarith
  have im1 : (1 : ℝ) - 1 / m ≤ 1 := by rw [← w5]; linarith
  refine ⟨x, y, w, B, H, ee, ef, zz, ⟨⟨hd.1, hd.2.1⟩, ?_, by rw [ee, ef]; exact dv⟩, ?_, zv, cx, cy, ?_, kx, ky, ox, oy⟩
  · rw [ee, ef]
    refine rad.trans (pow_le_pow_left₀ (mul_nonneg im.le hR.le) ?_ 2)
    exact mul_le_of_le_one_left hR.le im1
  · rw [w5]
    unfold sixGoalComeBackV
    rw [div_le_iff₀ hR]
    have h1 : (q d 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2 := by have := sq_nonneg (q d 0 - midX (p e) (p f)); linarith
    have h2 := neg_abs_le (q d 1 - p e 1)
    have h3 := abs_le_of_sq_le_sq h1 (mul_nonneg im.le hR.le)
    linarith
  · rw [zz]
    intro h
    have h1 := sh z cz
    rw [h] at h1
    have := abs_nonneg (p z 0 - p d 0)
    linarith

end First

/-! ## The run -/

section Run

variable {n m : ℕ} {p0 p : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b d i j k v x y z : Fin n} {r t u T : ℕ} {w : ℝ}

/-- **Before or after the first dive**: `z` is outside and the three others are on the circle, or the state is `SixGoalAfterDiveState`. -/
def SixGoalAfterDivePhase (p : Config n) (a b z : Fin n) : Prop :=
  SixGoalComeBackOne (-1) p a b z ∨ ∃ p0 d x y w, SixGoalAfterDiveBase p0 a b z d x y w ∧ SixGoalAfterDiveState p0 p a b z d x y w

/-- In both phases `z` is outside and the three others are in the disc. -/
theorem SixGoalAfterDivePhase.places (S : SixGoalAfterDivePhase p a b z) : ¬ InDisc (p a) (p b) (p z) ∧ ∀ k, k ≠ a → k ≠ b → k ≠ z → InDisc (p a) (p b) (p k) := by
  have one : SixGoalComeBackOne (-1) p a b z → ¬ InDisc (p a) (p b) (p z) ∧ ∀ k, k ≠ a → k ≠ b → k ≠ z → InDisc (p a) (p b) (p k) := fun O => ⟨O.out, fun k ka kb kz => le_of_eq (O.on k ka kb kz)⟩
  rcases S with O | ⟨p0, d, x, y, w, B, S | ⟨O, -⟩⟩
  · exact one O
  · refine ⟨S.out B, fun k ka kb kz => ?_⟩
    rcases (B.all k ka kb).resolve_left kz with h | h | h <;> rw [h]
    exacts [S.loose.2.1, le_of_eq (S.onX), le_of_eq (S.swap.onX)]
  · exact one O

/-- **One round**, for every choice, in which the ends rest: a round after a dive has no dive; a round before it has none either, or it is the round of the first dive. -/
theorem sixGoalAfterDive_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c (t + 1)) a b) (ee : c (t + 1) a = c t a ∧ c (t + 1) b = c t b) :
    (SixGoalComeBackOne (-1) (c t) a b z → SixGoalComeBackOne (-1) (c (t + 1)) a b z ∨
        ∃ d x y w, SixGoalAfterDiveBase (c t) a b z d x y w ∧ SixGoalAfterDiveState (c t) (c (t + 1)) a b z d x y w ∧ ∀ v, SixGoalReturnsLoose (c (t + 1)) a b v → v = d) ∧
      (∀ {p0 d x y w}, SixGoalAfterDiveBase p0 a b z d x y w → SixGoalAfterDiveState p0 (c t) a b z d x y w →
        SixGoalAfterDiveState p0 (c (t + 1)) a b z d x y w ∧ ∀ v, SixGoalReturnsLoose (c (t + 1)) a b v → SixGoalReturnsLoose (c t) a b v) := by
  obtain ⟨s, hs, es⟩ := hr.step t
  refine ⟨fun O => ?_, fun B S => S.next B four hχ (hr.inj t) hs es (hr.inj (t + 1)) H ee.1 ee.2⟩
  by_cases h : ∃ d, (d ≠ a ∧ d ≠ b ∧ d ≠ z) ∧ ¬ OnCirc (c t a) (c t b) (c (t + 1) d)
  · obtain ⟨d, hd, dv⟩ := h
    obtain ⟨x, y, w, B, S⟩ := sixGoalAfterDive_first O four hχ (hr.inj t) hs es H ee.1 ee.2 hd dv
    exact Or.inr ⟨d, x, y, w, B, Or.inl S, fun v => S.only B⟩
  · obtain ⟨g', h', k', B⟩ := sixGoalInside_base four (fiveQuiet_inner.2 O.zi) O.pair O.out
    refine Or.inl ⟨H, O.zi, by rw [ee.1, ee.2, es]; exact sixGoalDives_noWayIn O B hχ (hr.inj t) hs, fun k ka kb kz => ?_⟩
    rw [ee.1, ee.2]
    by_contra hn
    exact h ⟨k, ⟨ka, kb, kz⟩, hn⟩

/-- **After the first dive no robot dives any more**, for every choice and all colours: the state after a dive in the round `t` stays up to `T` while the ends rest, and who is strictly inside in a later round was so in the round `t`. -/
theorem sixGoalAfterDive_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c t) a b) (rest : ∀ r, t ≤ r → r ≤ T → c r a = c t a ∧ c r b = c t b)
    (B : SixGoalAfterDiveBase p0 a b z d x y w) (S : SixGoalAfterDiveState p0 (c t) a b z d x y w) (tr : t ≤ r) (rT : r ≤ T) :
    SixGoalAfterDiveState p0 (c r) a b z d x y w ∧ ∀ v, SixGoalReturnsLoose (c r) a b v → SixGoalReturnsLoose (c t) a b v := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  induction r, tr using Nat.le_induction with
  | base => exact ⟨S, fun v => id⟩
  | succ r tr ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := (sixGoalAfterDive_step hχ hr four (pr (r + 1) (by omega) rT) (still r tr (by omega))).2 B h1
    exact ⟨h3, fun v hv => h2 v (h4 v hv)⟩

/-- **From one robot outside and three on the circle on**, for every choice and all colours: in every round up to `T` the state is before or after the first dive, while the ends rest. -/
theorem sixGoalAfterDive_phase (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalComeBackOne (-1) (c u) a b z) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (ut : u ≤ t) (tT : t ≤ T) : SixGoalAfterDivePhase (c t) a b z := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr S.pair rest
  induction t, ut using Nat.le_induction with
  | base => exact Or.inl S
  | succ t ut ih =>
    obtain ⟨h1, h2⟩ := sixGoalAfterDive_step (z := z) hχ hr four (pr (t + 1) (by omega) tT) (still t ut (by omega))
    rcases ih (by omega) with O | ⟨p0, d, x, y, w, B, S'⟩
    · rcases h1 O with O' | ⟨d, x, y, w, B, S', -⟩
      · exact Or.inl O'
      · exact Or.inr ⟨_, d, x, y, w, B, S'⟩
    · exact Or.inr ⟨p0, d, x, y, w, B, (h2 B S').1⟩

/-- **The dives** from the round `u` to `T`: the pairs of a round and a robot that is on the circle in this round and strictly inside after it. -/
def sixGoalAfterDiveDives (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset (ℕ × Fin n) :=
  (Finset.Ico u T ×ˢ Finset.univ).filter fun r => OnCirc (c r.1 a) (c r.1 b) (c r.1 r.2) ∧ SixGoalReturnsLoose (c (r.1 + 1)) a b r.2

/-- **At most one dive**, for every choice and all colours: six robots, or any number with four robots between the ends; in the round `u` one robot `z` is outside the disc and the three others are on the circle, and the ends rest from `u`
to `T`.  Then in all these rounds together at most one robot goes from the circle to the inside, and it does so once. -/
theorem sixGoalAfterDive_oneDive (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k)) : (sixGoalAfterDiveDives c a b u T).card ≤ 1 := by
  have S : SixGoalComeBackOne (-1) (c u) a b z := ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  -- the state after a dive, and who dives
  have after : ∀ r v, (r, v) ∈ sixGoalAfterDiveDives c a b u T → (u ≤ r ∧ r < T) ∧ ∃ d x y w, SixGoalAfterDiveBase (c r) a b z d x y w ∧ SixGoalAfterDiveState (c r) (c (r + 1)) a b z d x y w ∧
      ∀ v, SixGoalReturnsLoose (c (r + 1)) a b v → v = d := fun r v hv => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
    have h1 := Finset.mem_Ico.1 (Finset.mem_product.1 h1).1
    refine ⟨h1, ?_⟩
    obtain ⟨k1, k2⟩ := sixGoalAfterDive_step (z := z) hχ hr four (pr (r + 1) (by omega) h1.2) (still r h1.1 h1.2)
    rcases sixGoalAfterDive_phase hχ hr four S rest h1.1 h1.2.le with O | ⟨p0, d, x, y, w, B, S'⟩
    · exact (k1 O).resolve_left fun O' => O'.noLoose v h3
    · exact absurd h2 ((k2 B S').2 v h3).2.2
  have key : ∀ r v r' v', (r, v) ∈ sixGoalAfterDiveDives c a b u T → (r', v') ∈ sixGoalAfterDiveDives c a b u T → r < r' → False := fun r v r' v' h h' lt => by
    obtain ⟨h1, d, x, y, w, B, S', -⟩ := after r v h
    obtain ⟨h0, h2, h3⟩ := Finset.mem_filter.1 h'
    have h0 := Finset.mem_Ico.1 (Finset.mem_product.1 h0).1
    have rr := rest (r + 1) (by omega) (by omega)
    obtain ⟨S2, -⟩ := sixGoalAfterDive_run (t := r + 1) (T := T) (r := r') hχ hr four (pr _ (by omega) (by omega)) (fun s a1 a2 => ⟨(rest s (by omega) a2).1.trans rr.1.symm, (rest s (by omega) a2).2.trans rr.2.symm⟩) B S' lt h0.2.le
    exact (((sixGoalAfterDive_step (z := z) hχ hr four (pr (r' + 1) (by omega) h0.2) (still r' h0.1 h0.2)).2 B S2).2 v' h3).2.2 h2
  refine Finset.card_le_one.2 fun ⟨r, v⟩ h ⟨r', v'⟩ h' => ?_
  rcases Nat.lt_trichotomy r r' with lt | rfl | lt
  · exact (key r v r' v' h h' lt).elim
  · obtain ⟨-, d, x, y, w, -, -, un⟩ := after r v h
    rw [un v (Finset.mem_filter.1 h).2.2, un v' (Finset.mem_filter.1 h').2.2]
  · exact (key r' v' r v h' h lt).elim

/-- **`z` never comes in, and nobody leaves the disc**, for every choice and all colours, with the hypotheses of `sixGoalAfterDive_oneDive`, however often `z` moves and whoever dives. -/
theorem sixGoalAfterDive_places (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k)) (ut : u ≤ t) (tT : t ≤ T) :
    ¬ InDisc (c t a) (c t b) (c t z) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ z → InDisc (c t a) (c t b) (c t k) := by
  obtain ⟨h1, h2⟩ := (sixGoalAfterDive_phase hχ hr four ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩ rest ut tT).places
  exact ⟨h1, fun k hk kz => h2 k (fiveQuiet_inner.1 hk).1 (fiveQuiet_inner.1 hk).2 kz⟩

/-- **The two counts without `SixGoalComeBackPlain`**, for every choice and all colours, with the hypotheses of `sixGoalAfterDive_oneDive`: no robot comes into the disc from `u` to `T`, and each robot moves at most sixteen times outside
it. -/
theorem sixGoalAfterDive_counts (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k)) (uT : u ≤ T) (hj : j ∈ fiveQuietInner a b) :
    (sixGoalComeBackIns c a b j u T).card = 0 ∧ (sixGoalComeBackOut c a b j u T).card ≤ 16 := by
  have h0 : (sixGoalComeBackIns c a b j u T).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr'
    obtain ⟨r0, r1, r2⟩ := Finset.mem_filter.1 hr'
    have r0 := Finset.mem_Ico.1 r0
    by_cases jz : j = z
    · rw [jz] at r2; exact (sixGoalAfterDive_places (t := r + 1) hχ hr four H rest hz out on (by omega) (by omega)).1 r2
    · exact r1 ((sixGoalAfterDive_places (t := r) hχ hr four H rest hz out on r0.1 r0.2.le).2 j hj jz)
  have := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  exact ⟨h0, by omega⟩

/-- **After the first dive**, for every choice and all colours: in the round `t` one robot `z` is outside and the three others are on the circle, in the round `t + 1` the robot `i` is strictly inside, and the ends rest from `t` to `T`.
Then from `t + 1` to `T` no robot dives, nobody but `i` is strictly inside, `z` is outside, and the others are in the disc. -/
theorem sixGoalAfterDive_noDive (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c t) a b) (rest : ∀ r, t ≤ r → r ≤ T → c r a = c t a ∧ c r b = c t b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c t a) (c t b) (c t z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k)) (hi : SixGoalReturnsLoose (c (t + 1)) a b i) (tT : t < T) :
    sixGoalAfterDiveDives c a b (t + 1) T = ∅ ∧ (∀ r, t + 1 ≤ r → r ≤ T → ∀ v, SixGoalReturnsLoose (c r) a b v → v = i) ∧
      ∀ r, t + 1 ≤ r → r ≤ T → ¬ InDisc (c r a) (c r b) (c r z) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ z → InDisc (c r a) (c r b) (c r k) := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  have S : SixGoalComeBackOne (-1) (c t) a b z := ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
  obtain ⟨d, x, y, w, B, S', un⟩ := ((sixGoalAfterDive_step (z := z) hχ hr four (pr (t + 1) (by omega) tT) (still t le_rfl tT)).1 S).resolve_left fun O => O.noLoose i hi
  have rr := rest (t + 1) (by omega) tT
  have R := fun r (h1 : t + 1 ≤ r) (h2 : r ≤ T) => sixGoalAfterDive_run (t := t + 1) (T := T) (r := r) hχ hr four (pr _ (by omega) tT)
    (fun s a1 a2 => ⟨(rest s (by omega) a2).1.trans rr.1.symm, (rest s (by omega) a2).2.trans rr.2.symm⟩) B S' h1 h2
  refine ⟨Finset.eq_empty_iff_forall_notMem.2 fun ⟨r, v⟩ hv => ?_, fun r h1 h2 v hv => (un v ((R r h1 h2).2 v hv)).trans (un i hi).symm, fun r h1 h2 => sixGoalAfterDive_places hχ hr four H rest hz out on (by omega) h2⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
  have h1 := Finset.mem_Ico.1 (Finset.mem_product.1 h1).1
  exact (((sixGoalAfterDive_step (z := z) hχ hr four (pr (r + 1) (by omega) h1.2) (still r (by omega) h1.2)).2 B (R r h1.1 h1.2.le).1).2 v h3).2.2 h2

end Run


end

end MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
