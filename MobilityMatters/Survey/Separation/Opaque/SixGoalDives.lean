module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, dives while a robot moves outside

Hub task #7633 (continues #7584), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the
step into the disc, here called a dive, is our version of stage 5).

**PARTIAL.  Item (3) of the task is proved: one robot `z` is outside the disc and MOVES, the three others are on the circle, nobody is strictly inside at the start.**  For every choice and all colours, so also for ends of one
colour and a second colour in the team: `z` does not come in before one of the three others has dived; once two of the three are on irrational places nobody dives any more, however `z` moves; the round of the first dive has one diver.
**Items (1), a bound on the number of ALL dives, and (2), the bounds of `sixGoalComeBack_threeIns` and `_outAll` without `SixGoalComeBackPlain`, stay OPEN for ends of one colour and a second colour in the team.**  Here (2) is proved
only for windows in which nobody has dived yet.  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, and every robot has its view as it is or turned over (`s i = ±1`).  "The circle" is the circle over the ends, "the disc" its closed disc.
"Rational" is `FiveSingleBlindRat`: the angle of the place on the circle is a rational multiple of `π`.  "Rest window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `u` (the ends
are level, all others strictly lower and between their columns), and the ends rest from `u` to `T`.  "One" (`SixGoalComeBackOne`): `Pair`, `z` between the ends and outside the disc, all others between the ends on the circle.
"Near", "Two": `SixGoalComeBackNear`, `SixGoalComeBackTwo`.  "Shape" (`SixGoalSecondShape`): what a move of `z` outside needs: columns in the order `k`, `z`, `h`, `g`; `g` and `k` level and the ends of the view of `z`; `h` hides one end from
it, `k` the other; `z` lowest.  "Own circle": the circle over `k` and `g`.  "Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside the disc.

| source | Lean name | status |
|---|---|---|
| **(3) no dive after two robots are on irrational places, however `z` moves**: up to `T` the three others stay on the circle, `z` stays outside, nobody is loose | `sixGoalDives_never` | PROVED, hypotheses: Rest window; in the round `u`: `z` between the ends and outside the disc, the three others on the circle, two of them on irrational places |
| **(3) `z` comes in only after a dive**, wherever the three others are on the circle | `sixGoalDives_staysOut` | PROVED, hypotheses: Rest window; `z` between the ends, outside in the round `u`; in every round from `u` to before `T` the three others are on the circle |
| **(3) the first dive**: one robot dives, it is not `z` and did not see `z`, all three were on rational places, and `z` stays outside in this round | `sixGoalDives_first` | PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` in the round `t`, the ends rest in it, `z` outside and the three others on the circle in the round `t`, somebody is loose in the round `t + 1` |
| (3) read backwards: if somebody is loose in the round `T`, then in every round before with `z` outside and the three on the circle at most one of the three was on an irrational place | `sixGoalDives_before` | PROVED, hypotheses: Rest window; `z` between the ends; the rest in this line |
| (2) for such windows, without `SixGoalComeBackPlain`: no way in, and at most 16 moves of one robot outside | `sixGoalDives_counts`; `sixGoalDives_countsBefore` | PROVED, hypotheses: those of `sixGoalDives_never` and `u ≤ T`; those of `sixGoalDives_staysOut` and `u ≤ T` |
| (1) a bound on the number of all dives, or an endless run with dives for ever | no name | OPEN |
| (2) from any start, for ends of one colour and a second colour | no name | OPEN |
| one round with Two, and all rounds | `sixGoalDives_next`, `sixGoalDives_run` | PROVED, hypotheses: One and Two before, `Chooser χ`, four robots between the ends; `_next`: Round, distinct positions and `Pair` after the round, the ends rest; `_run`: `Run`, the ends rest |
| Two stays when `z` moves | `sixGoalDives_twoMove` | PROVED, hypotheses: One before and after, Shape, Two, `Chooser χ`, Round, `z` moves, distinct positions after, the ends rest |
| `z` stays beyond the tangent in the place of `h`, before and after the step of `h`; so it does not come in | `sixGoalDives_nearAfter`, `sixGoalDives_noWayIn`, `sixGoalDives_nearOut` | PROVED, hypotheses: One, `Chooser χ`, Round; `_nearAfter`: Shape, `z` moves, the new place of `h` is on the circle, lower than the ends, and its step is short; `_noWayIn`: `SixGoalInsideBase`; `_nearOut`: in the statement |
| who dives from One; two do not dive in one round | `sixGoalDives_diver`, `sixGoalDives_oneDiver`, `sixGoalDives_four` | PROVED, hypotheses: One, `Chooser χ`, Round, the robots leave the circle; `_oneDiver`: at most four robots between the ends; `_four`: in the statement |
| the step of `z`: down; or from a rational place of its own circle, along it by a small step or onto the circle of half its radius, on which `h` is | `sixGoalDives_downShape`, `sixGoalDives_own`, `SixGoalDivesOwn` | PROVED, hypotheses: `Chooser χ`, Round, the robot moves; `_downShape`: Shape, `h` not on the own circle; `_own`: in the statement |
| a step from the circle with a loose robot in sight: a dive needs rational places of all in sight on the circle and the radius `r / N` for the loose ones, `N` the number of colours in sight | `sixGoalDives_inStep`, `sixGoalDives_inFrame`, `sixGoalDives_legal`, `sixGoalDives_ownFrame` | PROVED, hypotheses in the statements; `_inStep` is not used above, it is for the open part; `_inFrame` serves only `_inStep` |
| the numbers of Shape in the coordinates of the unit disc | `SixGoalDivesNumbers`, `sixGoalDives_numbers`, `sixGoalDives_ownCoords`, `sixGoalDives_ownSlide`, `sixGoalDivesX`, `sixGoalDives_x...` | PROVED, hypotheses in the statements |
| estimates on the unit circle; `_unitFar` is not used above, it is for the open part | `sixGoalDives_unit...` | PROVED, hypotheses in the statements |
| the other side | `sixGoalDives_nearSwap`, `_oneSwap`, `_twoSwap`, `SixGoalDivesOwn.swap` | PROVED, hypotheses in the statements |

## The argument

Take the disc over the ends as unit disc, `k = (-c, d)`, `g = (c, d)` with `d > 0` the depth, and `h = (x, y)`.  The robot `z` is on the line from `e = (1, 0)` through `h` and on the line from `f` through `k`, beyond both.  If it is not on its own
circle it goes down, by less than a third of its way to every other column to the side.  If it is, then `z = (-c², d (1 + c))`, and its step along this circle is small against `c d²`; or it goes to the circle of half the radius, but then
`h` is on that circle, which fixes `c` between 0.26 and 0.27.  In each case `z` is after the round still beyond the tangent in the new place of `h`, so it is outside.  This is `sixGoalDives_nearAfter`.

A robot that is on an irrational place and beyond whose tangent `z` is stays such a robot.  If `z` moves and `k` is on a rational place, `h` and `k` are both near, and their lines through `z` meet the circle again in the ends, which are
rational places; so Two can only hold because `h` is irrational, and this stays.  If `k` is irrational, so is `g`, which is level with it, and both stay irrational, because all robots see `z` in such a round.  The rounds in which `z`
rests are those of `sixGoalComeBack_noDive` (#7584).

An exact search with the rules of a dive (a relaxation, four seeds, 40968 rounds; note at #7633) found no run with more than two dives and no cycle.  That is no proof and nothing here rests on it.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalDives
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
noncomputable section
open Classical

/-! ## Plane geometry in the unit circle -/

section Unit

variable {x y x' y' t δ D ρ c d zx zy wx wy : ℝ}

theorem sixGoalDives_unitAbs (h : x ^ 2 + y ^ 2 = 1) : |x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg y]

/-- How far a step along the circle is from its start: `1 - X · X'` is at most a third of the step to the side, if this is less than a third of the way to both ends. -/
theorem sixGoalDives_unitShort (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (s1 : 3 * |x' - x| < 1 - x) (s0 : 3 * |x' - x| < 1 + x) :
    0 ≤ 1 - (x * x' + y * y') ∧ 3 * (1 - (x * x' + y * y')) ≤ |x' - x| := by
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (x * x' + y * y') := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  obtain ⟨r, hr⟩ : ∃ r, r = |x' - x| := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact abs_nonneg _
  have r2 : r ^ 2 = (x' - x) ^ 2 := by rw [hr, sq_abs]
  have b := abs_le.1 (le_of_eq hr.symm)
  rw [← hr] at s1 s0
  rw [← hq, ← hr]
  refine ⟨q0, ?_⟩
  have k : q * (1 - x * x' + y * y') = r ^ 2 := by rw [r2, hq]; linear_combination (-(1 - x' ^ 2)) * h - y ^ 2 * h'
  have yy : 0 < y * y' := mul_pos y0 y0'
  have a : 3 * r ≤ 1 - x * x' := by
    rcases le_total 0 x with p | p <;> nlinarith
  by_contra hn
  push Not at hn
  have : r * (3 * r) < 3 * q * (1 - x * x' + y * y') := by
    rcases r0.eq_or_lt with e | e
    · rw [← e] at hn a ⊢
      have : 0 < q := by linarith
      have : 0 < 1 - x * x' + y * y' := by linarith
      rw [zero_mul]; positivity
    · exact mul_lt_mul hn (by linarith) (by linarith) (by linarith)
  nlinarith

/-- `(x, y)` is on the segment from the end `(1, 0)` to an outside place.  The robot there makes a short step along the circle to `(x', y')`, the outside robot a step to the side by less than a third of the way to its column, and down:
the outside robot is still beyond the tangent. -/
theorem sixGoalDives_unitDown (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (s1 : 3 * |x' - x| < 1 - x) (s0 : 3 * |x' - x| < 1 + x)
    (s2 : 3 * |x' - x| < t * (1 - x)) (sd : 3 * |δ| < t * (1 - x)) (D0 : 0 ≤ D) : 1 < x' * (x + t * (x - 1) + δ) + y' * (y + t * y + D) := by
  obtain ⟨q0, q1⟩ := sixGoalDives_unitShort h h' y0 y0' s1 s0
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (x * x' + y * y') := ⟨_, rfl⟩
  have e : x' * (x + t * (x - 1) + δ) + y' * (y + t * y + D) = 1 - q + t * (1 - q - x') + x' * δ + y' * D := by rw [hq]; ring
  rw [e]
  rw [← hq] at q0 q1
  have a0 : 0 < 1 - x := by nlinarith
  have t0 : 0 < t := by
    by_contra k
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 k)) a0.le
    linarith [abs_nonneg δ]
  have x1 : |x'| ≤ 1 := sixGoalDives_unitAbs h'
  have b1 : -|δ| ≤ x' * δ := by
    have : |x' * δ| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) x1
    linarith [neg_abs_le (x' * δ)]
  have b2 : 0 ≤ y' * D := mul_nonneg y0'.le D0
  have b3 : t * (|x' - x|) * 3 ≤ t * (1 - x) := by nlinarith
  have b4 : t * (3 * q) ≤ t * |x' - x| := mul_le_mul_of_nonneg_left q1 t0.le
  have b5 : t * (x' - x) ≤ t * |x' - x| := mul_le_mul_of_nonneg_left (le_abs_self _) t0.le
  have b6 : 0 < t * (1 - x) := mul_pos t0 a0
  nlinarith

/-- The places of the shape of a move of a robot `(zx, zy)` that is on its own circle: `(-c, d)` and `(c, d)` are the two level robots on the unit circle. -/
theorem sixGoalDives_unitOwn (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (l : (zx + 1) * d = zy * (1 - c)) (ne : -c < zx) (C : zx ^ 2 + (zy - d) ^ 2 = c ^ 2) : zx = -c ^ 2 ∧ zy = d * (1 + c) := by
  have c1 : 0 < 1 - c := by nlinarith
  have k : (zx + c) * (2 * (1 - c) * (zx + c ^ 2)) = 0 := by
    have e : (zy - d) * (1 - c) = d * (zx + c) := by linear_combination -l
    have e2 : (zy - d) ^ 2 * (1 - c) ^ 2 = d ^ 2 * (zx + c) ^ 2 := by rw [← mul_pow, e]; ring
    linear_combination (1 - c) ^ 2 * C - e2 - (zx + c) ^ 2 * cd
  have z : zx = -c ^ 2 := by
    have := (mul_eq_zero.1 k).resolve_left (by linarith)
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  refine ⟨z, ?_⟩
  have : (1 - c) * (zy - d * (1 + c)) = 0 := by rw [z] at l; linear_combination -l
  linarith [(mul_eq_zero.1 this).resolve_left c1.ne']

/-- The numbers of this shape. -/
theorem sixGoalDives_unitShape (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (h : x ^ 2 + y ^ 2 = 1) (a0 : x < 1) (e1 : x + t * (x - 1) = -c ^ 2) (e2 : y + t * y = d * (1 + c)) :
    t * (1 + c ^ 2) = c * d ^ 2 ∧ 0 < t ∧ 3 * t ≤ 1 ∧ t * (1 - x) * (1 + t) = c * d ^ 2 ∧ y * (c * d) = (1 + c) * (t * (1 - x)) := by
  have k1 : (1 + t) * (1 - x) = 1 + c ^ 2 := by linear_combination -e1
  have t1 : 0 < 1 + t := by
    by_contra k
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 k)) (sub_pos.2 a0).le
    nlinarith
  have k2 : t * (1 - x) * (1 + t) = c * d ^ 2 := by
    have : (x + t * (x - 1)) ^ 2 + (y + t * y) ^ 2 = 1 + 2 * (t * (1 - x) * (1 + t)) := by linear_combination (1 + t) ^ 2 * h
    rw [e1, e2] at this
    linear_combination (-1 / 2) * this + ((c ^ 2 + 1) / 2) * cd
  have k3 : t * (1 + c ^ 2) = c * d ^ 2 := by rw [← k1]; linear_combination k2
  have t0 : 0 < t := by
    by_contra k
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 k)) (by positivity : 0 ≤ 1 + c ^ 2)
    have : 0 < c * d ^ 2 := by positivity
    linarith
  refine ⟨k3, t0, ?_, k2, ?_⟩
  · have : 3 * (c * d ^ 2) ≤ 1 + c ^ 2 := by
      have : d ^ 2 = 1 - c ^ 2 := by linarith
      rw [this]; nlinarith [mul_nonneg c0.le (sq_nonneg (c - 1 / 2)), sq_nonneg (c - 1 / 2)]
    rw [← k3] at this
    nlinarith [sq_nonneg c]
  · have : (1 + t) * (y * (c * d)) = (1 + t) * ((1 + c) * (t * (1 - x))) := by linear_combination (c * d) * e2 - (1 + c) * k2
    exact mul_left_cancel₀ t1.ne' this

/-- After its short step the robot of the circle is not much lower than before. -/
theorem sixGoalDives_unitHigh {T : ℝ} (c0 : 0 < c) (d0 : 0 < d) (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 < y) (e2 : y + t * y = d * (1 + c))
    (t0 : 0 < t) (t1 : 3 * t ≤ 1) (k2 : T * (1 + t) = c * d ^ 2) (s2 : 3 * |x' - x| < T) : y' ≤ 28 / 25 * y := by
  have cd0 : 0 < c * d ^ 2 := by positivity
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have f1 : (x - x') * (x + x') ≤ |x' - x| * 2 := by
    have a1 : |(x - x') * (x + x')| = |x' - x| * |x + x'| := by rw [abs_mul, abs_sub_comm]
    have a2 : |x + x'| ≤ 2 := (abs_add_le _ _).trans (by linarith [sixGoalDives_unitAbs h, sixGoalDives_unitAbs h'])
    exact (le_abs_self _).trans (by rw [a1]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _))
  have f2 : 2 / 3 * T ≤ 159 / 625 * y ^ 2 := by
    have p : 0 < (1 + t) ^ 2 := by positivity
    have g1 : T * (1 + t) ^ 2 = c * d ^ 2 * (1 + t) := by rw [← k2]; ring
    have g2 : y ^ 2 * (1 + t) ^ 2 = d ^ 2 * (1 + c) ^ 2 := by rw [show d ^ 2 * (1 + c) ^ 2 = (d * (1 + c)) ^ 2 by ring, ← e2]; ring
    have g3 : c * d ^ 2 * (1 + t) ≤ c * d ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left (by linarith) cd0.le
    have g4 : 8 / 9 * (c * d ^ 2) ≤ 159 / 625 * (d ^ 2 * (1 + c) ^ 2) := by
      have : 8 / 9 * c ≤ 159 / 625 * (1 + c) ^ 2 := by linarith [sq_nonneg (c - 1), show (1 + c) ^ 2 = (c - 1) ^ 2 + 4 * c by ring]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg d); linarith
    refine le_of_mul_le_mul_right ?_ p
    have g5 : 2 / 3 * T * (1 + t) ^ 2 = 2 / 3 * (T * (1 + t) ^ 2) := by ring
    have g6 : 159 / 625 * y ^ 2 * (1 + t) ^ 2 = 159 / 625 * (y ^ 2 * (1 + t) ^ 2) := by ring
    rw [g5, g6, g1, g2]; linarith
  rw [show (28 / 25 * y) ^ 2 = 784 / 625 * y ^ 2 by ring]
  linarith [show (x - x') * (x + x') = x ^ 2 - x' ^ 2 by ring]

/-- How much the shift of the outside robot along its own circle can rise. -/
theorem sixGoalDives_unitRise (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (hδ : δ = wx + c ^ 2) (hρ : ρ = d * (1 + c) - wy)
    (W : wx ^ 2 + (wy - d) ^ 2 = c ^ 2) (wd : d < wy) (δ1 : |δ| ≤ 3 / 25 * (c * d ^ 2)) : ρ ≤ c * d * (6 / 25 * c + 9 / 625 * d ^ 2) := by
  have p0 : 0 < c * d := by positivity
  refine le_of_mul_le_mul_left ?_ p0
  have u : ρ * (d * c + (wy - d)) = -(2 * c ^ 2 * δ) + δ ^ 2 := by
    rw [hρ, hδ]; linear_combination (c ^ 2) * cd - W
  have w1 : 2 * c ^ 2 * -δ ≤ 2 * c ^ 2 * (3 / 25 * (c * d ^ 2)) := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le δ]) (by positivity)
  have w2 : δ ^ 2 ≤ (3 / 25 * (c * d ^ 2)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) δ1 2
  have w3 : (c * d) * (c * d * (6 / 25 * c + 9 / 625 * d ^ 2)) = 2 * c ^ 2 * (3 / 25 * (c * d ^ 2)) + (3 / 25 * (c * d ^ 2)) ^ 2 := by ring
  rcases le_total 0 ρ with p | p
  · have : 0 ≤ ρ * (wy - d) := mul_nonneg p (by linarith)
    linarith
  · have : c * d * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p0.le p
    have : 0 ≤ (c * d) * (c * d * (6 / 25 * c + 9 / 625 * d ^ 2)) := by positivity
    linarith

/-- The outside robot shifts along its own circle, by the bound of the program: it is still beyond the tangent of the robot `(x', y')`. -/
theorem sixGoalDives_unitSlide (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (e1 : x + t * (x - 1) = -c ^ 2) (e2 : y + t * y = d * (1 + c))
    (s1 : 3 * |x' - x| < 1 - x) (s0 : 3 * |x' - x| < 1 + x) (s2 : 3 * |x' - x| < t * (1 - x)) (W : wx ^ 2 + (wy - d) ^ 2 = c ^ 2) (wd : d < wy) (sw : (wx + c ^ 2) ^ 2 ≤ c ^ 2 * d ^ 4 / 72) :
    1 < x' * wx + y' * wy := by
  have a0 : 0 < 1 - x := by nlinarith
  obtain ⟨-, t0, t1, k2, k3⟩ := sixGoalDives_unitShape cd c0 d0 h (by linarith) e1 e2
  obtain ⟨q0, q1⟩ := sixGoalDives_unitShort h h' y0 y0' s1 s0
  obtain ⟨T, hT⟩ : ∃ T, T = t * (1 - x) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (x * x' + y * y') := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = wx + c ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = d * (1 + c) - wy := ⟨_, rfl⟩
  have e : x' * wx + y' * wy = 1 - q + t * (1 - q - x') + x' * δ - y' * ρ := by
    rw [hq, hδ, hρ]; linear_combination (-x') * e1 - y' * e2
  rw [e]
  rw [← hq] at q0 q1
  rw [← hT] at k2 k3 s2
  rw [← hδ] at sw
  have T0 : 0 < T := by rw [hT]; exact mul_pos t0 a0
  have c1 : c < 1 := by by_contra k; nlinarith [pow_pos d0 2]
  have cd0 : 0 < c * d ^ 2 := by positivity
  have T1 : c * d ^ 2 ≤ 4 / 3 * T := by
    have := mul_le_mul_of_nonneg_left t1 T0.le
    rw [← k2]; linarith
  have δ1 : |δ| ≤ 3 / 25 * (c * d ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : 0 ≤ c ^ 2 * d ^ 4 := by positivity
    rw [show (3 / 25 * (c * d ^ 2)) ^ 2 = 9 / 625 * (c ^ 2 * d ^ 4) by ring]; linarith
  have x1 : |x'| ≤ 1 := sixGoalDives_unitAbs h'
  have b1 : -(4 / 25 * T) ≤ x' * δ := by
    have : |x' * δ| ≤ |δ| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) x1
    linarith [neg_abs_le (x' * δ)]
  have b2 : 20 / 27 * T ≤ -q + t * (1 - q - x') := by
    have c3 : t * (x' - x) ≤ 1 / 3 * |x' - x| := by
      have := mul_le_mul_of_nonneg_left (le_abs_self (x' - x)) t0.le
      have := mul_le_mul_of_nonneg_right t1 (abs_nonneg (x' - x))
      linarith
    have c4 : t * q ≤ 1 / 3 * q := by have := mul_le_mul_of_nonneg_right t1 q0; linarith
    have : -q + t * (1 - q - x') = T - q - t * q - t * (x' - x) := by rw [hT]; ring
    rw [this]; linarith
  have b3 : y' * ρ ≤ 27 / 50 * T := by
    have r2 := sixGoalDives_unitRise cd c0 d0 hδ hρ W wd δ1
    have r3 := sixGoalDives_unitHigh c0 d0 h h' y0 e2 t0 t1 k2 (by linarith)
    have r4 : (1 + c) * (6 / 25 * c + 9 / 625 * d ^ 2) ≤ 12 / 25 := by
      have c2 : 0 ≤ c * (1 - c) := mul_nonneg c0.le (by linarith)
      have c3 : c ^ 2 * (1 - c) ≤ 1 - c := mul_le_of_le_one_left (by linarith) (by nlinarith)
      rw [show d ^ 2 = 1 - c ^ 2 by linarith]
      linarith [show (1 + c) * (6 / 25 * c + 9 / 625 * (1 - c ^ 2)) = 12 / 25 - 291 / 625 * (1 - c) - 132 / 625 * (c * (1 - c)) + 9 / 625 * (c ^ 2 * (1 - c)) by ring]
    have r5 : 0 ≤ c * d * (6 / 25 * c + 9 / 625 * d ^ 2) := by positivity
    calc y' * ρ ≤ y' * (c * d * (6 / 25 * c + 9 / 625 * d ^ 2)) := mul_le_mul_of_nonneg_left r2 y0'.le
      _ ≤ 28 / 25 * y * (c * d * (6 / 25 * c + 9 / 625 * d ^ 2)) := mul_le_mul_of_nonneg_right r3 r5
      _ = 28 / 25 * (y * (c * d)) * (6 / 25 * c + 9 / 625 * d ^ 2) := by ring
      _ = 28 / 25 * T * ((1 + c) * (6 / 25 * c + 9 / 625 * d ^ 2)) := by rw [k3]; ring
      _ ≤ 28 / 25 * T * (12 / 25) := mul_le_mul_of_nonneg_left r4 (by positivity)
      _ ≤ 27 / 50 * T := by linarith
  linarith

/-- If the robot `(x, y)` is on the circle of half the radius inside the own circle of the outside robot, there is only one such shape. -/
theorem sixGoalDives_unitRoot (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (h : x ^ 2 + y ^ 2 = 1) (k1 : t * (1 + c ^ 2) = c * d ^ 2) (e2 : y + t * y = d * (1 + c)) (c2 : c < 1 / 2)
    (H : x ^ 2 + (y - d) ^ 2 = c ^ 2 / 4) : 13 / 50 < c ∧ c < 27 / 100 := by
  have dd : d ^ 2 = 1 - c ^ 2 := by linarith
  have F : 3 - 13 * c + 3 * c ^ 2 + 13 * c ^ 3 = 0 := by
    have g1 : 2 * d * y = 2 - 5 / 4 * c ^ 2 := by linear_combination h - H + cd
    have g2 : (1 + t) * (1 + c ^ 2) = 1 + c + c ^ 2 - c ^ 3 := by rw [dd] at k1; linear_combination k1
    have g3 : (2 - 5 / 4 * c ^ 2) * (1 + c + c ^ 2 - c ^ 3) = 2 * (1 - c ^ 2) * (1 + c) * (1 + c ^ 2) := by
      rw [← g1, ← g2, ← dd]; linear_combination (2 * d * (1 + c ^ 2)) * e2
    have : c ^ 2 * (3 - 13 * c + 3 * c ^ 2 + 13 * c ^ 3) = 0 := by linear_combination 4 * g3
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  constructor
  · by_contra k; push Not at k
    have := pow_pos c0 3
    have := pow_pos c0 2
    nlinarith
  · by_contra k; push Not at k
    have a1 : 0 ≤ (c - 27 / 100) * (1 / 2 - c) := mul_nonneg (by linarith) (by linarith)
    have a2 := mul_nonneg c0.le a1
    nlinarith

/-- The numbers of this shape. -/
theorem sixGoalDives_unitNumbers (cd : c ^ 2 + d ^ 2 = 1) (d0 : 0 < d) (k1 : t * (1 + c ^ 2) = c * d ^ 2) (l1 : 13 / 50 < c) (l2 : c < 27 / 100) :
    169 / 2500 < c ^ 2 ∧ c ^ 2 < 729 / 10000 ∧ 481 / 500 < d ∧ 224 / 1000 < t ∧ t < 1 / 4 ∧ c * d ^ 2 < 252 / 1000 ∧ 24 / 100 < c * d ^ 2 := by
  have c3 : 169 / 2500 < c ^ 2 := by nlinarith
  have c4 : c ^ 2 < 729 / 10000 := by nlinarith
  have d1 : 481 / 500 < d := by
    refine lt_of_pow_lt_pow_left₀ 2 d0.le ?_
    linarith [show ((481 : ℝ) / 500) ^ 2 = 231361 / 250000 by norm_num]
  have dl : 9271 / 10000 < d ^ 2 := by linarith
  have du : d ^ 2 < 2331 / 2500 := by linarith
  have f1 : c * d ^ 2 < 27 / 100 * (2331 / 2500) := mul_lt_mul l2 du.le (by positivity) (by norm_num)
  have f3 : c * d ^ 2 = c - c ^ 2 * c := by linear_combination c * cd
  have f4 : c ^ 2 * c < 729 / 10000 * c := mul_lt_mul_of_pos_right c4 (by linarith)
  have f2 : 24 / 100 < c * d ^ 2 := by linarith
  refine ⟨c3, c4, d1, ?_, ?_, by linarith, f2⟩
  · by_contra k; push Not at k
    have k3 := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 1 + c ^ 2)
    have f5 : c ^ 2 ≤ 53 / 100 * c - 7 / 100 := by nlinarith
    linarith
  · by_contra k; push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 1 + c ^ 2)
    linarith

/-- The outside robot dives inside its own circle, to half its radius, while the robot `(x, y)` is on this inner circle, too: it is still beyond the tangent of the robot `(x', y')`. -/
theorem sixGoalDives_unitDive (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0' : 0 < y') (e1 : x + t * (x - 1) = -c ^ 2) (e2 : y + t * y = d * (1 + c))
    (s2 : 3 * |x' - x| < t * (1 - x)) (c2 : c < 1 / 2) (H : x ^ 2 + (y - d) ^ 2 = c ^ 2 / 4) (W : wx ^ 2 + (wy - d) ^ 2 = c ^ 2 / 4) (wd : d < wy) (sw : |wx + c ^ 2| ≤ c / 16) :
    1 < x' * wx + y' * wy := by
  have a0 : 0 < 1 - x := by nlinarith
  obtain ⟨k1, t0, t1, k2, k3⟩ := sixGoalDives_unitShape cd c0 d0 h (by linarith) e1 e2
  have dd : d ^ 2 = 1 - c ^ 2 := by linarith
  obtain ⟨l1, l2⟩ := sixGoalDives_unitRoot cd c0 h k1 e2 c2 H
  obtain ⟨c3, c4, d1, t2, t3, f1, f2⟩ := sixGoalDives_unitNumbers cd d0 k1 l1 l2
  obtain ⟨T, hT⟩ : ∃ T, T = t * (1 - x) := ⟨_, rfl⟩
  rw [← hT] at k2 s2
  have T0 : 0 < T := by rw [hT]; exact mul_pos t0 a0
  have T1 : T < 103 / 500 := by
    by_contra k; push Not at k
    have := mul_lt_mul_of_pos_left t2 T0
    linarith
  have xT : x = T - c ^ 2 := by rw [hT]; linear_combination e1
  obtain ⟨p1, p2⟩ := abs_lt.1 (show |x' - x| < 103 / 1500 by linarith)
  have T2 : 9 / 50 < T := by
    have := mul_lt_mul_of_pos_left t3 T0
    linarith
  have x1 : 0 < x' := by linarith
  have x2 : x' < 21 / 100 := by linarith
  have y1 : 977 / 1000 < y' := by
    have : x' ^ 2 < (21 / 100) ^ 2 := pow_lt_pow_left₀ x2 x1.le two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 y0'.le ?_
    linarith [show ((977 : ℝ) / 1000) ^ 2 = 954529 / 1000000 by norm_num, show ((21 : ℝ) / 100) ^ 2 = 441 / 10000 by norm_num]
  obtain ⟨q1, q2⟩ := abs_le.1 sw
  have w1 : -(9 / 100) < wx := by linarith
  have w2 : wx < 0 := by linarith
  have w3 : 93 / 1000 < wy - d := by
    have : wx ^ 2 < (9 / 100) ^ 2 := by rw [← neg_sq wx]; exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    linarith [show ((93 : ℝ) / 1000) ^ 2 = 8649 / 1000000 by norm_num, show ((9 : ℝ) / 100) ^ 2 = 81 / 10000 by norm_num]
  have w4 : 211 / 200 < wy := by linarith
  have z1 : 977 / 1000 * (211 / 200) < y' * wy := mul_lt_mul y1 w4.le (by norm_num) y0'.le
  have z2 : x' * (-wx) < 21 / 100 * (9 / 100) := mul_lt_mul x2 (by linarith) (by linarith) (by norm_num)
  linarith

/-- After a step of `z` from its own circle over `(-c, d)` and `(c, d)`, short against the column of `(-c, d)`, that ends below their level, it is further than two thirds of the radius from the middle. -/
theorem sixGoalDives_unitFar (cd : c ^ 2 + d ^ 2 = 1) (c0 : 0 < c) (d0 : 0 < d) (sw : 3 * |wx + c ^ 2| < c - c ^ 2) (wd : d < wy) : 4 / 9 < wx ^ 2 + wy ^ 2 := by
  have w : d ^ 2 < wy ^ 2 := by nlinarith
  obtain ⟨-, q⟩ := abs_lt.1 (show |wx + c ^ 2| < (c - c ^ 2) / 3 by linarith)
  have c1 : c < 1 := by nlinarith
  rcases le_total c (7 / 10) with k | k
  · nlinarith [sq_nonneg wx]
  · have a : 0 ≤ (4 * c ^ 2 - c) / 3 := by nlinarith
    have b : ((4 * c ^ 2 - c) / 3) ^ 2 ≤ wx ^ 2 := by rw [← neg_sq wx]; exact pow_le_pow_left₀ a (by linarith) 2
    have e : 2 / 5 ≤ (4 * c ^ 2 - c) / 3 := by nlinarith
    have g : c ^ 2 - 11 / 20 ≤ ((4 * c ^ 2 - c) / 3) ^ 2 := by nlinarith [sq_nonneg (c - 3 / 4), sq_nonneg ((4 * c ^ 2 - c) / 3 - 1 / 2)]
    nlinarith

end Unit

/-! ## What the rule says about a step from the circle over the ends of the view -/

section Frame

variable {m : ℕ} {a b z v w : P} {V : Finset (P × Fin m)} {χ : Choice} {g : Prop}

/-- **What a legal view with somebody inside says**: the two ends have one colour; all robots in sight on the circle are on rational places; and all robots in sight inside are on circles of radius `r / k`, `0 < r < k`, for the
number `k` of colours in sight. -/
theorem sixGoalDives_legal (hm : 0 < m) (hl : a 1 = b 1) (hab : a 0 < b 0) (hL : Legit3 (chart (viewAt a b z V)) g) (hw : Loose a b (V.image Prod.fst) w) :
    (∃ c, (a, c) ∈ V ∧ (b, c) ∈ V) ∧ (∀ v, v ∈ V.image Prod.fst → v ≠ a → v ≠ b → v 1 < a 1 → OnCirc a b v → FiveSingleBlindRat a b v) ∧
      ∀ v, Loose a b (V.image Prod.fst) v → ∃ r : ℕ, 0 < r ∧ r < (viewAt a b z V).k ∧ (v 0 - midX a b) ^ 2 + (v 1 - a 1) ^ 2 = ((r : ℝ) / (viewAt a b z V).k * radius a b) ^ 2 := by
  have hR := radius_pos' hab
  obtain ⟨E, hE⟩ : ∃ E, E = chart (viewAt a b z V) := ⟨_, rfl⟩
  have en : (viewAt a b z V).n = E.n := by rw [hE]; exact (chart_n hm).symm
  have ec : ∀ y, cp E a b y = bend (unwarp (viewAt a b z V)) (Program.unit a b y) := fun y => (cp_num en _ _ y).symm
  have mem : ∀ {v c}, (v, c) ∈ V → (cp E a b v, c) ∈ E.seen := fun {v c} hv => by
    rw [ec, hE]
    exact Finset.mem_image.2 ⟨(Program.unit a b v, c), Finset.mem_image.2 ⟨(v, c), hv, rfl⟩, rfl⟩
  have ins : ∀ v, Loose a b (V.image Prod.fst) v → ∃ c, (Program.unit a b v, c) ∈ E.inner := fun v ⟨h1, _, _, h4, h5⟩ => by
    obtain ⟨⟨v', c⟩, hv, rfl⟩ := Finset.mem_image.1 h1
    have nC : ¬ OnC (Program.unit a b v') := fun h => h5 ((ThreeDistinct.unit_onC hab).1 h)
    have e : cp E a b v' = Program.unit a b v' := by rw [ec]; unfold bend; exact ite_eq_right fun h => nC h.1
    have h := mem hv
    rw [e] at h
    have neg := (ThreeDistinct.unit_neg hab).2 h4
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h, And.intro (fun h => absurd (congrArg Prod.snd h) neg.ne) fun h => absurd (congrArg Prod.snd h) neg.ne⟩, fun h => nC h.1⟩, nC⟩⟩
  rw [← hE] at hL
  have no : ¬ (E.Arc E.me ∨ E.arcs.Nonempty) := fun h => by
    have := hL.2.2.2
    rw [ite_eq_left h] at this
    obtain ⟨c, hc⟩ := ins w hw
    rw [this.1] at hc
    exact absurd hc (Finset.notMem_empty _)
  refine ⟨sixGoalComeBack_sameEnds hm hl hab (by rw [← hE]; exact hL.1.2.1), fun v hv va vb lv hC => ?_, fun v hv => ?_⟩
  · obtain ⟨⟨v', c⟩, hv', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c1, c2⟩ := cp_low (D := E) hm hab hC lv
    refine sixGoalUnseen_rat (E := E) hm c1 (Or.inl ?_)
    have o1 : (cp E a b v', c) ∈ E.others := Finset.mem_filter.2 ⟨mem hv', And.intro (fun h => absurd (congrArg Prod.snd h) c2.ne) fun h => absurd (congrArg Prod.snd h) c2.ne⟩
    have o2 : ¬ E.Arc (cp E a b v') := fun h => no (Or.inr ⟨_, Finset.mem_filter.2 ⟨o1, h⟩⟩)
    exact hL.1.1.2.1 _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨o1, o2⟩, c1⟩)
  · obtain ⟨c, hc⟩ := ins v hv
    obtain ⟨h1, h2⟩ := hL.1.2.2.2 _ hc
    have ek : E.k = (viewAt a b z V).k := by rw [hE]; exact chart_k _
    refine ⟨E.rank c, ?_, by rw [← ek]; exact h1, ?_⟩
    · by_contra h0
      have h0 : E.rank c = 0 := by omega
      have h1' : E.rank c < E.k := h1
      unfold View.rank at h0
      (split_ifs at h0; all_goals omega)
    · rw [← ek]
      simp only [Program.unit] at h2
      rw [mul_pow, ← h2]; field_simp

/-- **A step from the circle over the level ends `a`, `b` of the view**, with somebody in sight inside and at most two colours in sight if the ends have one colour: it goes along the circle by at most the bound of the shift; or it goes
to the circle of half the radius, on which all robots in sight inside already are. -/
theorem sixGoalDives_ownFrame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hC : OnCirc a b z) (hw : Loose a b (V.image Prod.fst) w) (two : (∃ c, (a, c) ∈ V ∧ (b, c) ∈ V) → (viewAt a b z V).k ≤ 2)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : (OnCirc a b (midRule5By χ a b z V (V.image Prod.fst)) ∧ |midRule5By χ a b z V (V.image Prod.fst) 0 - z 0| ≤ slideStep a b z (V.image Prod.fst)) ∨
      (|z 0 - midX a b| < radius a b / 2 ∧ |midRule5By χ a b z V (V.image Prod.fst) 0 - z 0| ≤ radius a b / 16 ∧
        (midRule5By χ a b z V (V.image Prod.fst) 0 - midX a b) ^ 2 + (midRule5By χ a b z V (V.image Prod.fst) 1 - a 1) ^ 2 = (radius a b / 2) ^ 2 ∧
        ∀ v, Loose a b (V.image Prod.fst) v → (v 0 - midX a b) ^ 2 + (v 1 - a 1) ^ 2 = (radius a b / 2) ^ 2) := by
  have hR := radius_pos' hab
  obtain ⟨h1, h2⟩ := RevisedThree.circ_between hab hC hlt
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_left hC] at hne ⊢
  have slide : OnCirc a b (slide5By χ a b z (V.image Prod.fst)) ∧ |slide5By χ a b z (V.image Prod.fst) 0 - z 0| ≤ slideStep a b z (V.image Prod.fst) := by
    refine ⟨(fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1, ?_⟩
    have h4 := slideStep_pos hab ha hz h1 hlt
    obtain ⟨u, hu, e⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z (V.image Prod.fst))
    have hd : slide5By χ a b z (V.image Prod.fst) 0 - z 0 = away a b z * (u.1 * slideStep a b z (V.image Prod.fst)) := by
      unfold slide5By; rw [e]; simp [lower]; ring
    rw [hd, abs_mul, hs, one_mul, abs_of_pos (mul_pos hu.1.1 h4)]
    exact mul_le_of_le_one_left h4.le hu.1.2.le
  unfold circleRule5By at hne ⊢
  by_cases d1 : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)
  · rw [ite_eq_left d1] at hne ⊢
    obtain ⟨hK, hL⟩ := d1.resolve_left fun h => h w hw
    obtain ⟨l1, -, l3⟩ := sixGoalDives_legal hm hl hab hL hw
    have k2 := two l1
    have key : ∀ A, act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = A → perform3 (viewAt a b z V) a b z (V.image Prod.fst) A ≠ z →
        (|z 0 - midX a b| < radius a b / 2 ∧ |perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 0 - z 0| ≤ radius a b / 16 ∧
        (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 0 - midX a b) ^ 2 + (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A 1 - a 1) ^ 2 = (radius a b / 2) ^ 2) := by
      intro A h hne
      cases A with
      | stay => exact absurd rfl hne
      | project => exact absurd h (fiveSingleBlind_project hL)
      | go u =>
        rcases long_circ V hab (not_exists.1 (not_or.1 c1).2) d1 h w hw.1 with e | e | e
        · exact absurd e hw.2.1
        · exact absurd e hw.2.2.1
        · exact absurd e.1 hw.2.2.2.2
      | jump r =>
        obtain ⟨-, hU, hr⟩ := act3_jump h
        obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
        have k1 : 1 < (viewAt a b z V).k := by
          by_contra hk
          rw [← chart_k] at hk
          unfold act3 at h
          rw [ite_eq_left (not_lt.1 hk)] at h
          exact absurd h (by simp)
        have kk : (chart (viewAt a b z V)).k = 2 := by rw [chart_k]; omega
        have ss : (chart (viewAt a b z V)).sect ((chart (viewAt a b z V)).idx (chart (viewAt a b z V)).me) = 1 := by
          have := hU.2
          rw [kk] at this
          have : 0 < (chart (viewAt a b z V)).sect ((chart (viewAt a b z V)).idx (chart (viewAt a b z V)).me) := Nat.succ_pos _
          omega
        have hr' : r = 1 / 2 := by rw [hr, ss, kk]; norm_num
        rw [← hr, hr'] at r2
        have m2 : (2 : ℝ) ≤ m := by
          have := k_le (viewAt a b z V)
          exact_mod_cast (show 2 ≤ m by omega)
        have hM : (0 : ℝ) < m := by linarith
        have q1 : radius a b / (8 * m) ≤ radius a b / 16 := div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
        have q0 : 0 < radius a b / (8 * m) := by positivity
        have ps : ∀ x, 0 < horiz x (insert z (V.image Prod.fst)) := fun x => by
          by_cases h : a 0 = x 0
          · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
          · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
        have p4 : 0 < diveStep m a b z (insert z (V.image Prod.fst)) := by
          have := lt_min (ps z) (ps (mir a b z))
          unfold diveStep; exact lt_min (by positivity) q0
        have p5 : diveStep m a b z (insert z (V.image Prod.fst)) ≤ radius a b / (8 * m) := min_le_right _ _
        obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z (V.image Prod.fst)) r)
        show |z 0 - midX a b| < radius a b / 2 ∧ |dive m a b z (V.image Prod.fst) r 0 - z 0| ≤ radius a b / 16 ∧
          (dive m a b z (V.image Prod.fst) r 0 - midX a b) ^ 2 + (dive m a b z (V.image Prod.fst) r 1 - a 1) ^ 2 = (radius a b / 2) ^ 2
        have e2 : |dive m a b z (V.image Prod.fst) r 0 - z 0| ≤ radius a b / (8 * m) := by
          have : dive m a b z (V.image Prod.fst) r 0 - z 0 = away a b z * ((chooseTwo (DiveOK m a b z (insert z (V.image Prod.fst)) r)).1 * diveStep m a b z (insert z (V.image Prod.fst))) := by
            simp [dive, diveAt, lower]; ring
          rw [this, abs_mul, hs, one_mul, abs_of_pos (mul_pos w0 p4)]
          exact (mul_le_of_le_one_left p4.le w1.le).trans p5
        have rR : 0 ≤ r * radius a b := by rw [hr']; positivity
        have e1 : dive m a b z (V.image Prod.fst) r 1 = a 1 - √((r * radius a b) ^ 2 - (dive m a b z (V.image Prod.fst) r 0 - midX a b) ^ 2) := by
          unfold dive diveAt
          simp only [lower, Matrix.cons_val_one, Matrix.cons_val_zero, mid_in, radius_in rR, in_level]
        generalize dive m a b z (V.image Prod.fst) r = D at e2 e1 ⊢
        have k1 : |D 0 - midX a b| ≤ r * radius a b := by
          have := abs_add_le (D 0 - z 0) (z 0 - midX a b)
          rw [show D 0 - z 0 + (z 0 - midX a b) = D 0 - midX a b by ring] at this
          rw [hr']; linarith
        have k2 : (D 0 - midX a b) ^ 2 ≤ (r * radius a b) ^ 2 := by
          rw [← sq_abs (D 0 - midX a b)]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
        refine ⟨by linarith, e2.trans q1, ?_⟩
        rw [e1, show ∀ s : ℝ, a 1 - s - a 1 = -s from fun s => by ring, neg_sq, Real.sq_sqrt (sub_nonneg.2 k2), hr']; ring
    refine Or.inr ?_
    obtain ⟨n1, n2, n3⟩ := key _ rfl hne
    refine ⟨n1, n2, n3, fun v hv => ?_⟩
    obtain ⟨r, r0, r1, e⟩ := l3 v hv
    have r2 : r = 1 := by omega
    have r3 : (viewAt a b z V).k = 2 := by omega
    rw [e, r2, r3]; push_cast; ring
  rw [ite_eq_right d1] at hne ⊢
  split_ifs at hne ⊢
  · exact Or.inl slide
  · exact absurd rfl hne
  · exact Or.inl slide
  · exact absurd rfl hne

/-- **A step from the semicircle over the ends in sight, with somebody in sight inside**: along the circle; or from a legal view, and then all robots in sight on the circle are on rational places, and all inside on circles of radius
`r / k`, `r < k`, for the number `k` of colours in sight; the ends have one colour. -/
theorem sixGoalDives_inFrame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hC : OnCirc a b z) (hw : Loose a b (V.image Prod.fst) w)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : OnCirc a b (midRule5By χ a b z V (V.image Prod.fst)) ∨
      ((∃ c, (a, c) ∈ V ∧ (b, c) ∈ V) ∧ (∀ v, v ∈ V.image Prod.fst → v ≠ a → v ≠ b → v 1 < a 1 → OnCirc a b v → FiveSingleBlindRat a b v) ∧
      ∀ v, Loose a b (V.image Prod.fst) v → ∃ r : ℕ, 0 < r ∧ r < (viewAt a b z V).k ∧ (v 0 - midX a b) ^ 2 + (v 1 - a 1) ^ 2 = ((r : ℝ) / (viewAt a b z V).k * radius a b) ^ 2) := by
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_left hC] at hne ⊢
  unfold circleRule5By at hne ⊢
  by_cases d1 : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)
  · exact Or.inr (sixGoalDives_legal hm hl hab (d1.resolve_left fun h => h w hw).2 hw)
  rw [ite_eq_right d1] at hne ⊢
  have slide := (fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1
  split_ifs at hne ⊢
  · exact Or.inl slide
  · exact absurd rfl hne
  · exact Or.inl slide
  · exact absurd rfl hne

end Frame

/-! ## The step of a robot outside from its own circle -/

section Own

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k v w z : Fin n} {x y : P}

/-- **The two steps of `z` from the circle over the level robots `a`, `b`**, the ends of its view, to `y`, with one more robot `w` in sight: along the circle, by at most the bound of the shift, here against the robot `v`; or a dive to the
circle of half the radius, on which `w` is. -/
def SixGoalDivesOwn (p : Config n) (z a b w v : Fin n) (y : P) : Prop :=
  y 1 < p a 1 ∧ ((OnCirc (p a) (p b) y ∧ (y 0 - p z 0) ^ 2 ≤ ((p v 0 - p z 0) ^ 2 + (p v 1 - p z 1) ^ 2) * (p a 1 - p z 1) ^ 2 / (144 * radius (p a) (p b) ^ 2)) ∨
    (|p z 0 - midX (p a) (p b)| < radius (p a) (p b) / 2 ∧ |y 0 - p z 0| ≤ radius (p a) (p b) / 16 ∧ (y 0 - midX (p a) (p b)) ^ 2 + (y 1 - p a 1) ^ 2 = (radius (p a) (p b) / 2) ^ 2 ∧
      (p w 0 - midX (p a) (p b)) ^ 2 + (p w 1 - p a 1) ^ 2 = (radius (p a) (p b) / 2) ^ 2))

theorem SixGoalDivesOwn.swap (l : p a 1 = p b 1) (h : SixGoalDivesOwn p z a b w v y) : SixGoalDivesOwn p z b a w v y := by
  have hm : midX (p b) (p a) = midX (p a) (p b) := by unfold midX; ring
  have hr : radius (p b) (p a) = radius (p a) (p b) := by unfold radius; rw [abs_sub_comm]
  unfold SixGoalDivesOwn at h ⊢
  rw [hm, hr, ← l, ← fiveEndlessRun_circ_swap l]; exact h

/-- **A robot on the circle over the two level ends of its view, with one more robot in sight, lower and off this circle, makes one of these steps**, for every choice. -/
theorem sixGoalDives_own (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (sa : a ≠ z ∧ SeesOpaque p z a) (sb : b ≠ z ∧ SeesOpaque p z b)
    (ca : s z * p a 0 < s z * p z 0) (cb : s z * p z 0 < s z * p b 0) (lab : p a 1 = p b 1)
    (oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ y = a) (ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ y = b)
    (low : p z 1 < p a 1) (top : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ a → y ≠ b → p y 1 < p a 1) (C : OnCirc (p a) (p b) (p z))
    (wz : w ≠ z) (sw : SeesOpaque p z w) (wa : w ≠ a) (wb : w ≠ b) (nw : ¬ OnCirc (p a) (p b) (p w)) (oth : ∀ y, y ≠ z → SeesOpaque p z y → y = a ∨ y = b ∨ y = w)
    (vz : v ≠ z) (sv' : SeesOpaque p z v) (hm : step5 χ n m col τ s p z ≠ p z) : SixGoalDivesOwn p z a b w v (step5 χ n m col τ s p z) := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have low' := (sixGoalComeBack_offOwn hχ hp hs sa sb ca cb lab oa ob low top C wz sw wa wb nw hm).2
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have ss : s z * s z = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  have sabs : |s z| = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have eL : leftEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p a := InnerPoint.leftEnd_eq (mem a sa.1 sa.2) fun y hy hne => by
    obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 hy
    simp only [flip_zero']
    exact (oa i i1 ((sv i).1 i2)).resolve_right fun h => hne (by rw [h])
  have eR : rightEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p b := InnerPoint.rightEnd_eq (mem b sb.1 sb.2) fun y hy hne => by
    obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 hy
    simp only [flip_zero']
    exact (ob i i1 ((sv i).1 i2)).resolve_right fun h => hne (by rw [h])
  have hT : ¬ (LeftTerm (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ∨ RightTerm (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst)) := by
    rintro (h | h)
    · have := h _ (mem a sa.1 sa.2)
      simp only [flip_zero'] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
    · have := h _ (mem b sb.1 sb.2)
      simp only [flip_zero'] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
  have g1 : fl (s z) p a 1 = fl (s z) p b 1 := by simpa only [flip_one'] using lab
  have g2 : fl (s z) p a 0 < fl (s z) p b 0 := by simp only [flip_zero']; linarith
  have g3 : fl (s z) p z 1 < fl (s z) p a 1 := by simp only [flip_one']; exact low
  have mf : midX (fl (s z) p a) (fl (s z) p b) = s z * midX (p a) (p b) := by unfold midX; simp only [flip_zero']; ring
  have rf' : radius (fl (s z) p a) (fl (s z) p b) = radius (p a) (p b) := by unfold radius; simp only [flip_zero']; rw [← mul_sub, abs_mul, sabs, one_mul]
  have hR := radius_pos' g2
  have cf : ∀ y, OnCirc (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ OnCirc (p a) (p b) y := fun y => fiveEndlessRun_circ_flip (hs z) _ _ _
  have hr : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) =
      midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) := by
    unfold rule5By; rw [ite_eq_right hT, eL, eR]
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by rw [e1]; exact Program.flip_flip (hs z) _
  have hw : Loose (fl (s z) p a) (fl (s z) p b) ((globalView col (fl (s z) p) z).image Prod.fst) (fl (s z) p w) :=
    ⟨mem w wz sw, hq.ne wa, hq.ne wb, by simp only [flip_one']; exact top w wz sw wa wb, fun h => nw ((cf _).1 h)⟩
  have ne : midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) ≠ fl (s z) p z := by
    rw [← hr]; intro h; refine hm ?_
    rw [e1, h]; exact Program.flip_flip (hs z) _
  have two : (∃ c, (fl (s z) p a, c) ∈ globalView col (fl (s z) p) z ∧ (fl (s z) p b, c) ∈ globalView col (fl (s z) p) z) →
      (viewAt (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z)).k ≤ 2 := fun ⟨c, c1, c2⟩ => by
    have cc : col b = col a := by rw [← sixGoalComeBack_colour hq c1, ← sixGoalComeBack_colour hq c2]
    unfold View.k
    refine (Finset.card_le_card (t := {col a, col w}) fun d hd => ?_).trans Finset.card_le_two
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨⟨u1, u2⟩, hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hu'
    obtain ⟨-, i1, i2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, e2⟩ := Prod.ext_iff.1 e
    simp only at e2
    simp only [← e2, Finset.mem_insert, Finset.mem_singleton]
    rcases oth i i1 ((sv i).1 i2) with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inl cc, Or.inr rfl]
  have M := sixGoalDives_ownFrame (Fin.pos (col z)) hχ g1 g2 (mem a sa.1 sa.2) (mem b sb.1 sb.2) (own_not hq) g3 ((cf _).2 C) hw two ne
  rw [← hr, ← hx, mf, rf'] at M
  rw [rf'] at hR
  have dx : |Program.flip (s z) (step5 χ n m col τ s p z) 0 - fl (s z) p z 0| = |step5 χ n m col τ s p z 0 - p z 0| := by
    simp only [flip_zero']; rw [← mul_sub, abs_mul, sabs, one_mul]
  have sq : ∀ y : P, (Program.flip (s z) y 0 - s z * midX (p a) (p b)) ^ 2 + (Program.flip (s z) y 1 - fl (s z) p a 1) ^ 2 = (y 0 - midX (p a) (p b)) ^ 2 + (y 1 - p a 1) ^ 2 := fun y => by
    simp only [flip_zero', flip_one']; linear_combination ((y 0 - midX (p a) (p b)) ^ 2) * ss
  rw [dx, sq] at M
  refine ⟨low', ?_⟩
  rcases M with ⟨M1, M2⟩ | ⟨M1, M2, M3, M4⟩
  · refine Or.inl ⟨(cf _).1 M1, ?_⟩
    have n1 : near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ≤ dist (fl (s z) p v) (fl (s z) p z) := Distinct.lowOf_le (mem v vz sv') _
    have n0 : 0 < near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) := near_pos ⟨_, mem a sa.1 sa.2⟩ (own_not hq)
    have n2 : dist (fl (s z) p v) (fl (s z) p z) ^ 2 = (p v 0 - p z 0) ^ 2 + (p v 1 - p z 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, flip_zero', flip_one']
      linear_combination ((p v 0 - p z 0) ^ 2) * ss
    have n3 : slideStep (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ≤
        dist (fl (s z) p v) (fl (s z) p z) * (p a 1 - p z 1) / (12 * radius (p a) (p b)) := by
      refine (min_le_right _ _).trans ?_
      rw [rf']; simp only [flip_one']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right n1 (by linarith)) (by positivity)
    rw [← sq_abs, ← n2]
    refine (pow_le_pow_left₀ (abs_nonneg _) (M2.trans n3) 2).trans (le_of_eq ?_)
    rw [div_pow]; ring
  · refine Or.inr ⟨?_, M2, M3, ?_⟩
    · have : |fl (s z) p z 0 - s z * midX (p a) (p b)| = |p z 0 - midX (p a) (p b)| := by
        simp only [flip_zero']; rw [← mul_sub, abs_mul, sabs, one_mul]
      rw [← this]; exact M1
    · rw [← sq]; exact M4 _ hw

/-- **A step of a robot of the semicircle that sees both ends and somebody strictly inside**, for every choice: it rests or stays on the circle; or the ends have one colour, all robots in sight on the circle are on rational places,
and all in sight inside are on circles of radius `r / N` for `0 < r < N`, where `N` is the number of colours in sight. -/
theorem sixGoalDives_inStep (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j)) (wj : w ≠ j) (sw : SeesOpaque p j w) (hw : SixGoalReturnsLoose p e f w) :
    step5 χ n m col τ s p j = p j ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨
      ((∀ v, v ≠ e → v ≠ f → v ≠ j → SeesOpaque p j v → OnCirc (p e) (p f) (p v) → FiveSingleBlindRat (p e) (p f) (p v)) ∧
        ∃ r N : ℕ, 0 < r ∧ r < N ∧ (p w 0 - midX (p e) (p f)) ^ 2 + (p w 1 - p e 1) ^ 2 = ((r : ℝ) / N * radius (p e) (p f)) ^ 2 ∧
          ∀ a b, (∀ v, v ≠ j → SeesOpaque p j v → v = e ∨ v = f ∨ v = a ∨ v = b) → N ≤ 3) := by
  by_cases hj : step5 χ n m col τ s p j = p j
  · exact Or.inl hj
  right
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨a, b, hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have lev := H.lev
  have aj : a ≠ j := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> first | exact jf.symm | exact je.symm
  have bj : b ≠ j := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> first | exact je.symm | exact jf.symm
  have sa : SeesOpaque p j a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb : SeesOpaque p j b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have ab : ∀ v, v ≠ e → v ≠ f → v ≠ a ∧ v ≠ b := fun v ve vf => by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> [exact ⟨vf, ve⟩; exact ⟨ve, vf⟩]
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have cf : ∀ y, OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ OnCirc (p e) (p f) y := fun y => by
    rw [show OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y from fiveEndlessRun_circ_flip (hs j) _ _ _]
    rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    exact fiveEndlessRun_circ_swap lev
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ FiveSingleBlindRat (p e) (p f) y := fun y => by
    rw [show FiveSingleBlindRat (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ FiveSingleBlindRat (p a) (p b) y from fiveQuiet_rat_flip (hs j) _ _ _]
    rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    exact fiveQuiet_rat_swap lev
  have g2 : fl (s j) p a 0 < fl (s j) p b 0 := B.lt
  have g1 : fl (s j) p a 1 = fl (s j) p b 1 := B.level
  have g3 : fl (s j) p j 1 < fl (s j) p a 1 := low j aj.symm bj.symm
  have mf : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p e) (p f) := by
    unfold midX; simp only [flip_zero']; rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> ring
  have rf' : radius (fl (s j) p a) (fl (s j) p b) = radius (p e) (p f) := by
    unfold radius; simp only [flip_zero']; rw [← mul_sub, abs_mul, sabs, one_mul]
    rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    rw [abs_sub_comm]
  have la : p a 1 = p e 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev
  have hr := (mid5_sees (col := col) (χ := χ) B aj.symm bj.symm ((sv a).2 sa) ((sv b).2 sb)).1
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by rw [e1]; exact Program.flip_flip (hs j) _
  have lo : ∀ v, v ≠ e → v ≠ f → SeesOpaque p j v → v ≠ j → ¬ OnCirc (p e) (p f) (p v) → Loose (fl (s j) p a) (fl (s j) p b) ((globalView col (fl (s j) p) j).image Prod.fst) (fl (s j) p v) := fun v ve vf sv' vj nC =>
    ⟨mem v vj sv', hq.ne (ab v ve vf).1, hq.ne (ab v ve vf).2, low v (ab v ve vf).1 (ab v ve vf).2, fun h => nC ((cf _).1 h)⟩
  have ne : midRule5By χ (fl (s j) p a) (fl (s j) p b) (fl (s j) p j) (globalView col (fl (s j) p) j) ((globalView col (fl (s j) p) j).image Prod.fst) ≠ fl (s j) p j := by
    rw [← hr]; intro h; refine hj ?_
    rw [e1, h]; exact Program.flip_flip (hs j) _
  have M := sixGoalDives_inFrame (Fin.pos (col j)) hχ g1 g2 (mem a aj sa) (mem b bj sb) (own_not hq) g3 ((cf _).2 hC) (lo w hw.1.1 hw.1.2 sw wj hw.2.2) ne
  rw [← hr, ← hx] at M
  refine M.imp (cf _).1 fun ⟨M1, M2, M3⟩ => ⟨fun v ve vf vj sv' cv => (rv _).1 (M2 _ (mem v vj sv') (hq.ne (ab v ve vf).1) (hq.ne (ab v ve vf).2) (low v (ab v ve vf).1 (ab v ve vf).2) ((cf _).2 cv)), ?_⟩
  obtain ⟨r, r0, r1, r2⟩ := M3 _ (lo w hw.1.1 hw.1.2 sw wj hw.2.2)
  refine ⟨r, _, r0, r1, ?_, fun a' b' hv => ?_⟩
  · rw [mf, rf'] at r2
    simp only [flip_zero', flip_one', la] at r2
    rw [← r2]; linear_combination (-(p w 0 - midX (p e) (p f)) ^ 2) * ss
  · obtain ⟨c, c1, c2⟩ := M1
    have cc : col b = col a := by rw [← sixGoalComeBack_colour hq c1, ← sixGoalComeBack_colour hq c2]
    have ce : col e = col a ∧ col f = col a := by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [← h, ← h'] <;> [exact ⟨cc, rfl⟩; exact ⟨rfl, cc⟩]
    unfold View.k
    refine (Finset.card_le_card (t := {col a, col a', col b'}) fun d hd => ?_).trans Finset.card_le_three
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨⟨u1, u2⟩, hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨i, hi, e'⟩ := Finset.mem_image.1 hu'
    obtain ⟨-, i1, i2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, e2⟩ := Prod.ext_iff.1 e'
    simp only at e2
    simp only [← e2, Finset.mem_insert, Finset.mem_singleton]
    rcases hv i i1 ((sv i).1 i2) with rfl | rfl | rfl | rfl
    exacts [Or.inl ce.1, Or.inl ce.2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

end Own

/-! ## `z` moves outside while the three others are on the circle -/

section Moves

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k v w z : Fin n} {x y : P} {A B X Z v' : P} {c d x0 y0 t : ℝ}

theorem sixGoalDives_nearSwap (hl : A 1 = B 1) : SixGoalComeBackNear A B Z X ↔ SixGoalComeBackNear B A Z X := by
  unfold SixGoalComeBackNear midX radius
  rw [add_comm (A 0) (B 0), abs_sub_comm (B 0) (A 0), hl]

theorem sixGoalDives_oneSwap (S : SixGoalComeBackOne o p e f z) : SixGoalComeBackOne (-o) p f e z :=
  ⟨Pair.swap S.pair, S.zi.symm, fun h => S.out ((fiveQuiet_disc_swap S.pair.lev.symm).2 h), fun j jf je jz => (fiveEndlessRun_circ_swap S.pair.lev.symm).1 (S.on j je jf jz)⟩

theorem sixGoalDives_twoSwap (hl : p e 1 = p f 1) (U : SixGoalComeBackTwo p e f z) : SixGoalComeBackTwo p f e z := by
  have N : ∀ X, SixGoalComeBackNear (p f) (p e) (p z) X ↔ SixGoalComeBackNear (p e) (p f) (p z) X := fun X => (sixGoalDives_nearSwap hl).symm
  have R : ∀ X, FiveSingleBlindRat (p f) (p e) X ↔ FiveSingleBlindRat (p e) (p f) X := fun X => (fiveQuiet_rat_swap hl).symm
  have C : ∀ X, OnCirc (p f) (p e) X ↔ OnCirc (p e) (p f) X := fun X => (fiveEndlessRun_circ_swap hl).symm
  unfold SixGoalComeBackTwo SixGoalComeBackSpent at U ⊢
  simp only [N, R, C]
  rcases U with ⟨i, ⟨h1, h2, h3⟩, h⟩ | ⟨i, j, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h⟩
  · exact Or.inl ⟨i, ⟨h2, h1, h3⟩, h⟩
  · exact Or.inr ⟨i, j, ⟨h2, h1, h3⟩, ⟨h5, h4, h6⟩, h⟩

/-- Who is beyond the tangent in a place of the circle is outside the disc. -/
theorem sixGoalDives_nearOut (hX : OnCirc A B X) (N : SixGoalComeBackNear A B Z X) : ¬ InDisc A B Z := fun D => by
  unfold OnCirc at hX; unfold InDisc at D; unfold SixGoalComeBackNear at N
  nlinarith [sq_nonneg ((X 0 - midX A B) - (Z 0 - midX A B)), sq_nonneg ((X 1 - A 1) - (Z 1 - A 1))]

/-- The place to the side of `o`, with the disc over the ends as unit disc: `e` is at `1`, `f` at `-1`. -/
def sixGoalDivesX (o : ℝ) (p : Config n) (e f : Fin n) (y : P) : ℝ := o * sixGoalComeBackU (p e) (p f) y

/-- **The numbers of the shape** if the three others are on the circle: `k`, `g` at `(-c, d)`, `(c, d)`, `h` at `(x, y)`, and `z` on the line from `e` through `h` and on the line from `f` through `k`. -/
structure SixGoalDivesNumbers (o : ℝ) (p : Config n) (e f z g h k : Fin n) (c d x y t : ℝ) : Prop where
  c0 : 0 < c
  d0 : 0 < d
  cd : c ^ 2 + d ^ 2 = 1
  xy : x ^ 2 + y ^ 2 = 1
  y0 : 0 < y
  x1 : x < 1
  t0 : 0 < t
  gx : sixGoalDivesX o p e f (p g) = c
  gy : sixGoalComeBackV (p e) (p f) (p g) = d
  kx : sixGoalDivesX o p e f (p k) = -c
  ky : sixGoalComeBackV (p e) (p f) (p k) = d
  hx : sixGoalDivesX o p e f (p h) = x
  hy : sixGoalComeBackV (p e) (p f) (p h) = y
  zx : sixGoalDivesX o p e f (p z) = x + t * (x - 1)
  zy : sixGoalComeBackV (p e) (p f) (p z) = y + t * y
  l : (x + t * (x - 1) + 1) * d = (y + t * y) * (1 - c)
  ne : -c < x + t * (x - 1)

theorem sixGoalDives_xSub (x y : P) : sixGoalDivesX o p e f x - sixGoalDivesX o p e f y = (o * x 0 - o * y 0) / radius (p e) (p f) := by
  unfold sixGoalDivesX sixGoalComeBackU; ring

theorem sixGoalDives_xEnds (H : Pair o p e f) (hR : 0 < radius (p e) (p f)) : sixGoalDivesX o p e f (p e) = 1 ∧ sixGoalDivesX o p e f (p f) = -1 := by
  have r : radius (p e) (p f) = (o * p e 0 - o * p f 0) / 2 := by
    have := H.lt
    unfold radius
    rcases H.ho with rfl | rfl
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  constructor <;> unfold sixGoalDivesX sixGoalComeBackU midX <;> rw [← mul_div_assoc, div_eq_iff hR.ne', r] <;> ring

theorem sixGoalDives_xCirc (H : Pair o p e f) (hR : 0 < radius (p e) (p f)) (h : OnCirc (p e) (p f) y) : sixGoalDivesX o p e f y ^ 2 + sixGoalComeBackV (p e) (p f) y ^ 2 = 1 := by
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have := sixGoalComeBack_uvCirc hR h
  unfold sixGoalDivesX; linear_combination this + (sixGoalComeBackU (p e) (p f) y ^ 2) * oo

theorem sixGoalDives_xNear (H : Pair o p e f) (hR : 0 < radius (p e) (p f)) : SixGoalComeBackNear (p e) (p f) y x ↔
    1 < sixGoalDivesX o p e f x * sixGoalDivesX o p e f y + sixGoalComeBackV (p e) (p f) x * sixGoalComeBackV (p e) (p f) y := by
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  rw [sixGoalComeBack_nearIff hR]
  have : sixGoalDivesX o p e f x * sixGoalDivesX o p e f y = sixGoalComeBackU (p e) (p f) x * sixGoalComeBackU (p e) (p f) y := by
    unfold sixGoalDivesX; linear_combination (sixGoalComeBackU (p e) (p f) x * sixGoalComeBackU (p e) (p f) y) * oo
  rw [this]

theorem sixGoalDives_xTurn (hR : 0 < radius (p e) (p f)) {W : P} (h : turn W x y = 0) :
    (sixGoalDivesX o p e f x - sixGoalDivesX o p e f W) * (sixGoalComeBackV (p e) (p f) y - sixGoalComeBackV (p e) (p f) W) -
      (sixGoalComeBackV (p e) (p f) x - sixGoalComeBackV (p e) (p f) W) * (sixGoalDivesX o p e f y - sixGoalDivesX o p e f W) = 0 := by
  have := sixGoalComeBack_uvTurn hR h
  unfold sixGoalDivesX; linear_combination o * this

theorem sixGoalDives_numbers (S : SixGoalComeBackOne o p e f z) (Q : SixGoalSecondShape o p e f z g h k v') : ∃ c d x y t, SixGoalDivesNumbers o p e f z g h k c d x y t := by
  have hR := S.pos
  have H := S.pair
  obtain ⟨xe, xf⟩ := sixGoalDives_xEnds H hR
  have ve : sixGoalComeBackV (p e) (p f) (p e) = 0 := by unfold sixGoalComeBackV; simp
  have vf : sixGoalComeBackV (p e) (p f) (p f) = 0 := by unfold sixGoalComeBackV; rw [H.lev]; simp
  have cg := sixGoalDives_xCirc H hR (S.on g Q.ai.1 Q.ai.2 Q.az)
  have ch := sixGoalDives_xCirc H hR (S.on h Q.bi.1 Q.bi.2 Q.bz)
  have ck := sixGoalDives_xCirc H hR (S.on k Q.ci.1 Q.ci.2 Q.cz)
  have lt : ∀ {x y : P}, o * x 0 < o * y 0 → sixGoalDivesX o p e f x < sixGoalDivesX o p e f y := fun {x y} h => by
    have := sixGoalDives_xSub (o := o) (p := p) (e := e) (f := f) y x
    have := div_pos (sub_pos.2 h) hR
    linarith
  have kz := lt Q.c1; have zh := lt Q.c2; have hg := lt Q.c3
  have he := lt (H.strict Q.bi.1 Q.bi.2).2
  have fz := lt (H.strict Q.zi.1 Q.zi.2).1
  have kg : sixGoalComeBackV (p e) (p f) (p k) = sixGoalComeBackV (p e) (p f) (p g) := by unfold sixGoalComeBackV; rw [Q.lev]
  have vg := sixGoalComeBack_uvLow hR (H.low g Q.ai.1 Q.ai.2)
  have vh := sixGoalComeBack_uvLow hR (H.low h Q.bi.1 Q.bi.2)
  have t1 := sixGoalDives_xTurn (o := o) hR Q.te
  have t2 := sixGoalDives_xTurn (o := o) hR Q.tf
  rw [xe, ve] at t1
  rw [xf, vf, kg] at t2
  rw [kg] at ck
  rw [xe] at he
  have kk : sixGoalDivesX o p e f (p k) = -sixGoalDivesX o p e f (p g) := by
    have : (sixGoalDivesX o p e f (p k) - sixGoalDivesX o p e f (p g)) * (sixGoalDivesX o p e f (p k) + sixGoalDivesX o p e f (p g)) = 0 := by linear_combination ck - cg
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have u0 : 0 < 1 - sixGoalDivesX o p e f (p h) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (sixGoalDivesX o p e f (p h) - sixGoalDivesX o p e f (p z)) / (1 - sixGoalDivesX o p e f (p h)) := ⟨_, rfl⟩
  have t' : t * (1 - sixGoalDivesX o p e f (p h)) = sixGoalDivesX o p e f (p h) - sixGoalDivesX o p e f (p z) := by rw [ht, div_mul_cancel₀ _ u0.ne']
  have z1 : sixGoalDivesX o p e f (p z) = sixGoalDivesX o p e f (p h) + t * (sixGoalDivesX o p e f (p h) - 1) := by linear_combination t'
  have z2 : sixGoalComeBackV (p e) (p f) (p z) = sixGoalComeBackV (p e) (p f) (p h) + t * sixGoalComeBackV (p e) (p f) (p h) := by
    refine mul_left_cancel₀ u0.ne' ?_
    linear_combination -t1 - sixGoalComeBackV (p e) (p f) (p h) * t'
  refine ⟨sixGoalDivesX o p e f (p g), _, _, _, t, by linarith, vg, cg, ch, vh, by linarith, by rw [ht]; exact div_pos (by linarith) u0, rfl, rfl, kk, kg, rfl, rfl, z1, z2, ?_, by rw [← z1, ← kk]; exact kz⟩
  rw [← z1, ← z2]; rw [kk] at t2; linear_combination -t2

/-- **A step of `z` that is not on its own circle goes down**, for every choice: the first half of `sixGoalComeBack_shape`. -/
theorem sixGoalDives_downShape (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z)
    (nh : ¬ OnCirc (p g) (p k) (p h)) : step5 χ n m col τ s p z 1 < p z 1 ∨ (OnCirc (p g) (p k) (p z) ∧ FiveSingleBlindRat (p g) (p k) (p z) ∧ SixGoalDivesOwn p z k g h k (step5 χ n m col τ s p z)) := by
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨na, nb⟩ := Q.toSixGoalInsideBase.blind hχ hp hs hm
  have sk := StageInside.sees_symm (sixGoalReturns_seers Q hp Q.ci.1 Q.ci.2 Q.cz).1
  have sh := StageInside.sees_symm (sixGoalReturns_seers Q hp Q.bi.1 Q.bi.2 Q.bz).1
  have all : ∀ v, v ≠ z → SeesOpaque p z v → v = g ∨ v = h ∨ v = k := fun v vz sv => (Q.all v (fun h => na (h ▸ sv)) fun h => nb (h ▸ sv)).resolve_left vz
  have lk : ∀ v, v ≠ z → SeesOpaque p z v → o * p k 0 < o * p v 0 ∨ v = k := fun v vz sv => by
    rcases all v vz sv with rfl | rfl | rfl
    exacts [Or.inl (by linarith), Or.inl (by linarith), Or.inr rfl]
  have lg : ∀ v, v ≠ z → SeesOpaque p z v → o * p v 0 < o * p g 0 ∨ v = g := fun v vz sv => by
    rcases all v vz sv with rfl | rfl | rfl
    exacts [Or.inr rfl, Or.inl (by linarith), Or.inl (by linarith)]
  have top : ∀ v, v ≠ z → SeesOpaque p z v → v ≠ g → v ≠ k → p v 1 < p g 1 := fun v vz sv vg vk => by
    rcases all v vz sv with rfl | rfl | rfl
    exacts [absurd rfl vg, Q.hl, absurd rfl vk]
  have so : s z = o ∨ s z = -o := by rcases hs z with h | h <;> rcases Q.pair.ho with h' | h' <;> rw [h, h'] <;> norm_num
  by_cases C : OnCirc (p g) (p k) (p z)
  · right
    refine ⟨C, (Q.go.rat C).resolve_right (by rintro ⟨v, vz, -, h⟩; exact absurd (Q.lowest vz) (not_lt.2 h)), ?_⟩
    have C' := (fiveEndlessRun_circ_swap Q.lev).1 C
    have oth : ∀ v, v ≠ z → SeesOpaque p z v → v = k ∨ v = g ∨ v = h := fun v vz sv => by rcases all v vz sv with h | h | h <;> simp [h]
    have lz : p z 1 < p g 1 := Q.zl.trans Q.hl
    have nh' : ¬ OnCirc (p k) (p g) (p h) := fun h => nh ((fiveEndlessRun_circ_swap Q.lev).2 h)
    rcases so with e1 | e1
    · exact sixGoalDives_own hχ hp hs ⟨Q.cz, sk⟩ ⟨Q.az, Q.sg⟩ (by rw [e1]; exact c1) (by rw [e1]; linarith) Q.lev.symm (fun v h1 h2 => by rw [e1]; exact lk v h1 h2) (fun v h1 h2 => by rw [e1]; exact lg v h1 h2)
        (by rw [← Q.lev]; exact lz) (fun v h1 h2 h3 h4 => by rw [← Q.lev]; exact top v h1 h2 h4 h3) C' Q.bz sh Q.bc Q.ab.symm nh' oth Q.cz sk hm
    · exact SixGoalDivesOwn.swap Q.lev (sixGoalDives_own hχ hp hs ⟨Q.az, Q.sg⟩ ⟨Q.cz, sk⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) Q.lev (fun v h1 h2 => by rw [e1]; exact (lg v h1 h2).imp (fun h => by linarith) id)
        (fun v h1 h2 => by rw [e1]; exact (lk v h1 h2).imp (fun h => by linarith) id) lz (fun v h1 h2 h3 h4 => top v h1 h2 h3 h4) C Q.bz sh Q.ab.symm Q.bc nh (fun v h1 h2 => all v h1 h2 |>.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inr h)) fun h => Or.inr (Or.inl h)) Q.cz sk hm)
  · left
    rcases so with e1 | e1
    · exact ((sixGoalComeBack_down hχ hp hs hσ ⟨Q.cz, sk⟩ ⟨Q.az, Q.sg⟩ (by rw [e1]; exact c1) (by rw [e1]; linarith) Q.lev.symm (fun v h1 h2 => by rw [e1]; exact lk v h1 h2) (fun v h1 h2 => by rw [e1]; exact lg v h1 h2)
        (fun v h1 _ => Q.lowest h1) (fun v h1 h2 h3 h4 => by rw [← Q.lev]; exact top v h1 h2 h4 h3) fun h => C ((fiveEndlessRun_circ_swap Q.lev).2 h)).resolve_right fun h => hm h.1).low
    · exact ((sixGoalComeBack_down hχ hp hs hσ ⟨Q.az, Q.sg⟩ ⟨Q.cz, sk⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) Q.lev (fun v h1 h2 => by rw [e1]; exact (lg v h1 h2).imp (fun h => by linarith) id)
        (fun v h1 h2 => by rw [e1]; exact (lk v h1 h2).imp (fun h => by linarith) id) (fun v h1 _ => Q.lowest h1) (fun v h1 h2 h3 h4 => top v h1 h2 h3 h4) C).resolve_right fun h => hm h.1).low

/-- **The circle over `k`, `g` in the coordinates of the unit disc**: its centre is `(0, d)`, its radius `c`. -/
theorem sixGoalDives_ownCoords (H : Pair o p e f) (hR : 0 < radius (p e) (p f)) (N : SixGoalDivesNumbers o p e f z g h k c d x0 y0 t) (kg0 : o * p k 0 < o * p g 0) :
    radius (p k) (p g) = c * radius (p e) (p f) ∧ (∀ y : P, y 0 - midX (p k) (p g) = o * sixGoalDivesX o p e f y * radius (p e) (p f)) ∧
      (∀ y : P, y 1 - p k 1 = -(sixGoalComeBackV (p e) (p f) y - d) * radius (p e) (p f)) ∧
      ∀ (y : P) (r : ℝ), (y 0 - midX (p k) (p g)) ^ 2 + (y 1 - p k 1) ^ 2 = (r * radius (p e) (p f)) ^ 2 → sixGoalDivesX o p e f y ^ 2 + (sixGoalComeBackV (p e) (p f) y - d) ^ 2 = r ^ 2 := by
  have oa : |o| = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have kg := sixGoalDives_xSub (o := o) (p := p) (e := e) (f := f) (p g) (p k)
  rw [N.gx, N.kx, eq_div_iff hR.ne'] at kg
  have rk : radius (p k) (p g) = c * radius (p e) (p f) := by
    have : |p g 0 - p k 0| = o * p g 0 - o * p k 0 := by
      rw [← mul_sub, ← one_mul |p g 0 - p k 0|, ← oa, ← abs_mul, abs_of_pos]
      rw [mul_sub]; linarith
    have e1 : radius (p k) (p g) = |p g 0 - p k 0| / 2 := rfl
    rw [e1, this]; linarith
  have mk : ∀ y : P, y 0 - midX (p k) (p g) = o * sixGoalDivesX o p e f y * radius (p e) (p f) := fun y => by
    have h1 := sixGoalDives_xSub (o := o) (p := p) (e := e) (f := f) y (p g)
    have h2 := sixGoalDives_xSub (o := o) (p := p) (e := e) (f := f) y (p k)
    rw [N.gx, eq_div_iff hR.ne'] at h1
    rw [N.kx, eq_div_iff hR.ne'] at h2
    unfold midX; linear_combination (-(o / 2)) * h1 - (o / 2) * h2 - (y 0 - (p k 0 + p g 0) / 2) * oo
  have lk : ∀ y : P, y 1 - p k 1 = -(sixGoalComeBackV (p e) (p f) y - d) * radius (p e) (p f) := fun y => by
    rw [← N.ky]; unfold sixGoalComeBackV; field_simp; ring
  refine ⟨rk, mk, lk, fun y r hy => ?_⟩
  rw [mk, lk] at hy
  refine mul_right_cancel₀ (pow_ne_zero 2 hR.ne') ?_
  linear_combination hy - (sixGoalDivesX o p e f y ^ 2 * radius (p e) (p f) ^ 2) * oo

/-- **The step along the own circle in these coordinates.** -/
theorem sixGoalDives_ownSlide {R c d W mz kz k1 r : ℝ} (oo : o * o = 1) (hR : 0 < R) (c0 : 0 < c) (d0 : 0 < d) (cd : c ^ 2 + d ^ 2 = 1) (h1 : mz = o * (W + c ^ 2) * R) (h2 : kz = o * (-c + c ^ 2) * R) (h3 : k1 = c * d * R)
    (hr : r = c * R) (O : mz ^ 2 ≤ (kz ^ 2 + k1 ^ 2) * k1 ^ 2 / (144 * r ^ 2)) : (W + c ^ 2) ^ 2 ≤ c ^ 2 * d ^ 4 / 72 := by
  have a1 : mz ^ 2 = (W + c ^ 2) ^ 2 * R ^ 2 := by rw [h1]; linear_combination ((W + c ^ 2) ^ 2 * R ^ 2) * oo
  have a2 : kz ^ 2 = (c - c ^ 2) ^ 2 * R ^ 2 := by rw [h2]; linear_combination ((c - c ^ 2) ^ 2 * R ^ 2) * oo
  rw [a1, a2, h3, hr] at O
  have R2 : 0 < R ^ 2 := by positivity
  have e4 : ((c - c ^ 2) ^ 2 * R ^ 2 + (c * d * R) ^ 2) * (c * d * R) ^ 2 / (144 * (c * R) ^ 2) = c ^ 2 * d ^ 2 * ((1 - c) ^ 2 + d ^ 2) / 144 * R ^ 2 := by field_simp
  rw [e4] at O
  refine (le_of_mul_le_mul_right O R2).trans ?_
  have c1 : c < 1 := by nlinarith
  have dd : d ^ 2 = 1 - c ^ 2 := by linarith
  have e5 : c ^ 2 * d ^ 4 / 72 - c ^ 2 * d ^ 2 * ((1 - c) ^ 2 + d ^ 2) / 144 = c ^ 2 * d ^ 2 * (c * (1 - c)) / 72 := by
    rw [show d ^ 4 = d ^ 2 * d ^ 2 by ring]; linear_combination (c ^ 2 * d ^ 2 / 144) * dd
  have e6 : 0 ≤ c ^ 2 * d ^ 2 * (c * (1 - c)) / 72 := by have := mul_nonneg c0.le (sub_nonneg.2 c1.le); positivity
  linarith

/-- **`z` stays beyond the tangent in `h`**, for every choice, when it makes a step outside and `h` rests or makes a short step along the circle; the three others are on the circle. -/
theorem sixGoalDives_nearAfter (S : SixGoalComeBackOne o p e f z) (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hm : step5 χ n m col τ s p z ≠ p z) (cx : OnCirc (p e) (p f) x) (lx : x 1 < p e 1) (hx : SixGoalInsideNear p h x) : SixGoalComeBackNear (p e) (p f) (step5 χ n m col τ s p z) x := by
  have hR := S.pos
  have H := S.pair
  obtain ⟨c, d, x0, y0, t, N⟩ := sixGoalDives_numbers S Q
  have oa : |o| = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have ds : ∀ x y : P, |sixGoalDivesX o p e f x - sixGoalDivesX o p e f y| = |x 0 - y 0| / radius (p e) (p f) := fun x y => by
    rw [sixGoalDives_xSub, ← mul_sub, abs_div, abs_mul, oa, one_mul, abs_of_pos hR]
  have sh : ∀ {j v : Fin n} {y : P}, SixGoalInsideNear p j y → 0 < |sixGoalDivesX o p e f (p v) - sixGoalDivesX o p e f (p j)| →
      3 * |sixGoalDivesX o p e f y - sixGoalDivesX o p e f (p j)| < |sixGoalDivesX o p e f (p v) - sixGoalDivesX o p e f (p j)| := fun {j v y} hy pos => by
    rcases hy with hy | hy
    · rw [hy, sub_self, abs_zero, mul_zero]; exact pos
    · have : p v 0 ≠ p j 0 := fun h => by rw [ds, h, sub_self, abs_zero, zero_div] at pos; exact lt_irrefl _ pos
      rw [ds, ds, ← mul_div_assoc, div_lt_div_iff_of_pos_right hR]; linarith [hy v this]
  obtain ⟨xe, xf⟩ := sixGoalDives_xEnds H hR
  have x2 : -1 < x0 := by nlinarith [N.xy, N.y0, N.x1]
  have s1 := sh (v := e) hx; rw [xe, N.hx, abs_of_pos (by linarith [N.x1])] at s1
  have s1 := s1 (by linarith [N.x1])
  have s0 := sh (v := f) hx; rw [xf, N.hx, abs_of_neg (by linarith)] at s0
  have s0 := s0 (by linarith)
  have T : 0 < t * (1 - x0) := mul_pos N.t0 (by linarith [N.x1])
  have s2 := sh (v := z) hx; rw [N.zx, N.hx, abs_of_neg (by linarith)] at s2
  have s2 := s2 (by linarith)
  have sd := sh (j := z) (v := h) (Or.inr Q.go.short); rw [N.zx, N.hx, abs_of_pos (by linarith)] at sd
  have sd := sd (by linarith)
  have r0 : 3 * |sixGoalDivesX o p e f x - x0| < 1 + x0 := by linarith
  have r2 : 3 * |sixGoalDivesX o p e f x - x0| < t * (1 - x0) := by linarith
  have vx := sixGoalComeBack_uvLow hR lx
  have ux := sixGoalDives_xCirc H hR cx
  have vv : ∀ x y : P, sixGoalComeBackV (p e) (p f) x - sixGoalComeBackV (p e) (p f) y = (y 1 - x 1) / radius (p e) (p f) := fun x y => by
    unfold sixGoalComeBackV; rw [← sub_div]; congr 1; ring
  have kg0 : o * p k 0 < o * p g 0 := Q.c1.trans (Q.c2.trans Q.c3)
  obtain ⟨rk, mk, lk, cir⟩ := sixGoalDives_ownCoords H hR N kg0
  have nh : ¬ OnCirc (p g) (p k) (p h) := fun hC => by
    have h1 := cir _ c (by rw [← rk]; exact (fiveEndlessRun_circ_swap Q.lev).1 hC)
    have h2 := lk (p h)
    rw [N.hx, N.hy] at h1
    rw [N.hy] at h2
    have h3 : 2 * d * (y0 - d) = 0 := by linear_combination N.xy - h1 - N.cd
    have h4 : y0 - d = 0 := (mul_eq_zero.1 h3).resolve_left (by have := N.d0; positivity)
    rw [h4] at h2
    have := Q.hl; rw [Q.lev] at this; linarith
  rw [sixGoalDives_xNear H hR]
  rcases sixGoalDives_downShape Q hχ hp hs hm nh with D | ⟨C, -, O⟩
  · have D' := vv (step5 χ n m col τ s p z) (p z)
    have D0 := div_nonneg (sub_nonneg.2 D.le) hR.le
    rw [← D', N.zy] at D0
    have := sixGoalDives_unitDown (t := t) (δ := sixGoalDivesX o p e f (step5 χ n m col τ s p z) - (x0 + t * (x0 - 1)))
      (D := sixGoalComeBackV (p e) (p f) (step5 χ n m col τ s p z) - (y0 + t * y0)) N.xy ux N.y0 vx s1 r0 r2 (by linarith) D0
    refine this.trans_eq ?_
    ring
  · have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
    have c0 := N.c0
    have Cz := cir _ c (by rw [← rk]; exact (fiveEndlessRun_circ_swap Q.lev).1 C)
    rw [N.zx, N.zy] at Cz
    obtain ⟨e1, e2⟩ := sixGoalDives_unitOwn N.cd N.c0 N.d0 N.l N.ne Cz
    clear nh vv sh s0 s2 sd
    obtain ⟨O1, O2⟩ := O
    have zz := ds (step5 χ n m col τ s p z) (p z)
    have m1 := mk (step5 χ n m col τ s p z)
    have l1 := lk (step5 χ n m col τ s p z)
    have cS := cir (step5 χ n m col τ s p z)
    have m2 := mk (p z)
    have m3 := mk (p k)
    have l2 := lk (p z)
    have cH := cir (p h) (c / 2)
    rw [N.zx, e1] at m2 zz
    rw [N.kx] at m3
    rw [N.zy, e2] at l2
    rw [N.hx, N.hy] at cH
    clear mk lk cir ds Cz
    generalize step5 χ n m col τ s p z = z' at *
    have wd : d < sixGoalComeBackV (p e) (p f) z' := by
      by_contra h
      have := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hR.le
      linarith
    rcases O2 with ⟨O2, O3⟩ | ⟨O2, O3, O4, O5⟩
    · exact sixGoalDives_unitSlide N.cd N.c0 N.d0 N.xy ux N.y0 vx e1 e2 s1 r0 r2 (cS c (by rw [← rk]; exact O2)) wd
        (sixGoalDives_ownSlide (mz := z' 0 - p z 0) (kz := p k 0 - p z 0) (k1 := p k 1 - p z 1) oo hR c0 N.d0 N.cd (by linear_combination m1 - m2) (by linear_combination m3 - m2) (by linear_combination -l2) rk O3)
    · have c2 : c < 1 / 2 := by
        rw [m2, rk, abs_mul, abs_mul, oa, one_mul, abs_neg, abs_of_nonneg (sq_nonneg c), abs_of_pos hR] at O2
        have : c * (c * radius (p e) (p f)) < 1 / 2 * (c * radius (p e) (p f)) := by linarith
        exact lt_of_mul_lt_mul_right this (by positivity)
      refine sixGoalDives_unitDive N.cd N.c0 N.d0 N.xy ux vx e1 e2 r2 c2 ((cH (by rw [O5, rk]; ring)).trans (by ring)) ((cS (c / 2) (by rw [O4, rk]; ring)).trans (by ring)) wd ?_
      rw [sub_neg_eq_add] at zz
      rw [zz, div_le_iff₀ hR]; rw [rk] at O3; linarith

/-- **`z` does not come in, and two spent stay**, for every choice, when `z` moves: the three others are on the circle.  With `sixGoalComeBack_twoNext` for a round in which `z` rests. -/
theorem sixGoalDives_twoMove (S : SixGoalComeBackOne o p e f z) (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hm : step5 χ n m col τ s p z ≠ p z) (U : SixGoalComeBackTwo p e f z) (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (S' : SixGoalComeBackOne o q e f z) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackTwo q e f z := by
  have land : ∀ j, j ≠ e → j ≠ f → j ≠ z → ¬ FiveSingleBlindRat (p e) (p f) (p j) → ¬ FiveSingleBlindRat (q e) (q f) (q j) := fun j je jf jz rj => by
    rw [ee, ef, es]
    rcases S.seesMove (col := col) (τ := τ) hχ hp hs je jf jz (sixGoalReturns_seers Q hp je jf jz).1 with r | r
    · rw [r]; exact rj
    · exact r.2.2.1
  by_cases rk : FiveSingleBlindRat (p e) (p f) (p k)
  swap
  · have rg : ¬ FiveSingleBlindRat (p e) (p f) (p g) := fun h => rk (sixGoalUnseen_ratLevel Q.lev h)
    exact S'.start hq ⟨Q.ai.1, Q.ai.2, Q.az⟩ ⟨Q.ci.1, Q.ci.2, Q.cz⟩ Q.ac (land g Q.ai.1 Q.ai.2 Q.az rg) (land k Q.ci.1 Q.ci.2 Q.cz rk)
  have hl := S.pair.lev.symm
  have ch := S.on h Q.bi.1 Q.bi.2 Q.bz
  have ck := S.on k Q.ci.1 Q.ci.2 Q.cz
  obtain ⟨ce, cf⟩ := circ_ends hl
  have tw : ∀ {X Y W : P}, turn X Y W = 0 → turn X W Y = 0 := fun h => by unfold turn at h ⊢; linarith
  have tz : ∀ {X Y W : P}, turn X Y W = 0 → turn W Y X = 0 := fun h => by unfold turn at h ⊢; linarith
  have re : FiveSingleBlindRat (p e) (p f) (p e) := ⟨0, by unfold Program.unit; simp⟩
  have rf' : FiveSingleBlindRat (p e) (p f) (p f) := ⟨0, by unfold Program.unit; simp [hl]⟩
  have nh := (sixGoalComeBack_keepNear (x := p h) S.pos hl (Or.inl rfl) ch (S.pair.low h Q.bi.1 Q.bi.2) S.out S.midZ (tw Q.te)).1
  have nk := (sixGoalComeBack_keepNear (x := p k) S.pos hl (Or.inr rfl) ck (S.pair.low k Q.ci.1 Q.ci.2) S.out S.midZ (tw Q.tf)).1
  have sh : ¬ SixGoalComeBackSpent (p e) (p f) (p z) (p h) := by
    rintro (h' | h')
    · exact h'.1 nh
    · exact h'.2 (p e) ce (hp.ne Q.bi.1.symm) (tz Q.te) re
  have sk : ¬ SixGoalComeBackSpent (p e) (p f) (p z) (p k) := by
    rintro (h' | h')
    · exact h'.1 nk
    · exact h'.2 (p f) cf (hp.ne Q.ci.2.symm) (tz Q.tf) rf'
  have only : ∀ i, (i ≠ e ∧ i ≠ f ∧ i ≠ z) → i = g ∨ i = h ∨ i = k := fun i hi => (Q.all i hi.1 hi.2.1).resolve_left hi.2.2
  have rh : ¬ FiveSingleBlindRat (p e) (p f) (p h) := by
    rcases U with ⟨i, hi, -, ri⟩ | ⟨i, j, hi, hj, si, sj, un⟩
    · rcases only i hi with e1 | e1 | e1
      · exact absurd (sixGoalUnseen_ratLevel Q.lev.symm rk) (e1 ▸ ri)
      · exact e1 ▸ ri
      · exact absurd rk (e1 ▸ ri)
    · exfalso
      rcases only i hi with e1 | e1 | e1
      · rcases only j hj with e2 | e2 | e2
        · rw [e1, e2] at un; exact un (by unfold turn; ring)
        · exact sh (e2 ▸ sj)
        · exact sk (e2 ▸ sj)
      · exact sh (e1 ▸ si)
      · exact sk (e1 ▸ si)
  refine Or.inl ⟨h, ⟨Q.bi.1, Q.bi.2, Q.bz⟩, ?_, land h Q.bi.1 Q.bi.2 Q.bz rh⟩
  have c' := S'.on h Q.bi.1 Q.bi.2 Q.bz
  have l' := S'.pair.low h Q.bi.1 Q.bi.2
  rw [ee, ef] at c' ⊢
  rw [ee] at l'
  rw [es] at c' l' ⊢
  exact sixGoalDives_nearAfter S Q hχ hp hs hm c' l' (sixGoalReturns_allShort Q hχ hp hs Q.bi.1 Q.bi.2)

/-- **`z` does not come into the disc while the three others are on the circle**, for every choice and wherever they are. -/
theorem sixGoalDives_noWayIn (S : SixGoalComeBackOne o p e f z) (B : SixGoalInsideBase o p e f z a b k) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ¬ InDisc (p e) (p f) (step5 χ n m col τ s p z) := by
  by_cases hm : step5 χ n m col τ s p z = p z
  · rw [hm]; exact S.out
  have key : ∀ {o : ℝ} {e f g h k : Fin n}, SixGoalComeBackOne o p e f z → SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) → ¬ InDisc (p e) (p f) (step5 χ n m col τ s p z) := fun {o e f g h k} S Q =>
    sixGoalDives_nearOut (S.on h Q.bi.1 Q.bi.2 Q.bz) (sixGoalDives_nearAfter S Q hχ hp hs hm (S.on h Q.bi.1 Q.bi.2 Q.bz) (S.pair.low h Q.bi.1 Q.bi.2) (Or.inl rfl))
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact key S Q
  · exact fun D => key (sixGoalDives_oneSwap S) Q ((fiveQuiet_disc_swap S.pair.lev.symm).1 D)

end Moves

/-! ## The first dive -/

section First

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l v w z : Fin n}

/-- Of four robots between the ends `z`, `h`, `i`, `j` are all. -/
theorem sixGoalDives_four (four : (fiveQuietInner e f).card ≤ 4) (hz : z ≠ e ∧ z ≠ f) (hh : h ≠ e ∧ h ≠ f ∧ h ≠ z) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z) (hj : j ≠ e ∧ j ≠ f ∧ j ≠ z) (hij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (hl : l ≠ e ∧ l ≠ f) :
    l = z ∨ l = h ∨ l = i ∨ l = j := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have h5 : ({l, z, h, i, j} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hij]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ih.symm, jh.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hh.2.2.symm, hi.2.2.symm, hj.2.2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n1, n2, n3, n4⟩
  have h6 : ({l, z, h, i, j} : Finset (Fin n)) ⊆ fiveQuietInner e f := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine fiveQuiet_inner.2 ?_
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [hl, hz, ⟨hh.1, hh.2.1⟩, ⟨hi.1, hi.2.1⟩, ⟨hj.1, hj.2.1⟩]
  have := Finset.card_le_card h6
  omega

/-- **Who dives first**, for every choice and all colours: `z` is outside, the three others are on the circle.  If `j` goes from the circle to another place than one of the circle, then it does not see `z`; a robot `h` beside the
line hides `z` from it, and all three are on rational places. -/
theorem sixGoalDives_diver (S : SixGoalComeBackOne o p e f z) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ≠ e ∧ j ≠ f ∧ j ≠ z) (dj : ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p j)) :
    ¬ SeesOpaque p j z ∧ (∃ h, (h ≠ e ∧ h ≠ f ∧ h ≠ z) ∧ h ≠ j ∧ SixGoalComeBackNear (p e) (p f) (p z) (p h) ∧ turn (p z) (p h) (p j) = 0) ∧
      ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → FiveSingleBlindRat (p e) (p f) (p k) := by
  have cj := S.on j hj.1 hj.2.1 hj.2.2
  have sz : ¬ SeesOpaque p j z := fun sz => by
    rcases S.seesMove (col := col) (τ := τ) hχ hp hs hj.1 hj.2.1 hj.2.2 sz with r | r
    · exact dj (by rw [r]; exact cj)
    · exact dj r.2.1
  obtain ⟨sje, sjf⟩ := S.seesEnds hp hj.1 hj.2.1 hj.2.2
  refine ⟨sz, (S.hidden hp hj.1 hj.2.1 hj.2.2 sz).2, fun k hk => ?_⟩
  rcases sixGoalComeBack_diveRat (χ := χ) (col := col) (τ := τ) hp S.pair hs hj.1 hj.2.1 sje sjf cj (fun w we wf _ sw => S.on w we wf fun h => sz (h ▸ sw)) with r | r | ⟨rj, ra⟩
  · exact absurd (by rw [r]; exact cj) dj
  · exact absurd r dj
  by_cases kj : k = j
  · rw [kj]; exact rj
  · exact ra k hk.1 hk.2.1 kj (S.seesDisc hp hj.1 hj.2.1 hj.2.2 kj (le_of_eq (S.on k hk.1 hk.2.1 hk.2.2)))

/-- **At most one robot dives in the round of the first dive**, for every choice and all colours: four robots between the ends. -/
theorem sixGoalDives_oneDiver (S : SixGoalComeBackOne o p e f z) (four : (fiveQuietInner e f).card ≤ 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z)
    (hj : j ≠ e ∧ j ≠ f ∧ j ≠ z) (di : ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p i)) (dj : ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p j)) : i = j := by
  by_contra hij
  obtain ⟨si, ⟨h, hh, hi', nh, l⟩, -⟩ := sixGoalDives_diver S hχ hp hs hi di
  obtain ⟨sj, ⟨h', hh', hj', nh', l'⟩, -⟩ := sixGoalDives_diver S hχ hp hs hj dj
  have ni := (S.hidden hp hi.1 hi.2.1 hi.2.2 si).1
  have nj := (S.hidden hp hj.1 hj.2.1 hj.2.2 sj).1
  have hj0 : h ≠ j := fun h => nj (h ▸ nh)
  have e1 : h' = h := by
    rcases sixGoalDives_four four S.zi hh hi hj hij hi'.symm hj0.symm ⟨hh'.1, hh'.2.1⟩ with e1 | e1 | e1 | e1
    · exact absurd e1 hh'.2.2
    · exact e1
    · exact absurd nh' (e1 ▸ ni)
    · exact absurd e1 hj'
  rw [e1] at l'
  have on := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => S.on k hk.1 hk.2.1 hk.2.2
  exact hij (hp (sixGoalComeBack_twoPlaces S.pos (on h hh) (on i hi) (on j hj) S.out (hp.ne hi') (hp.ne hj0) l l'))

end First

/-! ## The run -/

section Run

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b i j k z : Fin n} {r t u T : ℕ}

/-- **One round with two spent robots, wherever `z` goes**, for every choice and all colours: `z` stays outside, the three others stay on the circle, and two are spent again. -/
theorem sixGoalDives_next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card = 4) (S : SixGoalComeBackOne (-1) p a b z) (U : SixGoalComeBackTwo p a b z)
    (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (H : Pair (-1) q a b) (ee : q a = p a) (ef : q b = p b) : SixGoalComeBackOne (-1) q a b z ∧ SixGoalComeBackTwo q a b z := by
  obtain ⟨g', h', k', B⟩ := sixGoalInside_base four (fiveQuiet_inner.2 S.zi) S.pair S.out
  have S' : SixGoalComeBackOne (-1) q a b z := ⟨H, S.zi, by rw [ee, ef, es]; exact sixGoalDives_noWayIn S B hχ hp hs, fun j ja jb jz => by rw [ee, ef, es]; exact S.onNext four.le hχ hp hs U ja jb jz⟩
  refine ⟨S', ?_⟩
  by_cases hm : step5 χ n m col τ s p z = p z
  · exact S.twoNext hχ hp hs U es hq ee ef (by rw [es]; exact hm)
  have hl : p a 1 = p b 1 := S.pair.lev.symm
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact sixGoalDives_twoMove S Q hχ hp hs hm U es hq S' ee ef
  · exact sixGoalDives_twoSwap H.lev (sixGoalDives_twoMove (sixGoalDives_oneSwap S) Q hχ hp hs hm (sixGoalDives_twoSwap hl U) es hq (sixGoalDives_oneSwap S') ef ee)

theorem sixGoalDives_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (S : SixGoalComeBackOne (-1) (c u) a b z) (U : SixGoalComeBackTwo (c u) a b z) (ut : u ≤ t) (tT : t ≤ T) : SixGoalComeBackOne (-1) (c t) a b z ∧ SixGoalComeBackTwo (c t) a b z := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr S.pair rest
  induction t, ut using Nat.le_induction with
  | base => exact ⟨S, U⟩
  | succ t ut ih =>
    obtain ⟨S', U'⟩ := ih (by omega)
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t ut (by omega)
    exact sixGoalDives_next hχ (hr.inj t) hs four S' U' es (hr.inj (t + 1)) (pr (t + 1) (by omega) tT) ee ef

/-- **No dive after two robots are on irrational places, however `z` moves**, for every choice and all colours: four robots between the ends, which rest from `u` to `T`; in the round `u` one of the four, `z`, is outside the disc, the
three others are on the circle, and two of these, `i` and `j`, are on irrational places.  Then up to `T` the three others stay on the circle, `z` stays outside, and nobody is strictly inside. -/
theorem sixGoalDives_never (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k))
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (iz : i ≠ z) (jz : j ≠ z) (ij : i ≠ j) (ri : ¬ FiveSingleBlindRat (c u a) (c u b) (c u i)) (rj : ¬ FiveSingleBlindRat (c u a) (c u b) (c u j))
    (ut : u ≤ t) (tT : t ≤ T) : (∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k)) ∧ ¬ InDisc (c t a) (c t b) (c t z) ∧ ∀ v, ¬ SixGoalReturnsLoose (c t) a b v := by
  obtain ⟨i1, i2⟩ := fiveQuiet_inner.1 hi
  obtain ⟨j1, j2⟩ := fiveQuiet_inner.1 hj
  have S : SixGoalComeBackOne (-1) (c u) a b z := ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
  obtain ⟨S', -⟩ := sixGoalDives_run hχ hr four rest S (S.start (hr.inj u) ⟨i1, i2, iz⟩ ⟨j1, j2, jz⟩ ij ri rj) ut tT
  exact ⟨fun k hk kz => S'.on k (fiveQuiet_inner.1 hk).1 (fiveQuiet_inner.1 hk).2 kz, S'.out, S'.noLoose⟩

/-- **`z` comes in only after a dive**, for every choice and all colours, wherever the three others are on the circle: `z` is outside in the round `u`, and in every round before `T` the three others are on the circle.  Then `z` is
outside up to `T`, however it moves. -/
theorem sixGoalDives_staysOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ r, u ≤ r → r < T → ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c r a) (c r b) (c r k)) (ut : u ≤ t) (tT : t ≤ T) :
    ¬ InDisc (c t a) (c t b) (c t z) := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  induction t, ut using Nat.le_induction with
  | base => exact out
  | succ t ut ih =>
    have O := ih (by omega)
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t ut (by omega)
    have P := pr t ut (by omega)
    obtain ⟨g', h', k', B⟩ := sixGoalInside_base four hz P O
    have S : SixGoalComeBackOne (-1) (c t) a b z := ⟨P, fiveQuiet_inner.1 hz, O, fun k k1 k2 kz => on t ut (by omega) k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
    rw [ee, ef, es]
    exact sixGoalDives_noWayIn S B hχ (hr.inj t) hs

/-- **When somebody is strictly inside, at most one robot of the circle was on an irrational place at any time before**, for every choice and all colours, however `z` moves: the ends rest from `u` to `T`, and in the round `T`
somebody is strictly inside.  Then in every round `t` of this time in which `z` is outside and the three others are on the circle, at most one of them is on an irrational place. -/
theorem sixGoalDives_before (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (hv : ∃ v, SixGoalReturnsLoose (c T) a b v) (ut : u ≤ t) (tT : t ≤ T) (out : ¬ InDisc (c t a) (c t b) (c t z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k))
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (iz : i ≠ z) (jz : j ≠ z) (ri : ¬ FiveSingleBlindRat (c t a) (c t b) (c t i)) (rj : ¬ FiveSingleBlindRat (c t a) (c t b) (c t j)) : i = j := by
  by_contra ij
  obtain ⟨v, hv⟩ := hv
  have rt := rest t ut tT
  exact (sixGoalDives_never (u := t) (T := T) (t := T) hχ hr four ((sixGoalComeBack_window hχ hr H rest).1 t ut tT)
    (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans rt.1.symm, (rest r (by omega) a2).2.trans rt.2.symm⟩) hz out on hi hj iz jz ij ri rj tT le_rfl).2.2 v hv

/-- **The first dive**, for every choice and all colours: in the round `t` one robot `z` is outside, the three others are on the circle, and in the round `t + 1` somebody is strictly inside.  Then exactly one robot is, it is not `z`,
it did not see `z`, and in the round `t` all three were on rational places. -/
theorem sixGoalDives_first (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c t) a b) (ee : c (t + 1) a = c t a ∧ c (t + 1) b = c t b) (hz : z ∈ fiveQuietInner a b)
    (out : ¬ InDisc (c t a) (c t b) (c t z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k)) (hi : SixGoalReturnsLoose (c (t + 1)) a b i) :
    i ≠ z ∧ ¬ SeesOpaque (c t) i z ∧ (∀ k ∈ fiveQuietInner a b, k ≠ z → FiveSingleBlindRat (c t a) (c t b) (c t k)) ∧ ¬ InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) z) ∧ ∀ j, SixGoalReturnsLoose (c (t + 1)) a b j → j = i := by
  obtain ⟨s, hs, es⟩ := hr.step t
  obtain ⟨g', h', k', B⟩ := sixGoalInside_base four hz H out
  have S : SixGoalComeBackOne (-1) (c t) a b z := ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
  have O : ¬ InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) z) := by rw [ee.1, ee.2, es]; exact sixGoalDives_noWayIn S B hχ (hr.inj t) hs
  have D : ∀ j, SixGoalReturnsLoose (c (t + 1)) a b j → (j ≠ a ∧ j ≠ b ∧ j ≠ z) ∧ ¬ OnCirc (c t a) (c t b) (step5 χ n m col (σ t) s (c t) j) := fun j ⟨j1, j2, j3⟩ =>
    ⟨⟨j1.1, j1.2, fun h => O (h ▸ j2)⟩, by rw [ee.1, ee.2, es] at j3; exact j3⟩
  obtain ⟨i1, i2⟩ := D i hi
  obtain ⟨d1, -, d3⟩ := sixGoalDives_diver S hχ (hr.inj t) hs i1 i2
  exact ⟨i1.2.2, d1, fun k hk kz => d3 k ⟨(fiveQuiet_inner.1 hk).1, (fiveQuiet_inner.1 hk).2, kz⟩, O, fun j hj => sixGoalDives_oneDiver S four.le hχ (hr.inj t) hs (D j hj).1 i1 (D j hj).2 i2⟩

/-- **The two counts without `SixGoalComeBackPlain`**, for every choice and all colours, with the hypotheses of `sixGoalDives_never`: no robot comes into the disc from `u` to `T`, and each moves at most sixteen times outside it. -/
theorem sixGoalDives_counts (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k))
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (iz : i ≠ z) (jz : j ≠ z) (ij : i ≠ j) (ri : ¬ FiveSingleBlindRat (c u a) (c u b) (c u i)) (rj : ¬ FiveSingleBlindRat (c u a) (c u b) (c u j))
    (uT : u ≤ T) (hk : k ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b k u T).card = 0 ∧ (sixGoalComeBackOut c a b k u T).card ≤ 16 := by
  have N : ∀ t, u ≤ t → t ≤ T → _ := fun t => sixGoalDives_never (t := t) hχ hr four H rest hz out on hi hj iz jz ij ri rj
  have h0 : (sixGoalComeBackIns c a b k u T).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr'
    obtain ⟨r0, r1, r2⟩ := Finset.mem_filter.1 hr'
    have r0 := Finset.mem_Ico.1 r0
    by_cases kz : k = z
    · rw [kz] at r2; exact (N (r + 1) (by omega) (by omega)).2.1 r2
    · exact r1 (le_of_eq ((N r r0.1 r0.2.le).1 k hk kz))
  have := sixGoalComeBack_outByIns hχ hr four H rest hk uT
  exact ⟨h0, by omega⟩

/-- **Up to the first dive**, for every choice and all colours, wherever the three others are on the circle: no robot comes into the disc, and each moves at most sixteen times outside it. -/
theorem sixGoalDives_countsBefore (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ r, u ≤ r → r < T → ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c r a) (c r b) (c r k))
    (uT : u ≤ T) (hk : k ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b k u T).card = 0 ∧ (sixGoalComeBackOut c a b k u T).card ≤ 16 := by
  have h0 : (sixGoalComeBackIns c a b k u T).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr'
    obtain ⟨r0, r1, r2⟩ := Finset.mem_filter.1 hr'
    have r0 := Finset.mem_Ico.1 r0
    by_cases kz : k = z
    · rw [kz] at r2; exact sixGoalDives_staysOut (t := r + 1) hχ hr four H rest hz out on (by omega) (by omega) r2
    · exact r1 (le_of_eq (on r r0.1 r0.2 k hk kz))
  have := sixGoalComeBack_outByIns hχ hr four H rest hk uT
  exact ⟨h0, by omega⟩

end Run

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalDives
