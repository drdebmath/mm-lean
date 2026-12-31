module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns

/-!
# Six robots: what comes before a `Pair` is lost again, and how deep the robots are at the next one

Hub task #8078 (continues #8059, `Opaque/SixGoalEndsPairReturns.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  It stays OPEN whether a `Pair` can be lost again and again without `Goal3`** (item (1) of the task): no bound and no such run is given.  **Item (3), the low landings, is not treated.**  Item (2) is answered.  Proved for every choice:

* **How deep the robots are at the next `Pair`, after ONE end or BOTH went in** (item (2), `_next`): with `W` the old distance of the ends, `W'` the new one, and all at most `7 / 6 W + K` deep before, all are at most `7 / 6 W' + 7 / 6 W + K` deep in it.  No robot is left out: also those that the new end did not see, or that moved.
* **Nobody is on a heir place in the first round of the next `Pair`** (`_climb`, `_next`), except if both ends went in and the two new ones are level at once.
* **While the ends rest, nobody comes to a heir place if the ends have one colour, and a robot that sees neither end never does** (`_comes`), for every number of robots.  After a way out nobody is on one, unless both ends moved and a robot was deeper than `2 W` (`_out`, `_deepBefore`).
* **So a loss needs one of three things** (`_often`): (1) both ends went in and are replaced at once, with a robot on a heir place; (2) a round with resting ends in `Long`, a condition on ONE state, with ends of two colours; (3) a round in which both ends go out, and a robot deeper than `2 W` before it.
  This is contained in the old residual (`_smaller`); what is taken out is settled: the blind case of `SixGoalEndsPairReturnsLeft`, ends of one colour, and a robot deeper than `W / 3` at the new `Pair` with nothing else.

"The circle" is the one over the ends as diameter, "the disc" the closed disc of it, `W` the distance of the ends in the same round.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; "deep" is measured from their level.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.
`Departure`: an end goes in.  "Heir place" (`SixGoalEndsPairReturnsHeir`): the place of the circle at the angle `brk m` on either side, `m` the number of colours of the palette; "sharp": a rational place of the circle at least as deep.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsPairLosses` or `SixGoalEndsPairLosses`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).  "Round of the program" stands for: distinct places, signs `1` or `-1`, one round of `step5 χ`.
"Four" stands for: at most four robots between the ends.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **what a run without `Goal3` does, any start**: two losses as in `Loss` after every round; or one `Pair` for ever, with the alternatives of `sixGoalEndsPairReturns_run` | `_run` | PROVED for six robots.  Run; never `Goal3` from `T` on |
| **ends that go in again and again: two losses as in `Loss` after every round** | `_often` | PROVED for six robots.  Run; never `Circle` from `T` on; `Departure` again and again; the round is `T` or later |
| two losses one after the other, and (1), (2) or (3) from above between them | `Loss` | DEFINED |
| **`Loss` is contained in `SixGoalEndsPairReturnsLoss`** | `_smaller` | PROVED for six robots.  Run; `Loss` |
| **the next `Pair` after a way in of one end or of both, the depths in it, and nobody on a heir place in it unless both went in and it is there at once** | `_next` | PROVED for six robots.  Run; `0 ≤ K`; `Depth K` in round `r`; `Departure` in round `r` |
| **a loss from a `Pair` with nobody on a heir place: before it (2) or (3)** | `_before` | PROVED.  Run; four; the `Pair` in round `v`, nobody on a heir place in it; `Departure` in round `t`, `v ≤ t`, none from `v` to before `t`; no `Circle` from `v` to before `t` |
| only (2) is left | `_tame` | PROVED.  As `_before`, and `0 ≤ K`, `Depth K` in round `v`, `6 K ≤ 5 W` |
| **ends of one colour: the `Pair` stays** | `_oneColour` | PROVED.  Run; four; `0 ≤ K`, `Depth K` in round `v`, `6 K ≤ 5 W`, nobody on a heir place in it; the ends have one colour; `v ≤ t`; no `Circle` from `v` to before `t` |
| the state before a robot comes to a heir place: ends of two colours; a robot on a sharp place that sees both ends, nobody off the circle and another sharp place that is taken; a robot outside the disc is hidden from it by one of the circle | `Long` | DEFINED, a condition on one configuration |
| it is contained in `SixGoalEndsPairReturnsLeft` | `Long.left` | PROVED for every `n`.  `Long` |
| a robot is deeper than `2 W` | `Deep` | DEFINED, a condition on one configuration |
| **who comes to a heir place while the ends rest: the configuration was in `Long`** | `_comes` | PROVED for every `n`.  Run; `Pair (-1)`, no `Circle` before the round; both ends rest; the robot, between the ends, is on a heir place after the round, not before |
| **a robot on a heir place after a way out: both ends moved, it is deeper than three times the old distance** | `_out` | PROVED for every `n`.  Run; `2 ≤ m`; `Pair (-1)`; no `Departure` in the round, a way out; the robot, between the ends, is on a heir place after it |
| the same, and the state before the round is in `Deep` | `_deepBefore` | PROVED.  As `_out`, and four |
| **who comes to a rational place of the circle over the ends sees both ends, was on the circle, and saw nobody between the ends off it** | `_sees` | PROVED for every `n`, a round of the program.  `Chooser χ`; `Pair (-1)`; the robot is between the ends and moves; its new place is on the circle, below the ends, and rational |
| the homothety behind it, for places, and its real forms | `_inside`, `_strict`, `_steep` | PROVED.  The hypotheses are those of the statements, on places and on reals |
| **a robot that sees both ends goes along the circle to the height of a heir place only if the ends have two colours** | `_colour` | PROVED for every `n`, a round of the program.  `Pair (-1)`; `FiveQuietFull` (it sees both ends, all is on the circle); it is between the ends and moves, to a place of the circle at this height |
| the same in the chart, and in the frame of the robot | `_told`, `_frame` | PROVED for every `n`.  `_told`: a chart that `Reads` the configuration, `0 < m`, all on the arc, fewer than places, one colour, a `go`.  `_frame`: `0 < m`, one colour, distinct places, level ends, the robot below them on the circle sees both and only the circle, and goes to this height |
| **a robot whose column is within `W / 4` of the column of an end is not on a heir place** | `_shelf` | PROVED for every `n`.  `2 ≤ m`; `Pair o`; that column |
| the real form; the ends exchanged; a robot stays between the old columns of the ends | `_quarter`, `_heirSwap`, `_columns` | PROVED.  `_quarter`: on reals.  `_heirSwap`: level ends, heir place.  `_columns`: Run; `Pair (-1)`, the robot between the ends |
| **the climb to the next `Pair`: its first round, `f` alone on top before it, ends three times as far apart, nobody on a heir place** | `_climb` | PROVED for every `n`.  Run; `2 ≤ m`; `o = 1` or `o = -1`; not all in one column in round `x`; `f` alone on top in `x`; `x ≤ w`, `Pair o` of `u`, `f` in `w`; no `Departure` from `x` to before `w` |
| it begins after a way in of one end; after both, or the new `Pair` is there at once | `_oneIn`, `_bothIn` | PROVED for every `n`.  Run; `Pair o`; `e` goes in, and `f` does not (`_oneIn`) or does (`_bothIn`) |
| two colours or more | `_colours` | PROVED for every `n`.  `Run`; `Pair o`; `e` goes in |
| both ends go in in one round | `BothIn` | DEFINED |
| **the state of the depths with a constant `K`**: all at most `7 / 6 W + K` deep, level pairs with a robot below them at most `2 / 3 W + K` | `Depth` | DEFINED, a condition on one configuration |
| **it lasts, with the same `K`**, one round; up to the next `Departure` | `Depth.next`, `Depth.run` | PROVED.  Run; four; `0 ≤ K`; `Depth K`; no `Departure` in the round, in these rounds |
| after any round nobody is deeper than `7 / 6 W + K`, measured by the old ends | `Depth.fall`, `Depth.fallAll` | PROVED.  Run; four; `0 ≤ K`; `Depth K`; for `.fall` a robot between the ends |
| every `Pair` has it for some `K`; the state of #8059 is `K = 0` | `_some`, `_ofDepth` | PROVED for every `n`.  `Pair (-1)`; `SixGoalEndsPairReturnsDepth` |
| the depths in the climb, `w` the distance of the columns of the two ends: of four robots one at most `2 / 3 w + K`, of three one at most `4 / 3 w + K`, all at most `2 w + K` | `Climb` | DEFINED for six robots, a condition on one configuration |
| **it lasts a round** | `Climb.next` | PROVED for six robots.  `0 ≤ K`, `0 ≤ w`; `Climb`; a robot on the level `L` after the round; every robot as in `Falls` |
| it holds for a greater `w` | `Climb.mono` | PROVED for six robots.  `Climb`, `w ≤ w'` |
| a robot does not go down, or lands at most `2 / 3 w` below two level robots on its two sides that were not lower | `Falls` | DEFINED |
| all do so in a round of the climb, and `u` does not go inwards | `_falls` | PROVED for six robots.  Run; `o = 1` or `o = -1`; not all in one column; `f` the end of one side, alone on top, and resting; `u ≠ f` the end of the other side |
| robots that are deep after a round: two level robots besides them were not much less deep, or all were deep before | `_dig` | PROVED for six robots.  `0 ≤ w`; `Falls`; the robots of a set are deeper than `t` after the round |
| **the depths in the first round of the next `Pair`: at most `2 / 3 W' + K`** | `_climbDepth` | PROVED for six robots.  Run; `o = 1` or `o = -1`; `u ≠ f`; not all in one column in round `x`; `0 ≤ K`, all at most `K` below `f` in `x`; `x ≤ v`; from `x` to `v` `f` rests, alone on top, and `f`, `u` are the ends; the ends come three times as far apart in round `v` |
| both together, the left end first | `_climbed` | PROVED for six robots.  As `_climb`, and `0 ≤ K`, all at most `K` below `f` in `x` |
| whether a `Pair` can be lost again and again without `Goal3` | no name | OPEN |

## The proof

* **Blind robots.**  A move to a rational place of the circle over the ends is a long move on the circle over two level robots `k`, `l`, and all that the robot `j` sees is on this circle.  On its rays to the two ends it sees robots `v`, `w` of the circle over `k`, `l`.  If this is not the circle over the ends, stretch it at `j` until
  `k`, `l` come to the level of the ends: its two places on this level are between the ends, so the picture is in the disc.  The new place is strictly between `j` and its picture, so strictly inside the disc, not on the circle.
* **One colour.**  A long move of the chart to the height of a heir place obeys one of the two commands for the first and the last index, which are given only if the ends have different colours; all other places of the grid are deeper.
* **Columns.**  A heir place has `sin (brk m) ≥ 12 / 13`, so it is further than `W / 4` from the columns of both ends.  If only one end moves in a way out, the ends come four times as far apart and the others stay in the old columns.  If both move, `W' ≥ 7 W`, and a heir place is more than `3 W` deep.  A robot lands less than `W` below its old place or below a level pair, or above another robot, so some robot was deeper than `2 W` before the round.
* **The climb.**  After a way in the other end, or the higher one of the two new ones, is alone on top until the new end `u` comes to its level.  In that round `u` sees it and one more robot, so the new distance is at least four times that of `f` to the column of every other robot: nobody is on a heir place.
* **Depths in the climb.**  A robot falls only below two level robots, by at most `2 / 3 w`.  If four robots were deeper than `2 / 3 w + K`, take the highest of those that fell: the level pair above the leftmost and the rightmost of them gives two level robots besides the four that are not on top, and somebody is on top: seven robots.  In the same way with three robots and `4 / 3 w`.

`_told`, `_frame`, `_colour` take over text of `fiveDepartureBound_told`, `_frame`, `_heirMove` with small changes, `_climb` that of `sixGoalEndsPairReturns_after`, `Depth` with `.next`, `.run` that of `SixGoalEndsPairReturnsDepth` with a constant, `_often` that of `sixGoalEndsPairReturns_often`.

## What is not covered

* **Item (1): whether a `Pair` can be lost again and again without `Goal3`**, for two colours or more.  No bound on the number of losses, and no run with infinitely many.  `_often` only says what must come between two losses.
* **Each of the three cases of `Loss`**: (1) both ends went in, the two new ends are level at once and a robot is on a heir place; (2) `Long`, ends of two colours; (3) both ends go out in one round with a robot deeper than `2 W` before it.  None is excluded, and none is shown to come in a run, once or again and again.
* The colours of the new ends: nothing is proved about them, so `_oneColour` is not applied to a `Pair` that comes after a loss.
* The constant `K` of `_next` grows with every loss, and `6 K ≤ 5 W` of `_tame` is not shown for the next `Pair`; so (3) is not bounded over many losses.
* **Item (3): the landings of `SixGoalEndsPairReturnsLow`**: whether they can come for ever, and whether landings below two near level robots still stand in the way of `SixGoalEndsMovingFewLeft` in `_run`.  Not treated; `_run` has the alternatives of #8059 for a `Pair` that stays.
* That `Loss` is strictly smaller than `SixGoalEndsPairReturnsLoss` in some run: only the containment is proved, no example is given.
* Whether a `Pair` can stay for ever without `Goal3`; the residual of one end, `SixGoalEndsMovingFewLeft` (another task).
* Losses after the full semicircle.
* A bound on the number of epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* More than four robots between the ends, except where "every `n`" is written.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveBills

noncomputable section

open Classical

/-! ## A robot that sees neither end does not come to a rational place of the circle -/

section Blind

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {a b j : Fin n}

/-- On a half circle over a chord: the place nearer to the end of the chord is seen from the lower one at most as steeply as the end itself.  Real form. -/
theorem sixGoalEndsPairLosses_steep {x r q T D : ℝ} (hx : x ≤ r) (D0 : 0 < D) (q0 : 0 ≤ q) (hq : q ^ 2 = x * (D - x)) (hT : T ^ 2 = r * (D - r)) :
    (T - q) * r ≤ (r - x) * T := by
  have x0 : 0 ≤ x := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg q, mul_pos_of_neg_of_neg h (by linarith : x - D < 0)]
  have r0 : 0 ≤ r := x0.trans hx
  suffices x * T ≤ q * r by linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h := mul_nonneg (mul_nonneg (mul_nonneg x0 r0) D0.le) (sub_nonneg.2 hx)
  have e : (q * r) ^ 2 - (x * T) ^ 2 = x * r * D * (r - x) := by rw [mul_pow, mul_pow, hq, hT]; ring
  linarith

/-- A place between a place of the disc over `a`, `b` and the picture, with the factor `M`, of a place of the disc over `k`, `l` is strictly inside.  Real form. -/
theorem sixGoalEndsPairLosses_strict {M a a1 b k k1 l j0 j1 x0 x1 : ℝ} (M1 : 1 < M) (eH : a1 - j1 = M * (k1 - j1)) (eA : M * (j0 - k) ≤ j0 - a) (eB : M * (l - j0) ≤ b - j0) (CJ : (j1 - k1) ^ 2 = (j0 - k) * (l - j0))
    (CX : (x1 - k1) ^ 2 = (x0 - k) * (l - x0)) (h1 : 0 ≤ j0 - k) (h2 : 0 ≤ l - j0) (h3 : 0 ≤ x0 - k) (h4 : 0 ≤ l - x0) (d0 : 0 < (x0 - j0) ^ 2 + (x1 - j1) ^ 2) (hC : (x1 - a1) ^ 2 = (x0 - a) * (b - x0)) : False := by
  have M0 : 0 < M := by linarith
  have n1 := mul_nonneg M0.le h1
  have n2 := mul_nonneg M0.le h2
  have n3 := mul_nonneg M0.le h3
  have n4 := mul_nonneg M0.le h4
  have gY : (j1 + M * (x1 - j1) - a1) ^ 2 ≤ (j0 + M * (x0 - j0) - a) * (b - (j0 + M * (x0 - j0))) := by
    have e : j1 + M * (x1 - j1) - a1 = M * (x1 - k1) := by linear_combination -eH
    rw [e, mul_pow, CX, show M ^ 2 * ((x0 - k) * (l - x0)) = (M * (x0 - k)) * (M * (l - x0)) by ring]
    exact mul_le_mul (by linarith) (by linarith) n4 (by linarith)
  have gJ : (j1 - a1) ^ 2 ≤ (j0 - a) * (b - j0) := by
    have e : (j1 - a1) ^ 2 = (M * (j0 - k)) * (M * (l - j0)) := by
      rw [show j1 - a1 = M * (j1 - k1) by linear_combination -eH, mul_pow, CJ]; ring
    rw [e]
    exact mul_le_mul eA eB n2 (by linarith)
  have k1' := mul_nonneg (sub_pos.2 M1).le (sub_nonneg.2 gJ)
  have k2' := mul_pos (mul_pos M0 (sub_pos.2 M1)) d0
  have k3 : M * ((x0 - a) * (b - x0) - (x1 - a1) ^ 2) = (M - 1) * ((j0 - a) * (b - j0) - (j1 - a1) ^ 2) +
      ((j0 + M * (x0 - j0) - a) * (b - (j0 + M * (x0 - j0))) - (j1 + M * (x1 - j1) - a1) ^ 2) + M * (M - 1) * ((x0 - j0) ^ 2 + (x1 - j1) ^ 2) := by ring
  rw [hC, sub_self, mul_zero] at k3
  linarith

/-- **The homothety argument.**  `J`, `V`, `W`, `X` are on the circle over the places `K`, `L` (used for level ones), below them or (for `V`, `W`) not above; `V` is between `J` and `A`, `W` between `J` and `B`; `A`, `B` are on a higher level.  Then `X`, if it is not `J`, is not on the circle over `A`, `B`: it is strictly inside. -/
theorem sixGoalEndsPairLosses_inside {A B K L J V W X : P} {t u : ℝ} (KL : K 0 < L 0) (lAB : A 1 = B 1) (hJ : J 1 < K 1) (hA : K 1 < A 1) (CJ : OnCirc K L J) (CV : OnCirc K L V) (CW : OnCirc K L W) (CX : OnCirc K L X)
    (V1 : V 1 ≤ K 1) (W1 : W 1 ≤ K 1) (t0 : 0 < t) (eV0 : V 0 = J 0 + t * (A 0 - J 0)) (eV1 : V 1 = J 1 + t * (A 1 - J 1)) (u0 : 0 < u) (eW0 : W 0 = J 0 + u * (B 0 - J 0)) (eW1 : W 1 = J 1 + u * (B 1 - J 1))
    (AJ : A 0 < J 0) (JB : J 0 < B 0) (ne : X ≠ J) : ¬ OnCirc A B X := fun hC => by
  have hab := AJ.trans JB
  rw [onCirc_iff KL] at CJ CV CW CX
  rw [onCirc_iff hab] at hC
  have T0 : 0 < K 1 - J 1 := sub_pos.2 hJ
  have H0 : 0 < A 1 - J 1 := by linarith
  have VJ : V 0 < J 0 := by rw [eV0]; nlinarith
  have JW : J 0 < W 0 := by rw [eW0]; nlinarith
  have KJ : K 0 < J 0 ∧ J 0 < L 0 := by
    have h : 0 < (J 0 - K 0) * (L 0 - J 0) := by rw [← CJ]; exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 hJ.ne)).symm
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  -- the two ends are at least as far out as the picture of `K` and `L`
  have eA : (A 1 - J 1) * (J 0 - K 0) ≤ (J 0 - A 0) * (K 1 - J 1) := by
    have h := sixGoalEndsPairLosses_steep (x := V 0 - K 0) (r := J 0 - K 0) (q := K 1 - V 1) (T := K 1 - J 1) (D := L 0 - K 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e1 : K 1 - J 1 - (K 1 - V 1) = t * (A 1 - J 1) := by rw [eV1]; ring
    have e2 : J 0 - K 0 - (V 0 - K 0) = t * (J 0 - A 0) := by rw [eV0]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left (by linarith) t0
  have eB : (A 1 - J 1) * (L 0 - J 0) ≤ (B 0 - J 0) * (K 1 - J 1) := by
    have h := sixGoalEndsPairLosses_steep (x := L 0 - W 0) (r := L 0 - J 0) (q := K 1 - W 1) (T := K 1 - J 1) (D := L 0 - K 0) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e1 : K 1 - J 1 - (K 1 - W 1) = u * (A 1 - J 1) := by rw [eW1, lAB]; ring
    have e2 : L 0 - J 0 - (L 0 - W 0) = u * (B 0 - J 0) := by rw [eW0]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left (by linarith) u0
  obtain ⟨M, eM⟩ : ∃ M, M = (A 1 - J 1) / (K 1 - J 1) := ⟨_, rfl⟩
  have M1 : 1 < M := by rw [eM, one_lt_div T0]; linarith
  have eH : A 1 - J 1 = M * (K 1 - J 1) := by rw [eM]; field_simp
  rw [eH] at eA eB
  replace eA : M * (J 0 - K 0) ≤ J 0 - A 0 := le_of_mul_le_mul_right (by linarith) T0
  replace eB : M * (L 0 - J 0) ≤ B 0 - J 0 := le_of_mul_le_mul_right (by linarith) T0
  have KX : 0 ≤ X 0 - K 0 ∧ 0 ≤ L 0 - X 0 := by
    have h : 0 ≤ (X 0 - K 0) * (L 0 - X 0) := by rw [← CX]; positivity
    rcases mul_nonneg_iff.1 h with h | ⟨h1, h2⟩
    · exact h
    · exact absurd KL (not_lt.2 (by linarith))
  refine sixGoalEndsPairLosses_strict M1 eH eA eB CJ CX (by linarith [KJ.1]) (by linarith [KJ.2]) KX.1 KX.2 ?_ hC
  by_contra h
  have h0 : (X 0 - J 0) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (X 1 - J 1), not_lt.1 h]) (sq_nonneg _)
  have h1 : (X 1 - J 1) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (X 0 - J 0), not_lt.1 h]) (sq_nonneg _)
  exact ne (P_ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)) (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)))

/-- **Who comes to a rational place of the circle over the ends sees both ends**, for every number of robots and every choice: the robot was on the circle, and all that it saw between the ends was on it. -/
theorem sixGoalEndsPairLosses_sees {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) (hm : step5 χ n m col τ s p j ≠ p j)
    (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j)) (low : step5 χ n m col τ s p j 1 < p a 1) (hR : FiveSingleBlindRat (p a) (p b) (step5 χ n m col τ s p j)) :
    SeesOpaque p j a ∧ SeesOpaque p j b ∧ OnCirc (p a) (p b) (p j) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k) := by
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have jl := fiveQuiet_low H hj
  have K : Kind5 m p col j (step5 χ n m col τ s p j) := kind_step hχ hp hs j
  generalize step5 χ n m col τ s p j = x at *
  obtain ⟨r, hr⟩ := hR
  rcases K with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, -, h3, -⟩ | ⟨k, l, lev, kl, Cj, si, hlow, Cx, x1, -⟩
  · exact absurd h hm
  · rcases h a (Ne.symm ja) with h | ⟨h, -⟩ <;> linarith
  · rcases h b (Ne.symm jb) with h | ⟨h, -⟩ <;> linarith
  · exact absurd (FourRise.ratPt_of hab hO low hr) (h3 a b H.lev.symm hab (Or.inl jl.ne'))
  obtain ⟨Ck, Cl⟩ := circ_ends (q := p) lev
  have see : ∀ i, i ≠ j → OnCirc (p k) (p l) (p i) → SeesOpaque p j i := fun i ij C => long_sees_circ hp Cj si C ij
  have top := fiveQuiet_top H
  have le : ∀ i, i ≠ j → SeesOpaque p j i → p i 1 ≤ p k 1 := fun i ij so => by
    by_cases ik : i = k
    · rw [ik]
    by_cases il : i = l
    · rw [il, lev]
    · exact (hlow i (mem_bod.2 ⟨ik, il, si i ij so⟩)).le
  -- somebody in sight on the way to an end is higher than `j`
  have up : ∀ e, p e 1 = p a 1 → e ≠ j → ∃ v, v ≠ j ∧ SeesOpaque p j v ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ p v 0 = p j 0 + t * (p e 0 - p j 0) ∧ p v 1 = p j 1 + t * (p e 1 - p j 1) := fun e _ ej => by
    by_cases se : SeesOpaque p j e
    · exact ⟨e, ej, se, 1, one_pos, le_rfl, by ring, by ring⟩
    · obtain ⟨v, vj, -, ⟨t, t0, t1, e0, e1⟩, sv⟩ := StageInside.nearest hp se
      exact ⟨v, vj, sv, t, t0, t1.le, e0, e1⟩
  obtain ⟨v, vj, sv, t, t0, -, ev0, ev1⟩ := up a rfl (Ne.symm ja)
  obtain ⟨w, wj, sw, u, u0, -, ew0, ew1⟩ := up b H.lev (Ne.symm jb)
  have vk := le v vj sv
  have wk := le w wj sw
  have jk : p j 1 < p k 1 := by
    have := mul_pos t0 (sub_pos.2 jl)
    linarith
  rcases (top k).lt_or_eq with kt | kt
  · exact absurd hO (sixGoalEndsPairLosses_inside kl H.lev.symm jk kt Cj (si v vj sv) (si w wj sw) Cx vk wk t0 ev0 ev1 u0 ew0 ew1 j0 j1 hm)
  have isEnd : ∀ i, p i 1 = p a 1 → i = a ∨ i = b := fun i h => by
    by_contra hno
    push Not at hno
    exact (fiveQuiet_low H (fiveQuiet_inner.2 hno)).ne h
  have e : k = a ∧ l = b := by
    rcases isEnd k kt with ka | kb <;> rcases isEnd l (lev ▸ kt) with la | lb
    · rw [ka, la] at kl; exact absurd kl (lt_irrefl _)
    · exact ⟨ka, lb⟩
    · rw [kb, la] at kl; linarith
    · rw [kb, lb] at kl; exact absurd kl (lt_irrefl _)
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨see k (Ne.symm ja) Ck, see l (Ne.symm jb) Cl, Cj, fun i _ ij so => si i ij so⟩

end Blind

/-! ## Ends of one colour -/

section Told

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n} {u : ℝ × ℝ}

/-- **With ends of one colour no long move of the chart ends at the height of a heir place.** -/
theorem sixGoalEndsPairLosses_told (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I) (one : col a = col b) (hu : act3 E g = .go u) : u = w i ∨ u.2 < (heirPt E 1).2 := by
  rcases fiveDepartureBound_told H hm hN hB hu with h | h | ⟨hx, l, hl, hli, hlA, -⟩
  · exact Or.inl h
  · exact Or.inr h
  have hS : E.SameEnds := H.sameEnds.2 one
  have hnA : ¬ E.Arc (w i) := fun h => by rw [idx_of_arc h] at hx; exact lt_irrefl _ hx
  have grid : ∀ (e : ℝ) (f : ℕ), 1 ≤ f → f < E.I → (E.grid e f).2 < (heirPt E 1).2 := fun e f h1 h2 => TwoGrid.grid_below_heir hm e 1 h1 h2.le
  rcases H.act_prot hm hN hB hu with h | ⟨-, -, hP⟩
  · exact Or.inl h
  right
  rcases hP with ⟨h, -⟩ | ⟨hi, -, -, e, he, -, h2⟩ | ⟨-, -, -, hA, -⟩ | ⟨-, -, -, hA, -⟩ | ⟨hi, h0, hG, hA, -, -, -, -, -, -, -, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, f, h1, h2, h3, -⟩ | ⟨-, -, -, hn, -, -, -⟩
  · unfold act3 at hu
    split_ifs at hu <;> exact absurd (H.heir_of h) ‹_›
  · rw [h2]
    refine TwoGrid.grid_below_heir hm e 1 (Nat.succ_pos _) (le_trans ?_ hB.le)
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, fun h => lt_irrefl _ h.2⟩)
  · exact absurd hA hnA
  · exact absurd hA hnA
  · have hne : E.arcs.Nonempty := ⟨_, H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩⟩
    have hu' : follow3 E g = .go u := by
      have hA' : ¬ E.Arc E.me := by rw [H.me]; exact hA
      have hG' := H.gridOK.2 hG
      unfold act3 at hu
      split_ifs at hu
      exact hu
    unfold follow3 at hu'
    simp only [H.me] at hu'
    split_ifs at hu' with c1 c2 c3 c4 c5 c6
    · obtain ⟨-, -, -, h⟩ := Nat.find_spec c1
      rcases h with ⟨-, -, h, -⟩ | ⟨h, -⟩
      · omega
      · exact absurd hS h
    · obtain ⟨-, -, -, h⟩ := Nat.find_spec c1
      rcases h with ⟨-, -, h, -⟩ | ⟨h, -⟩
      · omega
      · exact absurd hS h
    · injection hu' with hu'
      obtain ⟨-, -, -, h⟩ := Nat.find_spec c1
      rcases h with ⟨-, h1, h2, -⟩ | ⟨h, -⟩
      · rw [← hu']; exact grid _ _ h1 h2
      · exact absurd hS h
    · injection hu' with hu'
      obtain ⟨o, ho, hv⟩ := Nat.find_spec c5
      have hr := rank_bounds (E := E) (z := o.1) (c := o.2) (arcs_seen ho)
      have hkn := k_lt_n (E := E)
      obtain ⟨b1, b2⟩ := sect_bounds (StageGrid.idx_spec hx).1
      rw [hv] at hr
      obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (t := E.n + Nat.find c5) b1 b2 (by omega) (by omega)
      rw [← add_assoc] at f1 f2
      change 1 ≤ E.markSlot _ _ at f1
      change E.markSlot _ _ < _ at f2
      rw [← hu']; exact grid _ _ f1 f2
  · rw [h3]; exact grid _ _ h1 h2
  · exact absurd hlA (hn l hl)

end Told

section Colour

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b i j : Fin n}

/-- **With ends of one colour nobody goes along the circle to the height of a heir place**; in the frame of the robot. -/
theorem sixGoalEndsPairLosses_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (one : col a = col b) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (hO : OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))) (hh : (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hLo : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By at hO hh ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at hO hh ⊢
  unfold circleRule5By at hO hh ⊢
  rw [ite_eq_left (Or.inl hLo)] at hO hh ⊢
  have nr : ∀ {T : Finset P} {x : P}, q a ∈ T → q b ∈ T → Good T (q i) x → OnCirc (q a) (q b) x → x 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m) → False := fun {T x} h1 h2 h3 h4 h5 => by
    obtain ⟨r, hr⟩ := fiveDepartureBound_ratHeir hm hab h5
    refine FourRise.good_no_ratPt h1 h2 hl hab h3 (FourRise.ratPt_of hab h4 ?_ hr)
    have := mul_pos (radius_pos' hab) (lt_trans (by norm_num) (fiveDepartureBound_sin hm))
    rw [h5]; linarith
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rfl
  | project =>
    rw [h] at hO hh
    exact (nr ha hb (slide_good hab ha hb hz hC hlt) hO hh).elim
  | jump r =>
    rw [h] at hO hh
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
    rw [← hr] at r0 r1 r2
    exact (nr (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (dive_good hm hab ha hb hC hlt r0 r1 r2).1 hO hh).elim
  | go u =>
    rw [h] at hO hh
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
    have hT0 : u = cp (Num q m a b) (q a) (q b) (q i) ∨ Target u := (H.act_prot hm hN0 hB h).imp id fun h => h.1
    rcases hT0 with h' | hT
    · replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨-, -, -, h4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
      have e1 : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm)
      have e2 : (cv q col a b i).alpha = (Num q m a b).alpha := alpha_num hN
      have hu := fiveDepartureBound_heirChart (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm hab hO hh
      rw [h4] at hu
      rcases sixGoalEndsPairLosses_told H hm hN0 hB one h with h' | h'
      · replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
        rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h']; exact bend_back hm _
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · rw [TwoGrid.heir_snd, show (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha from e1, hu] at h'
        exact absurd h' (lt_irrefl _)

/-- **The same in the plane**, for every number of robots and every choice: the ends of the `Pair` have different colours if a robot that sees both ends goes along the circle to the height of a heir place. -/
theorem sixGoalEndsPairLosses_colour (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : FiveQuietFull p a b j (step5 χ n m col τ s p j)) (hj : j ∈ fiveQuietInner a b)
    (hm : step5 χ n m col τ s p j ≠ p j) (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j)) (hh : step5 χ n m col τ s p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)) : col a ≠ col b := fun one => by
  have sa := F.sa
  have sb := F.sb
  have hC := F.circ
  have hall := F.all
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have one' : col a' = col b' := by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [one.symm, one]
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have hrad : radius (fl (s j) p a') (fl (s j) p b') = radius (p a) (p b) := by
    have h : radius (fl (s j) p a') (fl (s j) p b') = radius (p a') (p b') := by
      rw [k0, k0]; unfold radius; simp only [flip_zero']
      rw [← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
    rw [h]; rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    unfold radius; rw [abs_sub_comm]
  have M := sixGoalEndsPairLosses_frame (χ := χ) (col := col) (Fin.pos (col j)) one' hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ?_) k1 ((sv k).1 k2)), low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩) (by rw [← hr, ← hx]; exact (cv _).2 hO) (by
      rw [← hr, ← hx, hrad]; simp only [flip_one']; rw [hh, a1])
  rw [← hr] at M
  exact hm (by rw [e1, M]; exact Program.flip_flip (hs j) _)

end Colour

/-! ## The columns: a heir place is far from the columns of both ends -/

section Columns

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f j : Fin n} {r t T : ℕ}

theorem sixGoalEndsPairLosses_heirSwap (hl : p a 1 = p b 1) (h : SixGoalEndsPairReturnsHeir m p a b j) : SixGoalEndsPairReturnsHeir m p b a j := by
  refine ⟨(fiveEndlessRun_circ_swap hl).1 h.1, ?_⟩
  rw [h.2, hl]; unfold radius; rw [abs_sub_comm]

/-- A place at the height of a heir place is further than a quarter of the distance of the ends from the column of each end.  Real form. -/
theorem sixGoalEndsPairLosses_quarter {W t d S : ℝ} (W0 : 0 < W) (ht : 4 * t ≤ W) (hS : 12 / 13 ≤ S) (hd : d = W / 2 * S) (h : d ^ 2 = t * (W - t)) : False := by
  have h1 : 0 ≤ (W - 4 * t) * (3 * W - 4 * t) := mul_nonneg (by linarith) (by linarith)
  have h2 : W / 2 * (12 / 13) ≤ d := by rw [hd]; exact mul_le_mul_of_nonneg_left hS (by linarith)
  have h3 : (W / 2 * (12 / 13)) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith [mul_pos W0 W0]

/-- **No robot whose column is within a quarter of the distance of the ends of the column of the end `f` is on a heir place**, two colours or more. -/
theorem sixGoalEndsPairLosses_shelf (m2 : 2 ≤ m) (H : Pair o p e f) (hj : 4 * (o * p j 0 - o * p f 0) ≤ o * p e 0 - o * p f 0) (h : SixGoalEndsPairReturnsHeir m p e f j) : False := by
  have key : ∀ {o : ℝ} {e f : Fin n}, o = 1 → Pair o p e f → 4 * (o * p j 0 - o * p f 0) ≤ o * p e 0 - o * p f 0 → SixGoalEndsPairReturnsHeir m p f e j → False := fun {o e f} ho H hj h => by
    subst ho
    have hab : p f 0 < p e 0 := by linarith [H.lt]
    have hC := (onCirc_iff hab).1 h.1
    refine sixGoalEndsPairLosses_quarter (W := p e 0 - p f 0) (t := p j 0 - p f 0) (d := p f 1 - p j 1) (sub_pos.2 hab) (by linarith) (fiveDepartureBound_sinTwo m2).1 ?_ ?_
    · rw [h.2, fiveDepartureBound_radius hab]; ring
    · linear_combination hC
  have key' : ∀ {o : ℝ} {e f : Fin n}, o = -1 → Pair o p e f → 4 * (o * p j 0 - o * p f 0) ≤ o * p e 0 - o * p f 0 → SixGoalEndsPairReturnsHeir m p e f j → False := fun {o e f} ho H hj h => by
    subst ho
    have hab : p e 0 < p f 0 := by linarith [H.lt]
    have hC := (onCirc_iff hab).1 h.1
    refine sixGoalEndsPairLosses_quarter (W := p f 0 - p e 0) (t := p f 0 - p j 0) (d := p e 1 - p j 1) (sub_pos.2 hab) (by linarith) (fiveDepartureBound_sinTwo m2).1 ?_ ?_
    · rw [h.2, fiveDepartureBound_radius hab]; ring
    · linear_combination hC
  rcases H.ho with ho | ho
  · exact key ho H hj (sixGoalEndsPairLosses_heirSwap H.lev.symm h)
  · exact key' ho H hj h

/-- After one round from a `Pair` a robot between the ends is not outside the old columns of the ends. -/
theorem sixGoalEndsPairLosses_columns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (hj : j ∈ fiveQuietInner a b) : c r a 0 ≤ c (r + 1) j 0 ∧ c (r + 1) j 0 ≤ c r b 0 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es]
  rcases fiveDepartureBound_land (m := m) (col := col) (τ := σ r) hχ (hr.inj r) hs H.ho ⟨a, j0⟩ ⟨b, j1⟩ ⟨a, fiveQuiet_low H hj⟩ with h | ⟨x, y, L⟩
  · rw [h]; exact ⟨j0.le, j1.le⟩
  · have h1 := H.he.le x
    have h2 := H.hf.le y
    have h3 := L.xl
    have h4 := L.xr
    constructor <;> linarith

/-- **A robot on a heir place after a way out**: both ends have moved, and it is deeper than three times the old distance of the ends.  For every number of robots, two colours or more. -/
theorem sixGoalEndsPairLosses_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (H : Pair (-1) (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (hj : j ∈ fiveQuietInner a b)
    (h : SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j) : c (r + 1) a ≠ c r a ∧ c (r + 1) b ≠ c r b ∧ 3 * (c r b 0 - c r a 0) < c r a 1 - c (r + 1) j 1 := by
  have hab := fiveQuiet_lt H
  obtain ⟨P, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H nd
  have W := W M
  obtain ⟨c0, c1⟩ := sixGoalEndsPairLosses_columns hχ hr H hj
  have na : c (r + 1) a ≠ c r a := fun ea => by
    rw [ea] at W
    exact sixGoalEndsPairLosses_shelf m2 (Pair.swap P) (by rw [neg_neg, ea]; linarith) (sixGoalEndsPairLosses_heirSwap P.lev.symm h)
  have nb : c (r + 1) b ≠ c r b := fun eb => by
    rw [eb] at W
    exact sixGoalEndsPairLosses_shelf m2 P (by rw [eb]; linarith) h
  refine ⟨na, nb, ?_⟩
  have wa := (fiveBills_end hχ hr H (by linarith)).resolve_left na
  have wb := (fiveBills_end hχ hr (Pair.swap H) (by linarith)).resolve_left nb
  have wa := wa.2.1
  have wb := wb.2.1
  unfold fiveFarWidth at wa wb
  have hS := (fiveDepartureBound_sinTwo m2).1
  have e := h.2
  rw [fiveDepartureBound_radius (fiveQuiet_lt P), l1] at e
  have w7 : 7 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 := by linarith
  have := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ (c (r + 1) b 0 - c (r + 1) a 0) / 2)
  linarith

/-- **The climb to the next `Pair`**, for every number of robots.  In round `x` the robot `f` is alone on top; no end goes in from `x` to `w`, and in `w` the robots `u`, `f` are a `Pair`.  Then `v + 1` is the FIRST round with this `Pair`, and `u` has just climbed to the level of `f`, by which the ends
have come at least three times as far apart.  **In this round nobody is on a heir place**, however deep the robots are; and each other robot is at most a third of the distance of the new ends deep, or `u` did not see it when it climbed, or it moved in this round. -/
theorem sixGoalEndsPairLosses_climb {x w : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (ho : o = 1 ∨ o = -1) (hb0 : Broad (c x)) (low1 : ∀ j, j ≠ f → c x j 1 < c x f 1)
    (xw : x ≤ w) (Pw : Pair o (c w) u f) (nd : ∀ k, x ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) :
    ∃ v, x ≤ v ∧ v + 1 ≤ w ∧ Pair o (c (v + 1)) u f ∧ (∀ k, x ≤ k → k < v + 1 → ¬ Pair o (c k) u f) ∧ (∀ k, x ≤ k → k ≤ v → c (k + 1) f = c k f ∧ Outer (-o) (c k) f ∧ Outer o (c k) u ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) ∧
      3 * (o * c v u 0 - o * c v f 0) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 ∧
      (∀ l, l ≠ u → l ≠ f → 3 * (c (v + 1) f 1 - c (v + 1) l 1) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 ∨ ¬ SeesOpaque (c v) u l ∨ c (v + 1) l ≠ c v l) ∧
      ∀ l, l ≠ u → l ≠ f → ¬ SixGoalEndsPairReturnsHeir m (c (v + 1)) u f l ∧ ¬ SixGoalEndsPairReturnsHeir m (c (v + 1)) f u l := by
  have ho' := fiveInside_neg ho
  have uf := Pw.ne.symm
  have hbr := run_broad hχ hr hb0
  -- the end `f` is alone on top until then
  have hex : ∃ v, x ≤ v ∧ Pair o (c v) u f := ⟨w, xw, Pw⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hmin : ∀ k, x ≤ k → k < Nat.find hex → ¬ Pair o (c k) u f := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  have hle : Nat.find hex ≤ w := Nat.find_min' hex ⟨xw, Pw⟩
  generalize Nat.find hex = v at g1 g2 hmin hle
  have back : ∀ k, x ≤ k → k ≤ v → ∀ g o', (o' = 1 ∨ o' = -1) → Outer o' (c v) g → Outer o' (c k) g := fun k hk hkv g o' h' hg => by
    obtain ⟨x, hx⟩ := exists_outer (hr.inj k) g h'
    have := fiveDepartureCount_outer (T := v) hχ hr (hbr k (by omega)) h' hx (fun i i1 i2 => nd i (by omega) (by omega)) v hkv le_rfl
    rwa [outer_unique hg this]
  have st : ∀ k, x ≤ k → k < v → ∀ j, j ≠ f → c k j 1 < c k f 1 := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => low1
    | succ k h ih =>
      intro h' j jf
      have low := ih (by omega)
      have out := back k h (by omega) f (-o) ho' g2.hf
      have fin := back k h (by omega) u o ho g2.he
      have hb := hbr k (by omega)
      have ef : c (k + 1) f = c k f := by
        obtain ⟨s, hs, es⟩ := hr.step k
        rw [es]; exact fiveDepartureBound_top (hr.inj k) hb ho' out low hs
      have mid : ∀ i, i ≠ f → i ≠ u → c (k + 1) i 1 < c (k + 1) f 1 := fun i jf ju => by
        obtain ⟨s, hs, es⟩ := hr.step k
        obtain ⟨n1, n2⟩ := (kinds ho fin ju).resolve_left fun h => jf (outer_unique h out)
        rw [ef, es]
        rcases fiveInside_step (m := m) (col := col) hχ (hr.inj k) (τ := σ k) hs n1 n2 ⟨f, low i jf⟩ with h | ⟨hL, hR, -⟩
        · rw [h]; exact low i jf
        rcases fiveDepartureBound_land (m := m) (col := col) (τ := σ k) hχ (hr.inj k) hs ho hL hR ⟨f, low i jf⟩ with h | ⟨a, b, L⟩
        · rw [h]; exact low i jf
        refine L.low.trans_le ?_
        by_cases af : a = f
        · rw [af]
        · exact (low a af).le
      by_cases ju : j = u
      swap
      · exact mid j jf ju
      rw [ju]
      have le : c (k + 1) u 1 ≤ c (k + 1) f 1 := by
        rw [ef]
        by_cases hσ : u ∈ σ k
        · obtain ⟨s, hs, es⟩ := hr.step k
          obtain ⟨i, -, -, e1⟩ := (fiveDepartureBound_climb (m := m) (col := col) (χ := χ) (τ := σ k) (hr.inj k) hb ho fin hs hσ ⟨f, low u uf⟩).who
          rw [es, e1]
          by_cases hi : i = f
          · rw [hi]
          · exact (low i hi).le
        · rw [run_rounds_idle hr k u hσ]; exact (low u uf).le
      refine lt_of_le_of_ne le fun e1 => hmin (k + 1) (by omega) h' ?_
      have out' := back (k + 1) (by omega) (by omega) f (-o) ho' g2.hf
      have fin' := back (k + 1) (by omega) (by omega) u o ho g2.he
      refine ⟨ho, fin', out', ?_, e1.symm, fun i iu jf => by rw [e1]; exact mid i jf iu⟩
      rcases fin' f uf.symm with h | ⟨-, h⟩
      · exact h
      · exact absurd h (by rw [e1]; exact lt_irrefl _)
  have hv : x < v := by
    refine lt_of_le_of_ne g1 fun h => ?_
    have := low1 u uf
    rw [h, g2.lev] at this; exact lt_irrefl _ this
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have low := st v (by omega) (by omega)
  have out := back v (by omega) (by omega) f (-o) ho' g2.hf
  have fin := back v (by omega) (by omega) u o ho g2.he
  have hb := hbr v (by omega)
  obtain ⟨s, hs, es⟩ := hr.step v
  have ef : c (v + 1) f = c v f := by rw [es]; exact fiveDepartureBound_top (hr.inj v) hb ho' out low hs
  have hσ : u ∈ σ v := by
    by_contra h
    have := low u uf
    rw [← run_rounds_idle hr v u h, ← ef, g2.lev] at this; exact lt_irrefl _ this
  have C := fiveDepartureBound_climb (m := m) (col := col) (χ := χ) (τ := σ v) (hr.inj v) hb ho fin hs hσ ⟨f, low u uf⟩
  rw [← es] at C
  have hx : c (v + 1) u 1 = c v f 1 := by rw [← g2.lev, ef]
  have sf : SeesOpaque (c v) u f := by
    obtain ⟨i, -, h2, h3⟩ := C.who
    by_cases hi : i = f
    · rwa [hi] at h2
    · exact absurd (h3.symm.trans hx) (low i hi).ne
  have pos : ∀ i, i ≠ f → o * c v f 0 < o * c v i 0 := fun i hi => by
    rcases out i hi with h | ⟨-, h⟩
    · linarith
    · exact absurd h (not_lt.2 (low i hi).le)
  have others : ∀ l, l ≠ u → l ≠ f → 4 * (o * c (v + 1) l 0 - o * c (v + 1) f 0) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 := fun l lu lf => by
    -- the column of `l` is not further out than the old one of `u`
    have col : o * c (v + 1) l 0 ≤ o * c v u 0 := by
      obtain ⟨n1, n2⟩ := (kinds ho fin lu).resolve_left fun h => lf (outer_unique h out)
      rw [es]
      rcases fiveInside_step (m := m) (col := col) hχ (hr.inj v) (τ := σ v) hs n1 n2 ⟨f, low l lf⟩ with h | ⟨hL, hR, -⟩
      · rw [h]; exact fin.le l
      rcases fiveDepartureBound_land (m := m) (col := col) (τ := σ v) hχ (hr.inj v) hs ho hL hR ⟨f, low l lf⟩ with h | ⟨a, b, L⟩
      · rw [h]; exact fin.le l
      · exact L.xr.le.trans (fin.le a)
    -- `u` sees a robot besides `f`
    obtain ⟨g, gf, gu, sg⟩ : ∃ g, g ≠ f ∧ g ≠ u ∧ SeesOpaque (c v) u g := by
      by_cases sl : SeesOpaque (c v) u l
      · exact ⟨l, lf, lu, sl⟩
      obtain ⟨g, gu, -, ⟨t, t0, t1, e0, -⟩, sg⟩ := StageInside.nearest (hr.inj v) sl
      refine ⟨g, fun h => ?_, gu, sg⟩
      have h1 := pos l lf
      have h2 := pos u uf
      rw [h] at e0
      have e2 : o * c v f 0 = (1 - t) * (o * c v u 0) + t * (o * c v l 0) := by rw [e0]; ring
      nlinarith [mul_pos t0 (sub_pos.2 h1), mul_pos (sub_pos.2 t1) (sub_pos.2 h2)]
    have := C.two g f gf gu uf.symm sg sf f u (Or.inr sf) (Or.inl rfl)
    rw [hx] at this
    rw [ef]
    linarith [low u uf]
  have three : 3 * (o * c v u 0 - o * c v f 0) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 := by
    have := C.one f u (Or.inr sf) (Or.inl rfl)
    rw [hx] at this
    rw [ef]
    linarith [low u uf]
  refine ⟨v, by omega, hle, g2, hmin, fun k k1 k2 => ⟨?_, back k k1 (by omega) f (-o) ho' g2.hf, back k k1 (by omega) u o ho g2.he, st k k1 (by omega)⟩, three, fun l lu lf => ?_, fun l lu lf => ?_⟩
  · obtain ⟨s, hs, es⟩ := hr.step k
    rw [es]; exact fiveDepartureBound_top (hr.inj k) (hbr k k1) ho' (back k k1 (by omega) f (-o) ho' g2.hf) (st k k1 (by omega)) hs
  swap
  · have h : ¬ SixGoalEndsPairReturnsHeir m (c (v + 1)) u f l := fun h => sixGoalEndsPairLosses_shelf m2 g2 (others l lu lf) h
    exact ⟨h, fun h' => h (sixGoalEndsPairLosses_heirSwap g2.lev h')⟩
  by_cases sl : SeesOpaque (c v) u l
  swap
  · exact Or.inr (Or.inl sl)
  by_cases ml : c (v + 1) l = c v l
  swap
  · exact Or.inr (Or.inr ml)
  left
  have := C.two l f lf lu uf.symm sl sf f l (Or.inr sf) (Or.inr sl)
  rw [hx] at this
  rw [ml, ef]
  linarith [pos u uf]

/-- An end goes in only if there are two colours or more. -/
theorem sixGoalEndsPairLosses_colours (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) : 2 ≤ m := by
  obtain ⟨s', hs', es'⟩ := hr.step r
  rw [es'] at he
  exact fiveDepartureBound_colours (hr.inj r) H hs' he

/-- After a way in of one end the other end is alone on top, and the climb of `sixGoalEndsPairLosses_climb` begins. -/
theorem sixGoalEndsPairLosses_oneIn (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∃ u w, FiveAfterBothNext o (c r) e f u ∧ r + 1 ≤ w ∧ Pair o (c w) u f ∧ (∀ k, r + 1 ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) ∧ (∀ j, j ≠ f → c (r + 1) j 1 < c (r + 1) f 1) ∧ c (r + 1) f 1 = c r f 1 := by
  obtain ⟨u, w, U, h1, Pw, nd, hT⟩ := fiveDepartureCount_one hχ hr H he hf
  obtain ⟨g1, g2⟩ := fiveDepartures_one hχ hr H he hf
  exact ⟨u, w, U, h1, Pw, nd, g2, g1⟩

/-- **After a way in of BOTH ends** the two new ends are a `Pair` at once, or one of them is alone on top and the climb of `sixGoalEndsPairLosses_climb` begins. -/
theorem sixGoalEndsPairLosses_bothIn (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c r f 0 < o * c (r + 1) f 0) :
    (∃ g h, Pair o (c (r + 1)) g h) ∨ ∃ o' g h w, (o' = 1 ∨ o' = -1) ∧ r + 1 ≤ w ∧ Pair o' (c w) g h ∧ (∀ k, r + 1 ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) ∧ (∀ j, j ≠ h → c (r + 1) j 1 < c (r + 1) h 1) ∧
      c (r + 1) h 1 < c r e 1 := by
  obtain ⟨A, B, δ, A0, B0, δ0, hS⟩ := fiveAfterBoth_some H
  obtain ⟨v, o', g, h, h1, K, -⟩ := fiveAfterBoth_comes hχ hr H he hf A0 B0 δ0 hS
  have hoo : o' = o ∨ o' = -o := h1.imp And.left And.left
  rcases K.late.eq_or_lt with hv | hv
  · left
    have P := K.pair
    rw [← hv] at P
    rcases hoo with rfl | rfl
    · exact ⟨g, h, P⟩
    · have := Pair.swap P
      rw [neg_neg] at this
      exact ⟨h, g, this⟩
  right
  obtain ⟨-, -, k3⟩ := K.alone (r + 1) le_rfl hv
  exact ⟨o', g, h, v, K.pair.ho, hv.le, K.pair, K.quiet, k3, fiveInside_both hχ hr H he hf h⟩

end Columns

/-! ## How deep the robots are, up to a constant -/

section Depth

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o K : ℝ} {a b e f j : Fin n} {r T : ℕ}

/-- **The state of the depths with a constant `K`**: `SixGoalEndsPairReturnsDepth` with `K` added to both bounds.  The constant stays the same while the ends come further and further apart. -/
structure SixGoalEndsPairLossesDepth (K : ℝ) (p : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  all : ∀ j ∈ fiveQuietInner a b, p a 1 - p j 1 ≤ 7 / 6 * (p b 0 - p a 0) + K
  top : ∀ k ∈ fiveQuietInner a b, ∀ l ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, k ≠ l → p k 1 = p l 1 → p z 1 < p k 1 → p a 1 - p k 1 ≤ 2 / 3 * (p b 0 - p a 0) + K

/-- Every `Pair` has it for some constant. -/
theorem sixGoalEndsPairLosses_some (H : Pair (-1) p a b) : ∃ K, 0 ≤ K ∧ SixGoalEndsPairLossesDepth K p a b := by
  have hab := fiveQuiet_lt H
  have pos : ∀ j, 0 ≤ p a 1 - p j 1 := fun j => sub_nonneg.2 (fiveQuiet_top H j)
  have le : ∀ j, p a 1 - p j 1 ≤ ∑ i, (p a 1 - p i 1) := fun j => Finset.single_le_sum (f := fun i => p a 1 - p i 1) (fun i _ => pos i) (Finset.mem_univ j)
  exact ⟨∑ i, (p a 1 - p i 1), Finset.sum_nonneg fun i _ => pos i, H, fun j _ => by linarith [le j], fun k _ _ _ _ _ _ _ _ => by linarith [le k]⟩

/-- The state of #8059 is the case `K = 0`. -/
theorem sixGoalEndsPairLosses_ofDepth (D : SixGoalEndsPairReturnsDepth p a b) : SixGoalEndsPairLossesDepth 0 p a b :=
  ⟨D.pair, fun j hj => by linarith [D.all j hj], fun k hk l hl z hz h1 h2 h3 => by linarith [D.top k hk l hl z hz h1 h2 h3]⟩

/-- How deep a robot between the ends is after one round, measured by the old ends, whatever the ends do in it. -/
theorem SixGoalEndsPairLossesDepth.fall (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b) (hj : j ∈ fiveQuietInner a b) :
    c r a 1 - c (r + 1) j 1 ≤ 7 / 6 * (c r b 0 - c r a 0) + K := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  rcases sixGoalEndsPairReturns_mover hχ hr four H hj with h | h | ⟨k, hk, l, hl, kl, lev, low, h | ⟨v, hv, h⟩⟩
  · rw [h]; exact D.all j hj
  · linarith
  · have k1 := D.top k hk l hl j hj (fun h => by rw [h] at kl; exact lt_irrefl _ kl) lev low
    have k2 := sixGoalEndsPairReturns_disc kl h
    have k3 := (fiveQuiet_strict H hk).1
    have k4 := (fiveQuiet_strict H hl).2
    linarith
  · linarith [D.all v hv]

/-- **The state lasts as long as no end goes in**, with the same constant. -/
theorem SixGoalEndsPairLossesDepth.next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) :
    SixGoalEndsPairLossesDepth K (c (r + 1)) a b := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  obtain ⟨H', h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H nd
  have M := fun j (hj : j ∈ fiveQuietInner a b) => sixGoalEndsPairReturns_mover hχ hr four H hj
  refine ⟨H', fun j hj => by rw [l1]; linarith [D.fall hχ hr four K0 hj], fun k hk l hl z hz kl lev low => ?_⟩
  rw [l1]
  by_contra deep
  push Not at deep
  -- the three robots `k`, `l`, `z` are deep after the round
  have tri : ∀ x ∈ ({k, l, z} : Finset (Fin n)), x ∈ fiveQuietInner a b ∧ 2 / 3 * (c r b 0 - c r a 0) + K < c r a 1 - c (r + 1) x 1 := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hk, by linarith⟩
    · exact ⟨hl, by linarith⟩
    · exact ⟨hz, by linarith⟩
  have kz : k ≠ z := fun h => by rw [h] at low; exact lt_irrefl _ low
  have lz : l ≠ z := fun h => by rw [lev, h] at low; exact lt_irrefl _ low
  by_cases hne : (({k, l, z} : Finset (Fin n)).filter fun x => c (r + 1) x ≠ c r x).Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x => c r x 1) hne
    obtain ⟨x3, xm⟩ := Finset.mem_filter.1 hx
    obtain ⟨xi, xd⟩ := tri x x3
    rcases M x xi with h | h | ⟨k', hk', l', hl', kl', lev', low', -⟩
    · exact xm h
    · linarith
    have ne' : k' ≠ l' := fun h => by rw [h] at kl'; exact lt_irrefl _ kl'
    have t1 := D.top k' hk' l' hl' x xi ne' lev' low'
    -- an upper robot of the round before is none of the three
    have out : ∀ y, c r y 1 = c r k' 1 → y ∉ ({k, l, z} : Finset (Fin n)) := fun y y1 y3 => by
      by_cases ym : c (r + 1) y = c r y
      · have := (tri y y3).2
        rw [ym, y1] at this; linarith
      · exact absurd (hmax y (Finset.mem_filter.2 ⟨y3, ym⟩)) (not_le.2 (by rw [y1]; exact low'))
    have sub : insert k' (insert l' ({k, l, z} : Finset (Fin n))) ⊆ fiveQuietInner a b := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hk'
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hl'
      · exact (tri y hy).1
    have card := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_insert.1 h).elim ne' (out k' rfl)), Finset.card_insert_of_notMem (out l' lev'.symm), Finset.card_eq_three.2 ⟨k, l, z, kl, kz, lz, rfl⟩] at card
    omega
  · have rest : ∀ x ∈ ({k, l, z} : Finset (Fin n)), c (r + 1) x = c r x := fun x hx => by
      by_contra h
      exact hne ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
    have ek := rest k (by simp)
    have el := rest l (by simp)
    have ez := rest z (by simp)
    rw [ek, el] at lev
    rw [ek, ez] at low
    rw [ek] at deep
    linarith [D.top k hk l hl z hz kl lev low]

/-- The state in all rounds up to the next way in; the ends do not come closer. -/
theorem SixGoalEndsPairLossesDepth.run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b)
    (nd : ∀ k, r ≤ k → k < T → ¬ Departure (c k) (c (k + 1))) : ∀ k, r ≤ k → k ≤ T → SixGoalEndsPairLossesDepth K (c k) a b ∧ c r b 0 - c r a 0 ≤ c k b 0 - c k a 0 := fun k h => by
  induction k, h using Nat.le_induction with
  | base => exact fun _ => ⟨D, le_rfl⟩
  | succ k h ih =>
    intro h'
    obtain ⟨D', W⟩ := ih (by omega)
    obtain ⟨-, h1, h2, -⟩ := sixGoalEndsEpochs_ends hχ hr D'.pair (nd k h (by omega))
    exact ⟨D'.next hχ hr four K0 (nd k h (by omega)), by linarith⟩

/-- How deep every robot is after one round, the ends too, measured from the old level, whatever the ends do in it. -/
theorem SixGoalEndsPairLossesDepth.fallAll (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b) (j : Fin n) :
    c r a 1 - c (r + 1) j 1 ≤ 7 / 6 * (c r b 0 - c r a 0) + K := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  -- an end that goes in lands on the circle
  have key : ∀ {o : ℝ} {e f : Fin n}, Pair o (c r) e f → o * c r e 0 - o * c r f 0 = c r b 0 - c r a 0 → c r e 1 = c r a 1 → c r a 1 - c (r + 1) e 1 ≤ 7 / 6 * (c r b 0 - c r a 0) + K := fun {o e f} P w l => by
    by_cases h : o * c r e 0 ≤ o * c (r + 1) e 0
    · rcases fiveBills_end hχ hr P h with h | ⟨h, -⟩ <;> rw [h] <;> linarith
    · push Not at h
      obtain ⟨s, hs, es⟩ := hr.step r
      rw [es] at h ⊢
      obtain ⟨-, h2, h3⟩ := fiveInside_lands (hr.inj r) P hs h
      rw [← l]
      nlinarith [sq_nonneg ((o * c r e 0 - o * step5 χ n m col (σ r) s (c r) e 0) - (o * step5 χ n m col (σ r) s (c r) e 0 - o * c r f 0))]
  by_cases ja : j = a
  · rw [ja]; exact key H (by ring) rfl
  by_cases jb : j = b
  · rw [jb]; exact key (Pair.swap H) (by ring) H.lev
  · exact D.fall hχ hr four K0 (fiveQuiet_inner.2 ⟨ja, jb⟩)

end Depth

/-! ## How deep the robots get while a new end climbs, six robots -/

section Climb

variable {m : ℕ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o K L w w' t : ℝ} {a b e f j u : Fin 6} {r x v : ℕ}

/-- **The depths in the climb**, measured from the level `L` of the other end; `w` is the distance of the columns of the two ends, `K` a constant.  Of four robots one is at most `2 / 3 w + K` deep, of three one is at most `4 / 3 w + K` deep, and all are at most `2 w + K` deep. -/
structure SixGoalEndsPairLossesClimb (K w L : ℝ) (p : Config 6) : Prop where
  top : ∃ h, p h 1 = L
  three : ∀ X : Finset (Fin 6), X.card = 4 → ∃ x ∈ X, L - p x 1 ≤ 2 / 3 * w + K
  two : ∀ X : Finset (Fin 6), X.card = 3 → ∃ x ∈ X, L - p x 1 ≤ 4 / 3 * w + K
  all : ∀ j, L - p j 1 ≤ 2 * w + K

theorem SixGoalEndsPairLossesClimb.mono (S : SixGoalEndsPairLossesClimb K w L p) (h : w ≤ w') : SixGoalEndsPairLossesClimb K w' L p := by
  refine ⟨S.top, fun X hX => ?_, fun X hX => ?_, fun j => by linarith [S.all j]⟩
  · obtain ⟨x, h1, h2⟩ := S.three X hX; exact ⟨x, h1, by linarith⟩
  · obtain ⟨x, h1, h2⟩ := S.two X hX; exact ⟨x, h1, by linarith⟩

/-- What the robot `j` does in a round of the climb: it does not go down, or it was below two level robots on its two sides, or level with them, and lands at most `2 / 3 w` below them. -/
def SixGoalEndsPairLossesFalls (o w : ℝ) (p q : Config 6) (j : Fin 6) : Prop :=
  p j 1 ≤ q j 1 ∨ ∃ a b, p a 1 = p b 1 ∧ o * p b 0 < o * p j 0 ∧ o * p j 0 < o * p a 0 ∧ p j 1 ≤ p a 1 ∧ p a 1 - q j 1 ≤ 2 / 3 * w

/-- **Robots that are deep after a round** (deeper than `t`): all were so before it; or two level robots, none of them, were deeper than `t - 2 / 3 w`, and so were they. -/
theorem sixGoalEndsPairLosses_dig {X : Finset (Fin 6)} (w0 : 0 ≤ w) (F : ∀ j, SixGoalEndsPairLossesFalls o w p q j) (ht : ∀ x ∈ X, t < L - q x 1) :
    (∀ x ∈ X, t < L - p x 1) ∨ ∃ P Q, P ≠ Q ∧ P ∉ X ∧ Q ∉ X ∧ p P 1 = p Q 1 ∧ t - 2 / 3 * w < L - p P 1 ∧ ∀ x ∈ X, t - 2 / 3 * w < L - p x 1 := by
  have up : ∀ x ∈ X, p x 1 ≤ q x 1 → t < L - p x 1 := fun x hx h => by linarith [ht x hx]
  by_cases hne : (X.filter fun x => q x 1 < p x 1).Nonempty
  swap
  · exact Or.inl fun x hx => up x hx (not_lt.1 fun h => hne ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩)
  -- the highest one that goes down
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (fun x => p x 1) hne
  have down : ∀ x ∈ X, q x 1 < p x 1 → p x 1 ≤ p y 1 := fun x hx h => hmax x (Finset.mem_filter.2 ⟨hx, h⟩)
  by_cases hz : ∃ z ∈ X, p z 1 ≤ q z 1 ∧ p y 1 ≤ p z 1
  · obtain ⟨z, zX, z1, z2⟩ := hz
    refine Or.inl fun x hx => ?_
    rcases le_or_gt (p x 1) (q x 1) with h | h
    · exact up x hx h
    · linarith [down x hx h, up z zX z1]
  push Not at hz
  right
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin 6), Y = X.filter fun x => q x 1 < p x 1 ∧ p x 1 = p y 1 := ⟨_, rfl⟩
  have memY : ∀ x, x ∈ Y ↔ x ∈ X ∧ q x 1 < p x 1 ∧ p x 1 = p y 1 := fun x => by rw [hY, Finset.mem_filter]
  have isY : ∀ x ∈ X, p y 1 ≤ p x 1 → x ∈ Y := fun x hx h => by
    have h1 : q x 1 < p x 1 := by
      by_contra h'
      exact absurd h (not_le.2 (hz x hx (not_lt.1 h')))
    exact (memY x).2 ⟨hx, h1, le_antisymm (down x hx h1) h⟩
  have yY : y ∈ Y := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact (memY y).2 ⟨h1, h2, rfl⟩
  have land : ∀ x ∈ Y, ∃ a b, p a 1 = p b 1 ∧ o * p b 0 < o * p x 0 ∧ o * p x 0 < o * p a 0 ∧ p y 1 ≤ p a 1 ∧ t - 2 / 3 * w < L - p a 1 := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (memY x).1 hx
    obtain ⟨a, b, l, l1, l2, l3, l4⟩ := (F x).resolve_left (not_le.2 h2)
    exact ⟨a, b, l, l1, l2, h3 ▸ l3, by linarith [ht x h1]⟩
  have low : ∀ P, p y 1 ≤ p P 1 → t - 2 / 3 * w < L - p P 1 → ∀ x ∈ X, t - 2 / 3 * w < L - p x 1 := fun P h1 h2 x hx => by
    rcases le_or_gt (p x 1) (q x 1) with h | h
    · linarith [up x hx h]
    · linarith [down x hx h]
  obtain ⟨x1, hx1, hmin1⟩ := Finset.exists_min_image Y (fun x => o * p x 0) ⟨y, yY⟩
  obtain ⟨x2, hx2, hmax2⟩ := Finset.exists_max_image Y (fun x => o * p x 0) ⟨y, yY⟩
  obtain ⟨a1, b1, lev1, l1, l1', up1, d1⟩ := land x1 hx1
  obtain ⟨a2, b2, lev2, l2, l2', up2, d2⟩ := land x2 hx2
  have b1X : b1 ∉ X := fun h => by linarith [hmin1 b1 (isY b1 h (by rw [← lev1]; exact up1))]
  have a2X : a2 ∉ X := fun h => by linarith [hmax2 a2 (isY a2 h up2)]
  have ne : ∀ a b, o * p b 0 < o * p a 0 → a ≠ b := fun a b h h' => by rw [h'] at h; exact lt_irrefl _ h
  by_cases a1X : a1 ∈ X
  swap
  · exact ⟨a1, b1, ne _ _ (l1.trans l1'), a1X, b1X, lev1, d1, low a1 up1 d1⟩
  by_cases b2X : b2 ∈ X
  swap
  · exact ⟨a2, b2, ne _ _ (l2.trans l2'), a2X, b2X, lev2, d2, low a2 up2 d2⟩
  have e1 := ((memY a1).1 (isY a1 a1X up1)).2.2
  have e2 := ((memY b2).1 (isY b2 b2X (by rw [← lev2]; exact up2))).2.2
  have h12 := hmin1 x2 hx2
  exact ⟨a2, b1, ne _ _ (by linarith), a2X, b1X, by rw [lev2, e2, ← lev1, e1], d2, low a2 up2 d2⟩

/-- **The depths stay as they are in a round of the climb**; the highest level stays taken. -/
theorem SixGoalEndsPairLossesClimb.next (K0 : 0 ≤ K) (w0 : 0 ≤ w) (S : SixGoalEndsPairLossesClimb K w L p) (hq : ∃ h, q h 1 = L) (F : ∀ j, SixGoalEndsPairLossesFalls o w p q j) : SixGoalEndsPairLossesClimb K w L q := by
  refine ⟨hq, fun X hX => ?_, fun X hX => ?_, fun j => ?_⟩
  · by_contra hno
    push Not at hno
    rcases sixGoalEndsPairLosses_dig w0 F hno with h | ⟨P, Q, PQ, PX, QX, lev, d, h⟩
    · obtain ⟨x, h1, h2⟩ := S.three X hX
      linarith [h x h1]
    obtain ⟨g, hg⟩ := S.top
    have gX : g ∉ X := fun h' => by linarith [h g h']
    have gP : g ≠ P := fun h' => by rw [← h'] at d; linarith
    have gQ : g ≠ Q := fun h' => by rw [lev, ← h'] at d; linarith
    have card := Finset.card_le_univ (insert g (insert P (insert Q X)))
    rw [Finset.card_insert_of_notMem (by simp [gP, gQ, gX]), Finset.card_insert_of_notMem (by simp [PQ, PX]), Finset.card_insert_of_notMem QX, hX, Fintype.card_fin] at card
    omega
  · by_contra hno
    push Not at hno
    rcases sixGoalEndsPairLosses_dig w0 F hno with h | ⟨P, Q, PQ, PX, QX, lev, d, h⟩
    · obtain ⟨x, h1, h2⟩ := S.two X hX
      linarith [h x h1]
    obtain ⟨y, yX⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨Z, ZX, hZ⟩ := Finset.exists_subset_card_eq (show 2 ≤ X.card by omega)
    obtain ⟨x, hx, h2⟩ := S.three (insert P (insert Q Z)) (by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨PQ, fun h => PX (ZX h)⟩), Finset.card_insert_of_notMem fun h => QX (ZX h), hZ])
    rcases Finset.mem_insert.1 hx with rfl | hx
    · linarith
    rcases Finset.mem_insert.1 hx with rfl | hx
    · linarith
    · linarith [h x (ZX hx)]
  · rcases F j with h | ⟨a, b, lev, l1, l2, l3, l4⟩
    · linarith [S.all j]
    by_contra deep
    push Not at deep
    have aj : a ≠ j := fun h => by rw [h] at l2; exact lt_irrefl _ l2
    have bj : b ≠ j := fun h => by rw [h] at l1; exact lt_irrefl _ l1
    have ab : a ≠ b := fun h => by rw [h] at l2; linarith
    obtain ⟨x, hx, h2⟩ := S.two {a, b, j} (Finset.card_eq_three.2 ⟨a, b, j, ab, aj, bj, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith

/-- What the robots do in a round of the climb of `u`, with `f` alone on top. -/
theorem sixGoalEndsPairLosses_falls (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hb : Broad (c r)) (Of : Outer (-o) (c r) f) (Ou : Outer o (c r) u) (low : ∀ j, j ≠ f → c r j 1 < c r f 1) (uf : u ≠ f) (ef : c (r + 1) f = c r f) :
    (∀ j, SixGoalEndsPairLossesFalls o (o * c r u 0 - o * c r f 0) (c r) (c (r + 1)) j) ∧ o * c r u 0 ≤ o * c (r + 1) u 0 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hu : c r u 1 ≤ c (r + 1) u 1 ∧ o * c r u 0 ≤ o * c (r + 1) u 0 := by
    by_cases hσ : u ∈ σ r
    · have C := fiveDepartureBound_climb (m := m) (col := col) (χ := χ) (τ := σ r) (hr.inj r) hb ho Ou hs hσ ⟨f, low u uf⟩
      rw [← es] at C
      have := C.one u u (Or.inl rfl) (Or.inl rfl)
      exact ⟨C.up.le, by linarith [C.up]⟩
    · rw [run_rounds_idle hr r u hσ]; exact ⟨le_rfl, le_rfl⟩
  refine ⟨fun j => ?_, hu.2⟩
  by_cases jf : j = f
  · rw [jf]; exact Or.inl (by rw [ef])
  by_cases ju : j = u
  · rw [ju]; exact Or.inl hu.1
  obtain ⟨n1, n2⟩ := (kinds ho Ou ju).resolve_left fun h => jf (outer_unique h Of)
  unfold SixGoalEndsPairLossesFalls
  rw [es]
  rcases fiveInside_step (m := m) (col := col) hχ (hr.inj r) (τ := σ r) hs n1 n2 ⟨f, low j jf⟩ with h | ⟨hL, hR, -⟩
  · exact Or.inl (by rw [h])
  rcases fiveDepartureBound_land (m := m) (col := col) (τ := σ r) hχ (hr.inj r) hs ho hL hR ⟨f, low j jf⟩ with h | ⟨a, b, L⟩
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨a, b, L.lev, L.left, L.right, L.up, by linarith [L.drop, Ou.le a, Of.le b]⟩

/-- **How deep the robots are in the first round of the next `Pair`**: with `K` the greatest depth in round `x`, where the climb begins, all are at most `2 / 3` of the distance of the new ends `+ K` deep. -/
theorem sixGoalEndsPairLosses_climbDepth (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (uf : u ≠ f) (hb0 : Broad (c x)) (K0 : 0 ≤ K) (hK : ∀ j, c x f 1 - c x j 1 ≤ K) (xv : x ≤ v)
    (st : ∀ k, x ≤ k → k ≤ v → c (k + 1) f = c k f ∧ Outer (-o) (c k) f ∧ Outer o (c k) u ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) (wide : 3 * (o * c v u 0 - o * c v f 0) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0) :
    ∀ j, c (v + 1) f 1 - c (v + 1) j 1 ≤ 2 / 3 * (o * c (v + 1) u 0 - o * c (v + 1) f 0) + K := by
  have pos : ∀ k, x ≤ k → k ≤ v → 0 ≤ o * c k u 0 - o * c k f 0 := fun k k1 k2 => by linarith [(st k k1 k2).2.2.1.le f]
  have one : ∀ k, x ≤ k → k ≤ v → SixGoalEndsPairLossesClimb K (o * c k u 0 - o * c k f 0) (c k f 1) (c k) → SixGoalEndsPairLossesClimb K (o * c k u 0 - o * c k f 0) (c (k + 1) f 1) (c (k + 1)) := fun k k1 k2 S => by
    obtain ⟨ef, Of, Ou, low⟩ := st k k1 k2
    rw [ef]
    exact S.next K0 (pos k k1 k2) ⟨f, by rw [ef]⟩ (sixGoalEndsPairLosses_falls hχ hr ho (run_broad hχ hr hb0 k k1) Of Ou low uf ef).1
  have all : ∀ k, x ≤ k → k ≤ v → SixGoalEndsPairLossesClimb K (o * c k u 0 - o * c k f 0) (c k f 1) (c k) := fun k h => by
    induction k, h using Nat.le_induction with
    | base =>
      intro h
      have := pos x le_rfl h
      refine ⟨⟨f, rfl⟩, fun X hX => ?_, fun X hX => ?_, fun j => by linarith [hK j]⟩
      · obtain ⟨y, hy⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
        exact ⟨y, hy, by linarith [hK y]⟩
      · obtain ⟨y, hy⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
        exact ⟨y, hy, by linarith [hK y]⟩
    | succ k h ih =>
      intro h'
      obtain ⟨ef, Of, Ou, low⟩ := st k h (by omega)
      refine (one k h (by omega) (ih (by omega))).mono ?_
      have := (sixGoalEndsPairLosses_falls hχ hr ho (run_broad hχ hr hb0 k h) Of Ou low uf ef).2
      rw [ef]; linarith
  intro j
  linarith [(one v xv le_rfl (all v xv le_rfl)).all j]

end Climb

/-! ## The next `Pair` -/

section Next

variable {m : ℕ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o K : ℝ} {a b f u : Fin 6} {r w : ℕ}

/-- Both ends of a `Pair` go in in one round. -/
def SixGoalEndsPairLossesBothIn (p q : Config 6) : Prop := ∃ o e f, Pair o p e f ∧ o * q e 0 < o * p e 0 ∧ o * p f 0 < o * q f 0

/-- The climb, put together, with the left end first. -/
theorem sixGoalEndsPairLosses_climbed {x : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (ho : o = 1 ∨ o = -1) (hb0 : Broad (c x)) (low1 : ∀ j, j ≠ f → c x j 1 < c x f 1) (K0 : 0 ≤ K) (hK : ∀ j, c x f 1 - c x j 1 ≤ K) (xw : x ≤ w) (Pw : Pair o (c w) u f)
    (nd : ∀ k, x ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) :
    ∃ v a b, x ≤ v ∧ v ≤ w ∧ Pair (-1) (c v) a b ∧ (∀ j ∈ fiveQuietInner a b, c v a 1 - c v j 1 ≤ 2 / 3 * (c v b 0 - c v a 0) + K) ∧ ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j := by
  obtain ⟨v, h1, h2, P, -, st, wide, -, hh⟩ := sixGoalEndsPairLosses_climb hχ hr m2 ho hb0 low1 xw Pw nd
  have D := sixGoalEndsPairLosses_climbDepth hχ hr ho Pw.ne.symm hb0 K0 hK h1 st wide
  rcases ho with rfl | rfl
  · refine ⟨v + 1, f, u, by omega, h2, Pair.swap P, fun j _ => by linarith [D j], fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := fiveQuiet_inner.1 hj
    exact (hh j h4 h3).2
  · refine ⟨v + 1, u, f, by omega, h2, P, fun j _ => by rw [← P.lev]; linarith [D j], fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := fiveQuiet_inner.1 hj
    exact (hh j h3 h4).1

/-- **The next `Pair` after a way in, of one end or of both**, six robots.  With the depths before the way in bounded by `SixGoalEndsPairLossesDepth K` and `W` the distance of the old ends: a `Pair` comes, no end going in before it, the depths in it are bounded by `SixGoalEndsPairLossesDepth (7 / 6 W + K)`; and **nobody is on a heir
place in it**, or both ends went in and it is there at once, in round `r + 1`. -/
theorem sixGoalEndsPairLosses_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b) (hd : Departure (c r) (c (r + 1))) :
    ∃ v a' b', r + 1 ≤ v ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ SixGoalEndsPairLossesDepth (7 / 6 * (c r b 0 - c r a 0) + K) (c v) a' b' ∧
      ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  have four := (sixGoalEndsNever_card H.ne.symm).le
  have fall := D.fallAll hχ hr four K0
  have hb := run_broad hχ hr (fiveInside_broad H) (r + 1) (Nat.le_succ r)
  have K1 : 0 ≤ 7 / 6 * (c r b 0 - c r a 0) + K := by linarith
  have fin : ∀ {o : ℝ} {u f : Fin 6} {w : ℕ}, 2 ≤ m → (o = 1 ∨ o = -1) → (∀ j, j ≠ f → c (r + 1) j 1 < c (r + 1) f 1) → c (r + 1) f 1 ≤ c r a 1 → r + 1 ≤ w → Pair o (c w) u f → (∀ k, r + 1 ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) →
      ∃ v a' b', r + 1 ≤ v ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ SixGoalEndsPairLossesDepth (7 / 6 * (c r b 0 - c r a 0) + K) (c v) a' b' ∧
        ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := fun {o u f w} m2 ho low le h1 P nd => by
    obtain ⟨v, a', b', h2, h3, P', d, nh⟩ := sixGoalEndsPairLosses_climbed hχ hr m2 ho hb low K1 (fun j => by linarith [fall j]) h1 P nd
    have := fiveQuiet_lt P'
    exact ⟨v, a', b', h2, fun k k1 k2 => nd k k1 (by omega), ⟨P', fun j hj => by linarith [d j hj], fun k hk _ _ _ _ _ _ _ => d k hk⟩, Or.inl nh⟩
  rcases fiveDepartures_round hχ hr H hd with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨u, w, -, h3, P, nd, low, le⟩ := sixGoalEndsPairLosses_oneIn hχ hr H h1 h2
    exact fin (sixGoalEndsPairLosses_colours hr H h1) H.ho low (by rw [le, H.lev]) h3 P nd
  · have h1' : -(-1 : ℝ) * c (r + 1) b 0 < -(-1 : ℝ) * c r b 0 := by linarith
    obtain ⟨u, w, -, h3, P, nd, low, le⟩ := sixGoalEndsPairLosses_oneIn hχ hr (Pair.swap H) h1' (by linarith)
    exact fin (sixGoalEndsPairLosses_colours hr (Pair.swap H) h1') (Pair.swap H).ho low le.le h3 P nd
  · have both : SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) := ⟨-1, a, b, H, h1, h2⟩
    rcases sixGoalEndsPairLosses_bothIn hχ hr H h1 h2 with ⟨g, h, P⟩ | ⟨o', g, h, w, ho, h3, P, nd, low, le⟩
    · obtain ⟨a', b', P'⟩ := FiveDepartureCount.fiveDepartureCount_left P
      have := fiveQuiet_lt P'
      have := fiveInside_both hχ hr H h1 h2 a'
      exact ⟨r + 1, a', b', le_rfl, fun k k1 k2 => by omega, ⟨P', fun j _ => by linarith [fall j], fun k _ _ _ _ _ _ _ _ => by linarith [fall k]⟩, Or.inr ⟨rfl, both⟩⟩
    · exact fin (sixGoalEndsPairLosses_colours hr H h1) ho low le.le h3 P nd

end Next

/-! ## What comes before a loss -/

section Before

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {K : ℝ} {a b j : Fin n} {r t v : ℕ}

/-- **The state before a robot comes to a heir place while the ends rest**, a condition on ONE configuration: **the ends have different colours**, a robot `y` is on a sharp place of the circle, sees both ends and nobody off the circle, another sharp place in its sight is taken, and a robot `w` of the circle hides from it a robot `z`
outside the disc. -/
def SixGoalEndsPairLossesLong (m : ℕ) (col : Fin n → Fin m) (p : Config n) (a b : Fin n) : Prop := col a ≠ col b ∧ ∃ y ∈ fiveQuietInner a b,
  SeesOpaque p y a ∧ SeesOpaque p y b ∧ FiveDepartureBoundSharp m (p a) (p b) (p y) ∧ (∀ k ∈ fiveQuietInner a b, k ≠ y → SeesOpaque p y k → OnCirc (p a) (p b) (p k)) ∧
    (∃ l ∈ fiveQuietInner a b, l ≠ y ∧ SeesOpaque p y l ∧ FiveDepartureBoundSharp m (p a) (p b) (p l)) ∧
    ∃ w ∈ fiveQuietInner a b, ∃ z ∈ fiveQuietInner a b, w ≠ y ∧ z ≠ y ∧ w ≠ z ∧ OnCirc (p a) (p b) (p w) ∧ ¬ InDisc (p a) (p b) (p z) ∧ StageInside.Between p y w z

/-- A robot between the ends is deeper than twice their distance. -/
def SixGoalEndsPairLossesDeep (p : Config n) (a b : Fin n) : Prop := ∃ j ∈ fiveQuietInner a b, 2 * (p b 0 - p a 0) < p a 1 - p j 1

/-- `SixGoalEndsPairLossesLong` is in the old residual `SixGoalEndsPairReturnsLeft`. -/
theorem SixGoalEndsPairLossesLong.left (h : SixGoalEndsPairLossesLong m col p a b) : SixGoalEndsPairReturnsLeft m p a b := by
  obtain ⟨-, y, hy, h⟩ := h
  exact ⟨y, hy, Or.inl h⟩

/-- **A robot that comes to a heir place while the ends rest**, before the full semicircle, for every number of robots: the configuration before the round is in `SixGoalEndsPairLossesLong`.  So a blind robot never comes there, and nobody does if the ends have one colour. -/
theorem sixGoalEndsPairLosses_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (nC : ¬ Circle (c r)) (ea : c (r + 1) a = c r a) (eb : c (r + 1) b = c r b) (hj : j ∈ fiveQuietInner a b)
    (h : SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j) (h' : ¬ SixGoalEndsPairReturnsHeir m (c r) a b j) : SixGoalEndsPairLossesLong m col (c r) a b := by
  have hab := fiveQuiet_lt H
  have hm0 : 0 < m := Fin.pos (col a)
  have hm : c (r + 1) j ≠ c r j := fun e => h' (by unfold SixGoalEndsPairReturnsHeir at h ⊢; rwa [ea, eb, e] at h)
  obtain ⟨hC, hh⟩ := h
  rw [ea, eb] at hC hh
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm hC hh
  have low : step5 χ n m col (σ r) s (c r) j 1 < c r a 1 := by
    have := fiveDepartureBound_sin hm0
    rw [hh, fiveDepartureBound_radius hab]
    nlinarith
  obtain ⟨sa, sb, cj, all⟩ := sixGoalEndsPairLosses_sees hχ (hr.inj r) hs H hj hm hC low (fiveDepartureBound_ratHeir hm0 hab hh)
  have F : FiveQuietFull (c r) a b j (step5 χ n m col (σ r) s (c r) j) := ⟨sa, sb, cj, all, low, Or.inl hC⟩
  obtain ⟨S, L⟩ := fiveDepartureBound_heirMove (hr.inj r) H hs F hj hm hC hh
  exact ⟨sixGoalEndsPairLosses_colour (hr.inj r) H hs F hj hm hC hh, j, hj, sa, sb, S, F.all, L, fiveDepartureBound_hider (hr.inj r) H nC hj F⟩

/-- **A robot on a heir place after a way out**: both ends moved, and before the round a robot was deeper than twice the distance of the ends. -/
theorem sixGoalEndsPairLosses_deepBefore (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (m2 : 2 ≤ m) (H : Pair (-1) (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (hj : j ∈ fiveQuietInner a b)
    (h : SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j) : c (r + 1) a ≠ c r a ∧ c (r + 1) b ≠ c r b ∧ SixGoalEndsPairLossesDeep (c r) a b := by
  have hab := fiveQuiet_lt H
  obtain ⟨ha, hb, d⟩ := sixGoalEndsPairLosses_out hχ hr m2 H nd M hj h
  refine ⟨ha, hb, ?_⟩
  rcases sixGoalEndsPairReturns_mover hχ hr four H hj with h | h | ⟨k, hk, l, hl, kl, lev, low, h | ⟨z, hz, h⟩⟩
  · exact ⟨j, hj, by rw [h] at d; linarith⟩
  · linarith
  · have k2 := sixGoalEndsPairReturns_disc kl h
    have k3 := (fiveQuiet_strict H hk).1
    have k4 := (fiveQuiet_strict H hl).2
    exact ⟨k, hk, by linarith⟩
  · exact ⟨z, hz, by linarith⟩

/-- **What comes before a loss.**  From a `Pair` in round `v` with nobody on a heir place: if an end goes in in round `t`, no end before it, and there is no full semicircle before it, then in some round `s` from `v` to before `t` the ends rest and the configuration is in `SixGoalEndsPairLossesLong`, or both ends move and it is in
`SixGoalEndsPairLossesDeep`. -/
theorem sixGoalEndsPairLosses_before (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c v) a b) (hv : ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) (vt : v ≤ t)
    (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (hd : Departure (c t) (c (t + 1))) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) :
    ∃ s, v ≤ s ∧ s < t ∧ ((c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b) ∨ (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b ∧ SixGoalEndsPairLossesDeep (c s) a b)) := by
  have P : ∀ k, v ≤ k → k ≤ t → Pair (-1) (c k) a b := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => H
    | succ k h ih => exact fun h' => sixGoalEndsPairStays_round hχ hr (ih (by omega)) (nd k h (by omega))
  have m2 : 2 ≤ m := by
    have Q := P t vt le_rfl
    rcases fiveDepartures_who Q hd with h | h
    · exact sixGoalEndsPairLosses_colours hr Q h
    · exact sixGoalEndsPairLosses_colours hr (Pair.swap Q) (by linarith)
  have ht := sixGoalEndsPairReturns_taken hr (P t vt le_rfl) hd
  have hex : ∃ k, v ≤ k ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := ⟨t, vt, ht⟩
  obtain ⟨g1, j, hj, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨vt, ht⟩
  have hmin : ∀ k, v ≤ k → k < Nat.find hex → ¬ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  generalize Nat.find hex = x at g1 g2 hle hmin
  have vx : v < x := lt_of_le_of_ne g1 fun h => by
    subst h
    exact hv j hj g2
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  have Ps := P s (by omega) (by omega)
  refine ⟨s, by omega, by omega, ?_⟩
  by_cases M : SixGoalEndsMoveRound (c s) (c (s + 1))
  · exact Or.inr (sixGoalEndsPairLosses_deepBefore hχ hr four m2 Ps (nd s (by omega) (by omega)) M hj g2)
  rw [sixGoalEndsMove_who Ps] at M
  push Not at M
  exact Or.inl ⟨M.1, M.2, sixGoalEndsPairLosses_comes hχ hr Ps (nC s (by omega) (by omega)) M.1 M.2 hj g2 fun h => hmin s (by omega) (by omega) ⟨j, hj, h⟩⟩

/-- **If moreover the depths are bounded with a constant at most `5 / 6` of the distance of the ends, only the first case is left**: a loss needs ends of two colours and a round in `SixGoalEndsPairLossesLong`. -/
theorem sixGoalEndsPairLosses_tame (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c v) a b) (hK : 6 * K ≤ 5 * (c v b 0 - c v a 0))
    (hv : ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) (vt : v ≤ t) (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (hd : Departure (c t) (c (t + 1))) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) :
    ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b := by
  obtain ⟨s, h1, h2, h | ⟨-, -, j, hj, h⟩⟩ := sixGoalEndsPairLosses_before hχ hr four D.pair hv vt nd hd nC
  · exact ⟨s, h1, h2, h⟩
  · obtain ⟨Ds, W⟩ := D.run hχ hr four K0 nd s h1 h2.le
    linarith [Ds.all j hj]

/-- **With ends of one colour such a `Pair` is not lost before the full semicircle.** -/
theorem sixGoalEndsPairLosses_oneColour (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c v) a b) (hK : 6 * K ≤ 5 * (c v b 0 - c v a 0))
    (hv : ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) (one : col a = col b) (vt : v ≤ t) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) : Pair (-1) (c t) a b := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_or_lt_of_le vt with rfl | h
    · exact D.pair
    have P : ∀ k, v ≤ k → k < t → Pair (-1) (c k) a b := fun k k1 k2 => ih k k2 k1 fun i i1 i2 => nC i i1 (by omega)
    have nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1)) := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ik =>
        intro k1 k2 hd
        obtain ⟨s, -, -, -, -, L, -⟩ := sixGoalEndsPairLosses_tame hχ hr four K0 D hK hv k1 (fun i i1 i2 => ik i i2 i1 (by omega)) hd fun i i1 i2 => nC i i1 (by omega)
        exact L one
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact sixGoalEndsPairStays_round hχ hr (P s (by omega) (by omega)) (nd s (by omega) (by omega))

end Before

/-! ## Six robots: losses again and again -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {S T : ℕ}

/-- **Two losses, one after the other, from round `S` on, and what is between them.**  An end goes in in round `u` and the next time in round `t`; from round `v` in between `a`, `b` are a `Pair`.  And (1) both ends went in in round `u`, the two new ends are level at once, `v = u + 1`, and a robot is on a heir place in this round; or in a
round `s` from `v` to before `t` (2) the ends rest and the configuration is in `SixGoalEndsPairLossesLong`, or (3) both ends go out and it is in `SixGoalEndsPairLossesDeep`. -/
def SixGoalEndsPairLossesLoss (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (S : ℕ) : Prop := ∃ u v t a b, S ≤ u ∧ u < v ∧ v ≤ t ∧ Departure (c u) (c (u + 1)) ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, v ≤ k → k ≤ t → Pair (-1) (c k) a b) ∧
  Departure (c t) (c (t + 1)) ∧ ((v = u + 1 ∧ SixGoalEndsPairLossesBothIn (c u) (c (u + 1)) ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c v) a b j) ∨
    ∃ s, v ≤ s ∧ s < t ∧ ((c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b) ∨ (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b ∧ SixGoalEndsPairLossesDeep (c s) a b)))

/-- **The new residual is in the old one**, `SixGoalEndsPairReturnsLoss`, in every run. -/
theorem sixGoalEndsPairLosses_smaller (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesLoss m col c S) : SixGoalEndsPairReturnsLoss m c S := by
  obtain ⟨u, v, t, a, b, h1, h2, h3, h4, h5, P, h7, h8⟩ := h
  refine ⟨u, v, t, a, b, h1, h2, h3, h4, h5, P, h7, ?_⟩
  have H := P v le_rfl h3
  rcases h8 with ⟨-, -, j, hj, h⟩ | ⟨s, s1, s2, ⟨ea, eb, h⟩ | ⟨-, -, j, hj, h⟩⟩
  · exact Or.inl ⟨j, hj, h.deep (Fin.pos (col a)) (fiveQuiet_lt H)⟩
  · exact Or.inr ⟨s, s1, s2, ea, eb, h.left⟩
  · left
    by_contra shallow
    push Not at shallow
    have D := (sixGoalEndsPairReturns_shallow H shallow).run hχ hr (sixGoalEndsNever_card H.ne.symm).le (fun k k1 k2 => h5 k (by omega) k2) s s1 s2.le
    linarith [D.all j hj, fiveQuiet_lt D.pair]

/-- **Ends that go in again and again, without the full semicircle**: after every round there are two losses as in `SixGoalEndsPairLossesLoss`. -/
theorem sixGoalEndsPairLosses_often (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ∀ r, T ≤ r → ¬ Circle (c r)) (D : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) (TS : T ≤ S) : SixGoalEndsPairLossesLoss m col c S := by
  have keep : ∀ {x t : ℕ} {a b : Fin 6}, Pair (-1) (c x) a b → (∀ k, x ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) → ∀ k, x ≤ k → k ≤ t → Pair (-1) (c k) a b := fun {x t a b} P nd k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => P
    | succ k h ih => exact fun h' => sixGoalEndsPairStays_round hχ hr (ih (by omega)) (nd k h (by omega))
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 109 S
  obtain ⟨x, x1, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr S V trivial hV
  obtain ⟨u, u1, hu, nu⟩ := sixGoalEndsPairReturns_first (x := x) D
  obtain ⟨a', b', P1⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  obtain ⟨K, K0, D0⟩ := sixGoalEndsPairLosses_some (keep P1 nu u u1 le_rfl)
  obtain ⟨v, a, b, v1, nv, Dv, hh⟩ := sixGoalEndsPairLosses_next hχ hr K0 D0 hu
  obtain ⟨t, t1, ht, nt⟩ := sixGoalEndsPairReturns_first (x := v) D
  refine ⟨u, v, t, a, b, by omega, by omega, t1, hu, fun k k1 k2 => ?_, keep Dv.pair nt, ht, ?_⟩
  · by_cases h : k < v
    · exact nv k k1 h
    · exact nt k (not_lt.1 h) k2
  by_cases taken : ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c v) a b j
  · obtain ⟨j, hj, h⟩ := taken
    obtain ⟨h1, h2⟩ := hh.resolve_left fun h' => h' j hj h
    exact Or.inl ⟨h1, h2, j, hj, h⟩
  push Not at taken
  exact Or.inr (sixGoalEndsPairLosses_before hχ hr (sixGoalEndsNever_card Dv.pair.ne.symm).le Dv.pair taken t1 nt ht fun k k1 _ => nC k (by omega))

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: losses as in `SixGoalEndsPairLossesLoss` again and again; or one `Pair` stays for ever, with the alternatives of `sixGoalEndsPairReturns_run`. -/
theorem sixGoalEndsPairLosses_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, T ≤ S → SixGoalEndsPairLossesLoss m col c S) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) ∨ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) →
        (∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) ∧
        ((∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b)) := by
  refine (sixGoalEndsPairReturns_run hχ hr never).imp_left fun h S TS => ?_
  refine sixGoalEndsPairLosses_often hχ hr (fun r h C => never r h (Or.inl C)) (fun U => ?_) TS
  obtain ⟨u, -, -, -, -, h1, -, -, h4, -⟩ := h (max U T) (le_max_right _ _)
  exact ⟨u, (le_max_left _ _).trans h1, h4⟩

end Six
end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses
