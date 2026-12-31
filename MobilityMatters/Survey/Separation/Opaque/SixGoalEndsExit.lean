module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, blind exits, and the epochs with a way out

Hub task #7786 (continues #7737, `Opaque/SixGoalEndsEpochs.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23;
the ends that go further out or inside belong to Lemma 3, pp. 18-19).

**PARTIAL.  Items (1), (2) and (3) of the task are OPEN in general, and `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.**

Proved about item (3), in EPOCHS (`_six`): in a stretch of consecutive epochs from a `Pair` in which no end goes in, an end moves in at most `44 + 45 M` of them, `M` the number of epochs in which a robot between the ends moves.  So while the robots between
the ends rest, an end moves in at most 44 epochs.  `M` is not bounded here, so this is no bound on the epochs with a way out alone.

Proved about item (3) without `M`, in EPOCHS (`_twoIn`, `_sixTwo`): in such a stretch in which moreover no robot between the ends lands outside the disc and in every round at most two of them are in the disc, an end moves in at most 146 epochs, however often the
robots in the disc move.  Both extra conditions are HYPOTHESES ON THE RUN, not proved for any run.  `_sixTwo` is the `n = 6` contrapositive of `_twoIn`: from `Chooser χ`, `Run`, consecutive epochs and a `Pair` at the start, with no hypothesis `n ≤ 15`, no `SixGoalEndsExitNoExit` and no `SixGoalEndsExitTwo`, `147 ≤` the number of busy epochs implies that in the window an end goes in, or a robot between the ends lands outside the disc, or three of them are in the disc in one round.  In such a round no robot of the disc that sees
neither end moves (`_seesBoth`), so there is no blind exit from it.

Proved about item (1), the exit of a robot that sees neither end (a blind exit), not counted in epochs:
it does occur, already in the first round of a run and by a short move; but after a way out a robot that was in the old disc and has rested since leaves the disc only blind, and then either by a long move landing more than `W / 112` from the column of each end or because some robot between the ends is outside the old columns of the ends (`_rested`).  `_rested` assumes at most four robots between the ends (`four : (fiveQuietInner a b).card ≤ 4`, not exactly four), with the exact hypotheses `H' : Pair (-1) (c v) a b`, `ra : c v a = c (r + 1) a` and `rb : c v b = c (r + 1) b` (the ends have not moved since round `r + 1`), and, in round `v`, that **all** robots between the ends are in the disc over the ends at their places in round `v` (`all : ∀ y ∈ fiveQuietInner a b, InDisc (c v a) (c v b) (c v y)`); the robot `z` satisfies `hz : z ∈ fiveQuietInner a b`, `rz : c v z = c (r + 1) z` (at the same place in round `v`), and `old : InDisc (c r a) (c r b) (c (r + 1) z)` (in the old disc after round `r`).  Its conclusion is that `z` sees neither end in round `v`, and then either the long move or the outside-column alternative holds.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; `Run` is a fair SSYNC run with distinct positions, every colour on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.  "The disc" is the closed disc over the
ends, `W` their distance.  "Way out": an end moves in a round without a `Departure` (no end goes in); then the ends are at least four times as far apart.  The old disc and the old columns are those of the ends before the way out.  A move is short if its column
changes by less than a third of the way to the column of any other robot.  A long move is a `SixGoalEndsExitFull`.

## Status

| source | Lean name | status |
|---|---|---|
| real numbers for the next row | `sixGoalEndsExit_half` | PROVED |
| **a short landing in the disc over two level robots `k`, `l` stays in the new disc** | `sixGoalEndsExit_place` | PROVED, for places, hypotheses: the ends go out or rest, keep their level and are then four times as far apart; `z` in the old disc, lower than `k`, `l` and between them; `k`, `l` level, not above the ends, in the new disc and between the old columns; the landing in the disc over `k`, `l`, its column at most a third of the way from `z` to `k` and to `l` |
| real numbers for the next row | `sixGoalEndsExit_farReal` | PROVED |
| a landing in the disc over `k`, `l` but outside the disc is farther than `γ W / 16` from the column of the end on its side | `sixGoalEndsExit_farRight`, `_farLeft` | PROVED, for places, hypotheses: `k`, `l` level and not above the ends (`_farLeft` does not need level), `l` (for `_farLeft` `k`) in the disc, the landing between `k` and `l`, not above them and strictly on the inner side of the column of the other end, the landing and `l` (`k`) on average in the outer quarter, the way to `l` (`k`) at least `γ` times that to the other one |
| a long move | `SixGoalEndsExitFull` | DEFINED |
| **a long move that leaves the disc lands more than `W / 112` from the column of each end, and between two robots that are no ends** | `sixGoalEndsExit_long` | PROVED for every `n`, hypotheses: `Pair`, all between the ends in the disc, the move is long, the landing outside |
| **who leaves the disc from an old place** | `sixGoalEndsExit_old` | PROVED, for one round, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, at most four robots between the ends, all of them in the disc, two places at most a quarter as far apart as the ends, on their level and between their columns, the robot in the disc over these two, it lands outside |
| **after a way out a robot that was in the old disc and has rested since leaves the disc only blind, and by a long move that lands more than `W / 112` from the column of each end, or if somebody between the ends is outside the old columns** | `sixGoalEndsExit_rested` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, at most four robots between the ends (`(fiveQuietInner a b).card ≤ 4`); an end moves and none goes in in round `r`; in round `v` a `Pair`, the ends at the places they had after round `r`, **all robots between the ends in the disc over the ends at round `v`**; the robot in the old disc after round `r` and at the same place in round `v`, and it lands outside |
| **such a robot does not leave the disc at all if all are close to one end** | `sixGoalEndsExit_cluster` | PROVED, the same hypotheses without "it lands outside"; all robots between the ends between the old columns, and all within `W / 112` of the column of one and the same end |
| six robots in one disc | `sixGoalEndsExitCfg`, `sixGoalEndsExit_cfg`, `_cfgPair`, `_cfgIn`, `_cfgInj`, `_cfgSees` | DEFINED, PROVED |
| the robot `3` moves, and lands outside the disc by a short move | `sixGoalEndsExit_cfgMoves`, `_cfgOut` | PROVED for every choice, hypotheses: `Chooser χ`, the robots `2`, `4`, `5` have one colour; only `3` is active |
| **a run in whose first round a robot that sees neither end leaves the disc, not by a long move** | `sixGoalEndsExit_occurs` | PROVED for every choice, hypotheses: `Chooser χ`, every colour on two robots, the robots `2`, `4`, `5` have one colour |
| real numbers for the next row | `sixGoalEndsExit_legalReal` | PROVED |
| **an active robot strictly inside the disc that sees both ends and rests is at least `W / (4 n)` from the column of each end** | `sixGoalEndsExit_legal` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, it is active, between the ends, sees both, is in the disc and not on the circle, and rests |
| a highest robot between the ends sees both ends | `sixGoalEndsExit_top` | PROVED for every `n`, hypotheses: `Pair`, nobody between the ends is higher |
| while the robots between the ends rest and no end goes in: the `Pair` stays, the ends only go out on their level, no open pair is added | `sixGoalEndsExit_still` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, a `Pair` at the start, in the window no `Departure` and the robots between the ends rest |
| one end alone does not go out three times after the other one was active, if every robot is active once more | `sixGoalEndsExit_oneSide` | PROVED, the hypotheses of `_still`, `n ≤ 15`, the end `f` does not move in the window, `f` is active in round `s`, an end moves in three rounds from `s` on, every robot is active after them in the window |
| if both ends go out, the number of open pairs (`sixGoalEndsMoveOpen`) goes down | `sixGoalEndsExit_drop` | PROVED for every `n`, the hypotheses of `_still`, one end moves in round `r` and the other one in round `r' ≥ r` |
| an end moves in the epoch; a robot between the ends moves in the epoch | `SixGoalEndsExitBusy`, `SixGoalEndsExitInner` | DEFINED |
| the ends of epochs are in order | `sixGoalEndsExit_mono` | PROVED, hypothesis: consecutive epochs |
| five epochs with a way out cost an open pair | `sixGoalEndsExit_five` | PROVED, hypotheses: `Chooser χ`, `Run`, `n ≤ 15`, consecutive epochs, a `Pair` at the start, up to the end of the last of the five no `Departure` and the robots between the ends rest, an end moves in the first four of the five |
| **an end moves in at most `10 k + 4` epochs while the `k` robots between the ends rest** | `sixGoalEndsExit_restCount` | PROVED, hypotheses: `Chooser χ`, `Run`, `n ≤ 15`, consecutive epochs, a `Pair` at the start, in the window no `Departure` and the robots between the ends rest |
| **an end moves in at most `10 k + 4 + (10 k + 5) M` epochs, `M` the number of epochs in which a robot between the ends moves** | `sixGoalEndsExit_paid` | PROVED, hypotheses: `Chooser χ`, `Run`, `n ≤ 15`, consecutive epochs, a `Pair` at the start, in the window no `Departure` |
| **six robots: at most `44 + 45 M` epochs** | `sixGoalEndsExit_six` | PROVED, the hypotheses of the last row with `n = 6` |
| a stretch of a run in coordinates (`X` the distance to the column of the end at rest, `D` the depth, `W` the distance of the ends), and its parts | `SixGoalEndsExitPhase`, `SixGoalEndsExitShort`, `SixGoalEndsExitHid`, `SixGoalEndsExitMove`, `SixGoalEndsExitTicks` | DEFINED; the fields of `SixGoalEndsExitPhase` are facts about single rounds, proved for runs in `sixGoalEndsExit_phase` |
| **no such stretch holds 45 times with every robot active and a way out between two of them** | `SixGoalEndsExitPhase.absurd45` | PROVED, hypotheses: a `SixGoalEndsExitPhase` and `SixGoalEndsExitTicks` with `K ≥ 45`; the other names in the namespace `SixGoalEndsExitPhase` are its steps, PROVED (`Clear`, `Early`, `Alone` DEFINED) |
| the coordinates for the left and for the right end | `sixGoalEndsExitX`, `SixGoalEndsExitSide`, `sixGoalEndsExit_xDisc`, `_xPos`, `_xAbs`, `_xInj` | DEFINED, PROVED, hypotheses: the side; for `_xDisc`, `_xPos` a `Pair` |
| the disc is convex and holds the ends; two places of the circle below the ends in one column are one | `sixGoalEndsExit_convex`, `_endsIn`, `_oneCol` | PROVED, for places (`_endsIn`: `Pair`) |
| at most two robots between the ends are in the disc | `SixGoalEndsExitTwo` | DEFINED |
| who hides a robot or an end in the disc from a robot of the disc is in the disc | `sixGoalEndsExit_hider` | PROVED for every `n`, hypotheses: distinct places, `Pair`, the two in the disc, the first one between the ends |
| **with at most two robots in the disc, one of them that moves sees both ends** | `sixGoalEndsExit_seesBoth` | PROVED for every `n`, for one round, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, `SixGoalEndsExitTwo`, the robot between the ends, in the disc, and it moves |
| if one of them sees only robots of the circle between the ends, the other one is on the circle | `sixGoalEndsExit_allCirc` | PROVED for every `n`, hypotheses: distinct places, `Pair`, `SixGoalEndsExitTwo` |
| one move of a robot of the disc that sees both ends | `sixGoalEndsExit_oneMove` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, it is between the ends, in the disc, sees both and moves |
| **from runs to coordinates** | `sixGoalEndsExit_phase` | PROVED, hypotheses: `Chooser χ`, `Run`, `n ≤ 15`, from `U` to `V` a `Pair`, no `Departure`, the end `f` rests, the same robots are in the disc all the time, those outside rest, at most two in the disc and at least one outside at `U`; `W` grows by the factor 16 from `U` to `u` and by 4 from `T` to `V` |
| the robots in the disc; nobody between the ends lands outside the disc in the window | `sixGoalEndsExitIn`, `SixGoalEndsExitNoExit` | DEFINED |
| then the `Pair` stays, the ends only go out, nobody leaves the disc | `sixGoalEndsExit_grow` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, a `Pair` at the start, in the window no `Departure` and `SixGoalEndsExitNoExit` |
| if one end goes out and in a later round the other one, somebody comes into the disc | `sixGoalEndsExit_both` | PROVED for every `n`, the hypotheses of `_grow`, one end moves in round `r`, the other one in round `r' > r` |
| 49 epochs with a way out bring somebody into the disc | `sixGoalEndsExit_block` | PROVED, the hypotheses of `_grow` up to the end of the last of the 49, `n ≤ 15`, consecutive epochs, an end moves in each of the 49, `SixGoalEndsExitTwo` at the start |
| **an end moves in at most 146 epochs while nobody lands outside and at most two are in the disc** | `sixGoalEndsExit_twoIn` | PROVED, hypotheses: `Chooser χ`, `Run`, `n ≤ 15`, consecutive epochs, a `Pair` at the start, in the window no `Departure`, `SixGoalEndsExitNoExit`, and `SixGoalEndsExitTwo` in every round |
| **six robots: if an end moves in 147 epochs, then in the window an end goes in, or a robot between the ends lands outside the disc, or three of them are in the disc in one round** | `sixGoalEndsExit_sixTwo` | PROVED, the `n = 6` contrapositive of `_twoIn` (which gives `≤ 146` busy epochs); hypotheses: `Chooser χ`, `Run`, consecutive epochs, a `Pair` at the start, and `147 ≤` the number of busy epochs — no `SixGoalEndsExitNoExit`, no `SixGoalEndsExitTwo`, no `n ≤ 15` hypothesis |
| (1) a bound on the epochs with a blind exit, or with a way out without `M` and without conditions on the run; (2) the sinks in the deep middle, in epochs; (3) the time from an exit to the next way out; `FiveCircleFlagGoal χ 6 K` | no name | OPEN |

## The argument

*It occurs.*  With `W = 10` the ends are at `(0, 0)`, `(10, 0)`, and `k = (3, -2)`, `z = (6, -4)`, `h = (7, -3)`, `l = (9, -2)`.  `k` and `h` hide the ends from `z`; its view has the level ends `k`, `l`, and it goes down onto the circle over them with a step of less
than `1 / 3` in the column, to a depth of more than `4.9`, outside the big disc.  In general, if `l` is on the circle and `k` on its left on the same level, the square of their depth is always more than the distance of `k` to the left end times that of `l` to
the right end; so the inequality of `SixGoalEndsEpochs.sixGoalEndsEpochs_exit` cannot be excluded without the history.

*After a way out.*  Let `P`, `Q` be the distances of the resting robot `z` to the old end columns.  Then the square of its depth is at most `P Q`, and `k`, `l` are higher.  The disc over `k`, `l` adds at most the root of the product of the distances of the landing
column to `k` and `l`.  Since the ends are now four times as far apart, this stays in the disc, as `l` is in the disc too and the column changes by at most a third of the way to `l`.

*A long move* ends at least two thirds of the radius below `k`, `l` (`FiveDistinct.go_deep`), so its landing is not close to `k` or `l` in comparison with their distance.  Near the column of an end the big circle is steep, and such a landing would be inside.

*In epochs.*  Let the robots between the ends rest, and let no end go in.  An end `e` goes out only because it sees some `y` outside the disc, and then `y` is settled for `e` (`FiveOutsideSettled`: at most a third as deep as far from the column).  If the other end
moves in the same round or later, it goes out by at least `3 W`, so `y` is settled for it too.  So a pair of an end and a robot is lost for good (`_drop`), and there are at most `2 k` of them.  If only `e` moves, take a highest robot `z` between the ends.  It
sees both ends, so the other end `f`, once active and at rest, has `z` in the disc.  After the next move of `e` it is strictly inside, and an active robot that sees both ends and is strictly inside moves, unless its view is legal.  In a legal view it is at
`j / k` of the radius from the middle, `j < k ≤ n`, hence at least `W / (4 n)` from the column of `f`.  But its distance to `f` stays the same while `W` grows by the factor 4 with each move; after three moves that is a contradiction for `n ≤ 15`.  So in
five epochs with a way out an open pair is lost.

*At most two robots in the disc.*  Let nobody land outside.  Then robots only come into the disc, and those outside rest.  Take a time in which nobody comes in.  As above only one end `e` goes out from the second epoch on, and the other end `f` sees nobody outside.
So the closest outside robot `y` is hidden from `f` by a robot of the disc.  A robot of the disc that rests too long comes too close to `f` for a legal view, and it is hidden from the ends only by the second robot of the disc; so within 14 epochs each of them
moves.  By the rule of the program no move ends on a line through two seen robots, so the robot that hid `y` leaves the line from `f` to `y`, and it comes back onto it only when the second robot stood between it and `y`.  With short moves the distance to `f`
grows by at most the factor `4 / 3` in one landing, while `W` grows by at least 4 in each epoch.  After 45 epochs nobody hides `y`, a contradiction.  With two epochs before (so that `y` is close to `f` in comparison with `W`), one to fix `e` and one after it, 49
epochs bring somebody into the disc.  This can happen only twice, so `3 * 49 - 1 = 146`.

## A search, not a proof

A scratch program (Python, `ownscratch/lane3/t7786/ineq.py`, floating point, hill climbing, 5 seconds) looked at the inequality of `sixGoalEndsExit_place`: the largest square of the depth found is `0.9714` of that of the circle, and the inequality fails (`1.011`) if
`k` or `l` may stand outside the old columns by a tenth of the old distance.  No theorem uses it.

## What is not covered

* (1) and (2) of the task in epochs, or in rounds; also no bound on the number of long moves that leave the disc.
* (3) without the number `M` and without conditions on the run: the epochs in which a robot between the ends moves are not bounded, also not those in which such a robot leaves the disc.  So `_six` alone gives neither `SixGoalEndsMoveFew` nor `FiveCircleFlagGoal`,
  and neither do `_twoIn` and `_sixTwo`.
* Three or four robots in the disc (with six robots: at most one outside) while an end goes out and they move: the hiders may then be blind, and `_seesBoth` fails; `_occurs` has all four in the disc.  Stretches with a landing outside the disc: they are not bounded, and
  after one the count of `_twoIn` starts again.
* The epochs with a way in, and stretches that contain one; starts without a `Pair`; more than 15 robots in `_oneSide`, `_five`, `_restCount`, `_paid`, `_phase`, `_block`, `_twoIn`.
* That the constants 44, 45 and 146 are best possible, and whether they are ever reached.
* A blind exit of a robot that has moved since the way out, or that was outside the old disc after it, in general.
* A blind exit when `k` or `l` has gone out of the old columns.
* Whether the hypotheses on the columns in `_rested` and `_cluster` hold in a run, and for how long; they are not proved for any run.
* Whether a long move that leaves the disc occurs, and whether the exit of `_occurs` can come after a way out, or again and again.
* Sinks from the deep middle, of robots that see an end or in a stack, except that a robot at rest in the old disc makes none that leaves the disc.
* What happens while somebody is outside the disc; dives; rounds in which an end goes in.
* That the constants `112` and `16` are best possible.
* The algorithm as printed.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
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
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves waiting_step5)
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
open MobilityMatters.Survey.Separation.Opaque.SixGoalPair (sixGoalPair_all)
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step)

open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs

noncomputable section

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b j z : Fin n} {r u T : ℕ}

/-! ## A short landing of a robot that has rested since the way out -/

/-- Real numbers for `sixGoalEndsExit_place`, for a move away from the left end or, mirrored, from the right one: `u`, `w` are the distances of the landing column to the old end columns, `s` is the length of the move, `q` the distance of the level robot
ahead to the old end column ahead, `G` the distance of the landing column to the new end column behind, `B` how far the end ahead has gone out, `e` the depth of the two level robots and `e + m` that of the landing. -/
theorem sixGoalEndsExit_half {u w s q G B e m : ℝ} (s0 : 0 ≤ s) (su : s < u) (w0 : 0 < w) (q0 : 0 ≤ q) (sq : 2 * s ≤ w - q) (B0 : 0 ≤ B) (Gu : u ≤ G) (tot : 4 * u + 3 * w ≤ G + B)
    (e1 : e ^ 2 ≤ (u - s) * (w + s)) (e2 : e ^ 2 ≤ (G + (w - q)) * (q + B)) (m1 : m ^ 2 ≤ u * (w - q)) : (e + m) ^ 2 ≤ G * (w + B) := by
  have u0 : 0 < u := by linarith
  have G0 : 0 < G := by linarith
  have qw : q ≤ w := by linarith
  have uq := mul_nonneg u0.le q0
  rcases le_total u w with h | h
  · have k1 : e ^ 2 ≤ u * w := by nlinarith [mul_nonneg s0 (sub_nonneg.2 h), sq_nonneg s]
    have k2 : m ^ 2 ≤ u * w := by nlinarith
    have k3 : (e + m) ^ 2 ≤ 4 * (u * w) := by nlinarith [sq_nonneg (e - m)]
    have k4 : u * (4 * u + 3 * w) ≤ u * (G + B) := mul_le_mul_of_nonneg_left tot u0.le
    nlinarith [mul_nonneg (sub_nonneg.2 Gu) (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 Gu) B0, mul_pos u0 u0]
  have k0 : (e + m) ^ 2 ≤ 5 / 3 * e ^ 2 + 5 / 2 * m ^ 2 := by nlinarith [sq_nonneg (2 * e - 3 * m)]
  have k1 : e ^ 2 ≤ u * (3 * w - q) / 2 := by nlinarith [mul_nonneg s0 w0.le, sq_nonneg s, mul_nonneg u0.le (sub_nonneg.2 sq)]
  by_cases f : 5 * (u * w) ≤ G * (w + B)
  · nlinarith
  have f := not_le.1 f
  have Bw : B < w / 4 := by
    by_contra h'
    have h' := not_lt.1 h'
    refine absurd f (not_lt.2 ?_)
    rcases le_total (4 * w) B with g | g
    · have := mul_le_mul Gu (show 5 * w ≤ w + B by linarith) (by linarith) G0.le
      linarith
    · have i1 := mul_le_mul_of_nonneg_right (show 4 * u + 3 * w - B ≤ G by linarith) (show 0 ≤ w + B by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 g), mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h') w0.le, mul_pos w0 w0]
  have i0 := mul_le_mul_of_nonneg_right (show 4 * u + 3 * w - B ≤ G by linarith) (show 0 ≤ w + 7 / 27 * B by linarith)
  have i1 := mul_le_mul_of_nonneg_right (show 4 * u + 3 * w - B ≤ G by linarith) (show 0 ≤ w + B by linarith)
  have b1 := mul_nonneg B0 (sub_nonneg.2 h)
  have b2 := mul_nonneg B0 (sub_nonneg.2 Bw.le)
  have b3 := mul_nonneg B0 w0.le
  have b4 := mul_pos w0 w0
  have b5 := mul_pos u0 w0
  have b6 := mul_nonneg w0.le (sub_nonneg.2 Bw.le)
  have F0 : 0 ≤ G * (w + B) - (35 / 9 * (u * w) + 20 / 27 * ((G + w) * B)) := by nlinarith
  have F1 : 0 ≤ G * (w + B) - (25 / 27 * (u * w) + 20 / 27 * ((G + w) * (w + B))) := by nlinarith
  have k2 : e ^ 2 ≤ (G + w) * (q + B) := e2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have k3 : (e + m) ^ 2 ≤ 5 / 3 * (5 / 9 * (u * (3 * w - q) / 2) + 4 / 9 * ((G + w) * (q + B))) + 5 / 2 * (u * (w - q)) := by linarith
  refine k3.trans ?_
  have j0 := mul_nonneg F0 (sub_nonneg.2 qw)
  have j1 := mul_nonneg F1 q0
  refine le_of_mul_le_mul_left ?_ w0
  linarith

/-- **A short landing after a way out stays in the disc.**  The ends stood at `a`, `b` and stand at `a'`, `b'`, at least four times as far apart.  `z` is in the old disc, `k` and `l` are two level places of the new disc on both sides of `z`, higher than `z`, in
columns between the old ends.  A place `y` of the disc over `k`, `l` whose column is at most a third of the way from `z` to those of `k` and of `l`, is in the new disc. -/
theorem sixGoalEndsExit_place {a b a' b' k l z y : P} (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (lev : a' 1 = a 1) (W : 4 * (b 0 - a 0) ≤ b' 0 - a' 0) (hz : InDisc a b z) (ak : a 0 ≤ k 0) (kz : k 0 < z 0) (zl : z 0 < l 0)
    (lb : l 0 ≤ b 0) (kl : k 1 = l 1) (zk : z 1 < k 1) (ka : k 1 ≤ a 1) (hk : InDisc a' b' k) (hl : InDisc a' b' l) (hy : InDisc k l y) (sk : 3 * |y 0 - z 0| ≤ z 0 - k 0) (sl : 3 * |y 0 - z 0| ≤ l 0 - z 0) :
    InDisc a' b' y := by
  have hz := (inDisc_iff (by linarith)).1 hz
  have hk := (inDisc_iff (by linarith)).1 hk
  have hl := (inDisc_iff (by linarith)).1 hl
  have hy := (inDisc_iff (by linarith)).1 hy
  rw [lev] at hk hl
  rw [← kl] at hl
  refine (inDisc_iff (by linarith)).2 ?_
  rw [lev]
  have e0 : (a 1 - k 1) ^ 2 ≤ (z 0 - a 0) * (b 0 - z 0) := by nlinarith
  have ey : (y 1 - a 1) ^ 2 = ((a 1 - k 1) + (k 1 - y 1)) ^ 2 := by ring
  rw [ey]
  have p1 := le_abs_self (y 0 - z 0)
  have p2 := neg_abs_le (y 0 - z 0)
  rcases le_total (z 0) (y 0) with h | h
  · have R := sixGoalEndsExit_half (u := y 0 - a 0) (w := b 0 - y 0) (s := y 0 - z 0) (q := b 0 - l 0) (G := y 0 - a' 0) (B := b' 0 - b 0) (e := a 1 - k 1) (m := k 1 - y 1) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 ak) (show 0 ≤ l 0 - y 0 by linarith)])
    linarith
  · have R := sixGoalEndsExit_half (u := b 0 - y 0) (w := y 0 - a 0) (s := z 0 - y 0) (q := k 0 - a 0) (G := b' 0 - y 0) (B := a 0 - a' 0) (e := a 1 - k 1) (m := k 1 - y 1) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 lb) (show 0 ≤ y 0 - k 0 by linarith)])
    linarith

/-! ## A long landing outside is not close to the end column -/

/-- Real numbers for the next theorem. -/
theorem sixGoalEndsExit_farReal {u w f g e m γ : ℝ} (u0 : 0 < u) (w0 : 0 < w) (g0 : 0 < g) (e0 : 0 ≤ e) (m0 : 0 ≤ m) (share : γ * f ≤ g) (mid : 3 * (u + w) ≤ 2 * (u + (u + g))) (he : e ^ 2 ≤ (u + g) * (w - g)) (hm : m ^ 2 ≤ f * g)
    (out : u * w < (e + m) ^ 2) : γ * (u + w) < 16 * w := by
  have f0 : 0 < f := by
    by_contra h
    have h : f * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) g0.le
    have hm0 : m = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hm.trans h) (sq_nonneg m))
    rw [hm0, add_zero] at out
    nlinarith
  have uw := mul_pos u0 w0
  have W0 : 0 < u + w := by linarith
  -- `D` is the depth of the circle at the landing column
  obtain ⟨D, D0, hD⟩ : ∃ D : ℝ, 0 < D ∧ D ^ 2 = u * w := ⟨√(u * w), Real.sqrt_pos.2 uw, Real.sq_sqrt uw.le⟩
  have eD : e ≤ D := by
    refine le_of_sq_le_sq ?_ D0.le
    nlinarith
  have mD : D < e + m := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [hD]; exact out
  have k1 : g * (u + w) / 2 ≤ D ^ 2 - e ^ 2 := by nlinarith
  have k2 : D ^ 2 - e ^ 2 < 2 * D * m := by nlinarith
  have k3 : g * (u + w) < 4 * D * m := by linarith
  have k4 : (g * (u + w)) ^ 2 < 16 * (u * w) * (f * g) := by
    have i1 : (g * (u + w)) ^ 2 < (4 * D * m) ^ 2 := pow_lt_pow_left₀ k3 (by positivity) two_ne_zero
    have i2 : (4 * D * m) ^ 2 = 16 * (u * w) * m ^ 2 := by rw [← hD]; ring
    rw [i2] at i1
    exact i1.trans_le (mul_le_mul_of_nonneg_left hm (by positivity))
  have k5 : g * (u + w) ^ 2 < 16 * (u * w) * f := by
    refine lt_of_mul_lt_mul_left ?_ g0.le
    linarith
  have k6 : γ * f * (u + w) ^ 2 ≤ g * (u + w) ^ 2 := mul_le_mul_of_nonneg_right share (by positivity)
  have k7 : γ * (u + w) ^ 2 < 16 * (u * w) := by
    refine lt_of_mul_lt_mul_left ?_ f0.le
    linarith
  refine lt_of_mul_lt_mul_right (a := u + w) ?_ W0.le
  nlinarith

/-- **A landing on the circle over two level places `k`, `l` that is outside the disc over the ends is not close to the column of the right end**, for places: if `l` is in the disc, `l` and the landing `y` are on average in the right quarter, and the way from `y` to
`l` is at least `γ` times that from `k` to `y`, then `y` is farther than `γ W / 16` from the column of `b`. -/
theorem sixGoalEndsExit_farRight {a b k l y : P} {γ : ℝ} (ay : a 0 < y 0) (yl : y 0 < l 0) (lb : l 0 ≤ b 0) (ky : k 0 < y 0) (kl : k 1 = l 1) (ka : k 1 ≤ a 1) (hl : InDisc a b l) (hy : InDisc k l y) (yk : y 1 ≤ k 1) (out : ¬ InDisc a b y)
    (mid : 3 * (b 0 - a 0) ≤ 2 * ((y 0 - a 0) + (l 0 - a 0))) (share : γ * (y 0 - k 0) ≤ l 0 - y 0) : γ * (b 0 - a 0) < 16 * (b 0 - y 0) := by
  have hl := (inDisc_iff (by linarith)).1 hl
  have hy := (inDisc_iff (by linarith)).1 hy
  have out := not_le.1 fun h => out ((inDisc_iff (by linarith)).2 h)
  rw [← kl] at hl
  have R := sixGoalEndsExit_farReal (u := y 0 - a 0) (w := b 0 - y 0) (f := y 0 - k 0) (g := l 0 - y 0) (e := a 1 - k 1) (m := k 1 - y 1) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) share (by linarith)
    (by linarith) (by linarith) (by linarith)
  linarith

/-- The same for the left end. -/
theorem sixGoalEndsExit_farLeft {a b k l y : P} {γ : ℝ} (yb : y 0 < b 0) (ky : k 0 < y 0) (ak : a 0 ≤ k 0) (yl : y 0 < l 0) (ka : k 1 ≤ a 1) (hk : InDisc a b k) (hy : InDisc k l y) (yk : y 1 ≤ k 1) (out : ¬ InDisc a b y)
    (mid : 3 * (b 0 - a 0) ≤ 2 * ((b 0 - y 0) + (b 0 - k 0))) (share : γ * (l 0 - y 0) ≤ y 0 - k 0) : γ * (b 0 - a 0) < 16 * (y 0 - a 0) := by
  have hk := (inDisc_iff (by linarith)).1 hk
  have hy := (inDisc_iff (by linarith)).1 hy
  have out := not_le.1 fun h => out ((inDisc_iff (by linarith)).2 h)
  have R := sixGoalEndsExit_farReal (u := b 0 - y 0) (w := y 0 - a 0) (f := l 0 - y 0) (g := y 0 - k 0) (e := a 1 - k 1) (m := k 1 - y 1) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) share (by linarith)
    (by linarith) (by linarith) (by linarith)
  linarith

/-- **A long move**: the robot `z` and all that it sees are on the circle over two level robots `k`, `l`, and it goes along this circle to a place `x` at least two thirds of the radius below `k` and `l`. -/
def SixGoalEndsExitFull (p : Config n) (z : Fin n) (x : P) : Prop :=
  ∃ k l, p k 1 = p l 1 ∧ p k 0 < p l 0 ∧ OnCirc (p k) (p l) (p z) ∧ (∀ v, v ≠ z → SeesOpaque p z v → OnCirc (p k) (p l) (p v)) ∧ OnCirc (p k) (p l) x ∧ 2 / 3 * radius (p k) (p l) ≤ p k 1 - x 1

/-- **A long move that leaves the disc lands more than `W / 112` from the column of each end** (`W` the distance of the ends), for every number of robots; and there are robots between the ends on both sides of the landing column. -/
theorem sixGoalEndsExit_long {x : P} (H : Pair (-1) p a b) (all : ∀ y ∈ fiveQuietInner a b, InDisc (p a) (p b) (p y)) (F : SixGoalEndsExitFull p z x) (out : ¬ InDisc (p a) (p b) x) :
    p b 0 - p a 0 < 112 * (x 0 - p a 0) ∧ p b 0 - p a 0 < 112 * (p b 0 - x 0) ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 0 < x 0 ∧ x 0 < p l 0 := by
  have hab := fiveQuiet_lt H
  obtain ⟨k, l, lv, kl, -, -, ox, dp⟩ := F
  have col0 : ∀ i, p a 0 ≤ p i 0 ∧ p i 0 ≤ p b 0 := fun i => by
    by_cases ia : i = a
    · rw [ia]; exact ⟨le_rfl, hab.le⟩
    by_cases ib : i = b
    · rw [ib]; exact ⟨hab.le, le_rfl⟩
    obtain ⟨h1, h2⟩ := fiveQuiet_strict H (fiveQuiet_inner.2 ⟨ia, ib⟩)
    exact ⟨h1.le, h2.le⟩
  have kb : k ≠ b := fun e => by have := (col0 l).2; rw [e] at kl; linarith
  have la : l ≠ a := fun e => by have := (col0 k).1; rw [e] at kl; linarith
  have both : ¬ (k = a ∧ l = b) := fun ⟨e, e'⟩ => out (by rw [e, e'] at ox; exact le_of_eq ox)
  have ka : k ≠ a := fun e => both ⟨e, by
    by_contra lb
    have := H.low l la lb
    rw [← lv, e] at this; exact lt_irrefl _ this⟩
  have lb : l ≠ b := fun e => by
    have := H.low k ka kb
    rw [lv, e, H.lev] at this; exact lt_irrefl _ this
  have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨ka, kb⟩
  have hl : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨la, lb⟩
  have ox' := (onCirc_iff kl).1 ox
  unfold radius at dp
  rw [abs_of_pos (by linarith)] at dp
  have m0 : 0 < p k 1 - x 1 := by linarith
  have pr : 0 < (x 0 - p k 0) * (p l 0 - x 0) := by nlinarith
  obtain ⟨f0, g0⟩ : 0 < x 0 - p k 0 ∧ 0 < p l 0 - x 0 := by
    rcases mul_pos_iff.1 pr with h | ⟨h1, h2⟩
    · exact h
    · linarith
  have sq : (p l 0 - p k 0) ^ 2 ≤ 9 * ((x 0 - p k 0) * (p l 0 - x 0)) := by nlinarith
  have s1 : 1 / 7 * (x 0 - p k 0) ≤ p l 0 - x 0 := by nlinarith
  have s2 : 1 / 7 * (p l 0 - x 0) ≤ x 0 - p k 0 := by nlinarith
  obtain ⟨k0, -⟩ := fiveQuiet_strict H hk
  obtain ⟨-, l0⟩ := fiveQuiet_strict H hl
  have kt := (fiveQuiet_low H hk).le
  have hy : InDisc (p k) (p l) x := le_of_eq ox
  refine ⟨?_, ?_, k, hk, l, hl, by linarith, by linarith⟩
  · by_cases mid : 3 * (p b 0 - p a 0) ≤ 2 * ((p b 0 - x 0) + (p b 0 - p k 0))
    · have := sixGoalEndsExit_farLeft (by linarith) (by linarith) k0.le (by linarith) kt (all k hk) hy (by linarith) out mid s2
      linarith
    · linarith
  · by_cases mid : 3 * (p b 0 - p a 0) ≤ 2 * ((x 0 - p a 0) + (p l 0 - p a 0))
    · have := sixGoalEndsExit_farRight (by linarith) (by linarith) l0.le (by linarith) lv kt (all l hl) hy (by linarith) out mid s1
      linarith
    · linarith

/-! ## Who leaves the disc after a way out -/

/-- **Who leaves the disc in one round from an old place**, with at most four robots between the ends `a`, `b`.  `A`, `B` are places of the ends before, at most a quarter as far apart, and `z` stands in the disc over `A`, `B`.  All are in the disc and `z` lands
outside.  Then `z` sees neither end; and it makes a long move and lands more than `W / 112` from the column of each end, or some robot between the ends is not between the columns of `A` and `B`. -/
theorem sixGoalEndsExit_old {τ : Set (Fin n)} {s : Fin n → ℝ} {A B : P} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (AB : A 0 < B 0)
    (h1 : p a 0 ≤ A 0) (h2 : B 0 ≤ p b 0) (lev : p a 1 = A 1) (W : 4 * (B 0 - A 0) ≤ p b 0 - p a 0) (all : ∀ y ∈ fiveQuietInner a b, InDisc (p a) (p b) (p y)) (hz : z ∈ fiveQuietInner a b) (old : InDisc A B (p z))
    (out : ¬ InDisc (p a) (p b) (step5 χ n m col τ s p z)) :
    ¬ SeesOpaque p z a ∧ ¬ SeesOpaque p z b ∧ ((SixGoalEndsExitFull p z (step5 χ n m col τ s p z) ∧ p b 0 - p a 0 < 112 * (step5 χ n m col τ s p z 0 - p a 0) ∧ p b 0 - p a 0 < 112 * (p b 0 - step5 χ n m col τ s p z 0)) ∨
      ∃ k ∈ fiveQuietInner a b, p k 0 < A 0 ∨ B 0 < p k 0) := by
  have sh := sixGoalEndsEpochs_shallow AB (sixGoalEndsEpochs_nearOf AB old) lev W
  by_cases so : SeesOpaque p z a ∨ SeesOpaque p z b
  · have := (sixGoalEndsEpochs_exitSeen hχ hp hs H hz so (all z hz) (fun k hk _ => all k hk) out).1
    linarith
  obtain ⟨na, nb⟩ := not_or.1 so
  refine ⟨na, nb, ?_⟩
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h]; exact all z hz)
  have K := FiveMirror.kind_step (m := m) (col := col) (τ := τ) hχ hp hs z
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  obtain ⟨k, hk, l, hl, V, g, -⟩ := sixGoalEndsEpochs_exitBlind hχ hp hs H four hz na nb hm out
  obtain ⟨k', r', h, h', S⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp H hs za zb na nb hm
  generalize step5 χ n m col τ s p z = x at *
  have ne0 : ∀ {i j : Fin n}, p i 0 < p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have ne1 : ∀ {i j : Fin n}, p i 1 < p j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have inn : ∀ {i}, SeesOpaque p z i → i ∈ fiveQuietInner a b := fun hi => fiveQuiet_inner.2 ⟨fun e => na (e ▸ hi), fun e => nb (e ▸ hi)⟩
  have ch : p h 0 < p z 0 := by linarith [S.ch]
  have ch' : p z 0 < p h' 0 := by linarith [S.ch']
  have ck := V.ck
  have cl := V.cl
  have lv := V.lev
  -- the move is short or long
  have kinds : SixGoalEndsExitFull p z x ∨ ∀ i, p i 0 ≠ p z 0 → |x 0 - p z 0| < |p i 0 - p z 0| / 3 := by
    rcases K with e | ⟨o, -⟩ | ⟨o, -⟩ | ⟨-, sh, -⟩ | ⟨k', l', lv', lt', on, si, -, ox, -, -, dp, -⟩
    · exact absurd e hm
    · rcases o k (ne0 ck) with o | ⟨o, -⟩ <;> linarith
    · rcases o l (ne0 cl).symm with o | ⟨o, -⟩ <;> linarith
    · exact Or.inr sh
    · exact Or.inl ⟨k', l', lv', lt', on, si, ox, dp⟩
  refine kinds.imp (fun F => ⟨F, (sixGoalEndsExit_long H all F out).1, (sixGoalEndsExit_long H all F out).2.1⟩) fun short => ?_
  by_contra no
  push Not at no
  have sk := short k ck.ne
  have sl := short l cl.ne'
  rw [abs_of_neg (sub_neg.2 ck)] at sk
  rw [abs_of_pos (sub_pos.2 cl)] at sl
  have fin : InDisc (p k) (p l) x → False := fun d => out
    (sixGoalEndsExit_place h1 h2 lev W old (no k hk).1 ck cl (no l hl).2 lv g (by rw [← lev]; exact (fiveQuiet_low H hk).le) (all k hk) (all l hl) d (by linarith) (by linarith))
  rcases V.kind with e | ⟨-, -, g3⟩
  · exact g.ne e
  rcases g3 with g3 | ⟨v, vz, sv, v0, v1⟩ | ⟨v, w, sv, sw, v1, w1, v0, w0⟩
  · exact fin g3
  · rcases V.sink g ⟨v, vz, sv, v0, v1⟩ with g3 | -
    · exact fin g3
    have hkh : h = k := by
      by_contra e
      exact sixGoalCircle_five four hz hk hl (inn sv) (inn S.sh) (ne0 ck).symm (ne0 cl) vz.symm (ne1 S.lh) (ne0 (ck.trans cl)) (ne1 (v1.trans g)).symm (Ne.symm e) (ne0 (by rw [v0]; exact cl)).symm (ne0 (ch.trans cl)).symm (ne1 (v1.trans S.lh))
    have hlh : h' = l := by
      by_contra e
      exact sixGoalCircle_five four hz hk hl (inn sv) (inn S.sh') (ne0 ck).symm (ne0 cl) vz.symm (ne1 S.lh') (ne0 (ck.trans cl)) (ne1 (v1.trans g)).symm (ne0 (ck.trans ch')) (ne0 (by rw [v0]; exact cl)).symm (Ne.symm e) (ne1 (v1.trans S.lh'))
    have := (sixGoalEndsEpochs_stackDeep H hz ⟨hkh ▸ S.B, hlh ▸ S.B', v, inn sv, sv, v0, v1⟩ V (all z hz) (fun y hy _ => all y hy) out).1
    linarith
  · exact sixGoalCircle_five four hz hk hl (inn sv) (inn sw) (ne0 ck).symm (ne0 cl) (ne0 v0).symm (ne0 w0) (ne0 (ck.trans cl)) (ne1 (by rw [v1]; exact g)).symm (ne0 (ck.trans w0)) (ne0 (v0.trans cl)).symm
      (ne1 (by rw [w1, ← lv]; exact g)).symm (ne0 (v0.trans w0))

/-- **After a way out a robot that was in the old disc and has rested since does not leave the disc by a short move**, with at most four robots between the ends, as long as all of them are between the old columns of the ends.  In round `r` an end goes out and no end
goes in; later, in round `v`, the ends are still at the same places, all are in the disc, and `z`, at rest since and in the old disc, lands outside.  Then `z` sees neither end; and it makes a long move and lands more than `W / 112` from the column of each end, or somebody between
the ends is outside the old columns of the ends. -/
theorem sixGoalEndsExit_rested (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) {v : ℕ}
    (H' : Pair (-1) (c v) a b) (ra : c v a = c (r + 1) a) (rb : c v b = c (r + 1) b) (all : ∀ y ∈ fiveQuietInner a b, InDisc (c v a) (c v b) (c v y)) (hz : z ∈ fiveQuietInner a b) (rz : c v z = c (r + 1) z)
    (old : InDisc (c r a) (c r b) (c (r + 1) z)) (out : ¬ InDisc (c v a) (c v b) (c (v + 1) z)) :
    ¬ SeesOpaque (c v) z a ∧ ¬ SeesOpaque (c v) z b ∧ ((SixGoalEndsExitFull (c v) z (c (v + 1) z) ∧ c v b 0 - c v a 0 < 112 * (c (v + 1) z 0 - c v a 0) ∧ c v b 0 - c v a 0 < 112 * (c v b 0 - c (v + 1) z 0)) ∨
      ∃ k ∈ fiveQuietInner a b, c v k 0 < c r a 0 ∨ c r b 0 < c v k 0) := by
  obtain ⟨-, h1, h2, lev, W⟩ := sixGoalEndsEpochs_ends hχ hr H D
  obtain ⟨s, hs, es⟩ := hr.step v
  rw [es] at out ⊢
  exact sixGoalEndsExit_old hχ (hr.inj v) hs H' four (fiveQuiet_lt H) (by rw [ra]; exact h1) (by rw [rb]; exact h2) (by rw [ra]; exact lev) (by rw [ra, rb]; exact W M) all hz (by rw [rz]; exact old) out

/-- **Close to one end no robot at rest leaves the disc**: as `sixGoalEndsExit_rested`; if all robots between the ends are between the old columns of the ends and within `W / 112` of the column of one end, `z` lands in the disc. -/
theorem sixGoalEndsExit_cluster (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) {v : ℕ}
    (H' : Pair (-1) (c v) a b) (ra : c v a = c (r + 1) a) (rb : c v b = c (r + 1) b) (all : ∀ y ∈ fiveQuietInner a b, InDisc (c v a) (c v b) (c v y)) (hz : z ∈ fiveQuietInner a b) (rz : c v z = c (r + 1) z)
    (old : InDisc (c r a) (c r b) (c (r + 1) z)) (cols : ∀ k ∈ fiveQuietInner a b, c r a 0 ≤ c v k 0 ∧ c v k 0 ≤ c r b 0)
    (side : (∀ k ∈ fiveQuietInner a b, 112 * (c v k 0 - c v a 0) ≤ c v b 0 - c v a 0) ∨ ∀ k ∈ fiveQuietInner a b, 112 * (c v b 0 - c v k 0) ≤ c v b 0 - c v a 0) : InDisc (c v a) (c v b) (c (v + 1) z) := by
  by_contra out
  obtain ⟨-, -, ⟨F, -, -⟩ | ⟨k, hk, h⟩⟩ := sixGoalEndsExit_rested hχ hr four H D M H' ra rb all hz rz old out
  · obtain ⟨h1, h2, k, hk, l, hl, h3, h4⟩ := sixGoalEndsExit_long H' all F out
    rcases side with h | h
    · linarith [h l hl]
    · linarith [h k hk]
  · rcases h with h | h
    · linarith [(cols k hk).1]
    · linarith [(cols k hk).2]

/-! ## Epochs with a way out while the robots between the ends rest -/

/-- Real numbers for `sixGoalEndsExit_legal`: a place at `j / k` of the radius from the middle of the circle, `j < k ≤ N`, is not close to the column of an end; `x`, `y` are its distances to them and `d` is its depth. -/
theorem sixGoalEndsExit_legalReal {x y d N : ℝ} {j k : ℕ} (x0 : 0 < x) (y0 : 0 < y) (jk : j < k) (kN : (k : ℝ) ≤ N) (h : ((x - y) / 2) ^ 2 + d ^ 2 = ((j : ℝ) / k) ^ 2 * ((x + y) / 2) ^ 2) :
    x + y ≤ 4 * N * x ∧ x + y ≤ 4 * N * y := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le j).trans_lt jk
  have N0 : 0 < N := k0.trans_le kN
  have jk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast jk
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have q0 : 0 ≤ (j : ℝ) / k := by positivity
  have q1 : (j : ℝ) / k + 1 / N ≤ 1 := by
    have i1 : 1 / N ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le k0 kN
    have i2 : (j : ℝ) / k + 1 / k ≤ 1 := by rw [← add_div]; exact (div_le_one k0).2 jk'
    linarith
  have N1 : 0 < 1 / N := by positivity
  have q2 : ((j : ℝ) / k) ^ 2 ≤ 1 - 1 / N := by nlinarith
  have W0 : 0 < x + y := by linarith
  have h1 : 1 / N * ((x + y) / 2) ^ 2 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right q2 (sq_nonneg ((x + y) / 2)), sq_nonneg d]
  have h2 : (x + y) ^ 2 ≤ 4 * N * (x * y) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * N by linarith)
    have e : 4 * N * (1 / N * ((x + y) / 2) ^ 2) = (x + y) ^ 2 := by field_simp; ring
    linarith
  have xy := mul_pos N0 (mul_pos x0 x0)
  have yy := mul_pos N0 (mul_pos y0 y0)
  constructor
  · refine le_of_mul_le_mul_right ?_ W0
    nlinarith
  · refine le_of_mul_le_mul_right ?_ W0
    nlinarith

/-- **An active robot inside the disc that sees both ends and rests is not close to the column of an end**, for every number `n` of robots: it has a legal view, so it is at `j / k` of the radius from the middle, with `k ≤ n`; hence both its distances to the
columns of the ends are at least the distance of the ends divided by `4 n`. -/
theorem sixGoalEndsExit_legal {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : z ∈ τ) (hz : z ∈ fiveQuietInner a b)
    (sa : SeesOpaque p z a) (sb : SeesOpaque p z b) (hD : InDisc (p a) (p b) (p z)) (hC : ¬ OnCirc (p a) (p b) (p z)) (hr : step5 χ n m col τ s p z = p z) :
    p b 0 - p a 0 ≤ 4 * n * (p z 0 - p a 0) ∧ p b 0 - p a 0 ≤ 4 * n * (p b 0 - p z 0) := by
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hz
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) = fl (s z) p z := by
    rw [← Program.flip_flip (hs z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)), ← e1, hr]
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs z)
  have hq := fl_inj (hs z) hp
  have ja : z ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : z ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have sa' : SeesOpaque p z a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p z b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y', OnCirc (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y') ↔ OnCirc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs z)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y', InDisc (fl (s z) p a') (fl (s z) p b') (Program.flip (s z) y') ↔ InDisc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveQuiet_disc_flip (hs z)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have nC : ¬ OnCirc (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) := fun h => hC ((cv _).1 h)
  obtain ⟨-, -, L⟩ := (loose5_iff (col := col) B hq low hχ ⟨ja, jb, low z ja jb, nC⟩ ((sv a').2 sa') ((sv b').2 sb') ((dv _).2 hD)).1 hx
  have nO : ¬ OnC (Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p z)) := fun h => nC ((unit_onC B.lt).1 h)
  have eme : (chart (viewAt (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) (globalView col (fl (s z) p) z))).me = Program.unit (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) :=
    ite_eq_right fun h => nO h.1
  have kn : (chart (viewAt (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) (globalView col (fl (s z) p) z))).k ≤ n := by
    rw [chart_k]
    refine Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)))
    simp
  have me := L.2.1
  unfold Revised.View.MeOK at me
  rw [eme] at me
  rcases me with h | ⟨h, -⟩ | ⟨-, j, -, jk, h⟩
  · exact absurd h.1 nO
  · exact absurd h nO
  generalize (chart (viewAt (fl (s z) p a') (fl (s z) p b') (fl (s z) p z) (globalView col (fl (s z) p) z))).k = k at *
  have hR := radius_pos' B.lt
  have x1 := B.left z ja
  have x2 := B.right z jb
  have R := sixGoalEndsExit_legalReal (x := fl (s z) p z 0 - fl (s z) p a' 0) (y := fl (s z) p b' 0 - fl (s z) p z 0) (d := fl (s z) p z 1 - fl (s z) p a' 1) (N := n) (by linarith) (by linarith) jk (by exact_mod_cast kn) (by
    have e : radius (fl (s z) p a') (fl (s z) p b') = (fl (s z) p z 0 - fl (s z) p a' 0 + (fl (s z) p b' 0 - fl (s z) p z 0)) / 2 := by
      unfold radius; rw [abs_of_pos (by linarith [B.lt])]; ring
    rw [← h, ← e]
    unfold Program.unit midX
    simp only
    field_simp
    ring)
  simp only [k0, flip_zero'] at R x1 x2
  rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at R <;> rw [h1] at x1 <;> rw [h2] at x2 <;> rcases hs z with h3 | h3 <;> rw [h3] at R x1 x2
  · linarith [fiveQuiet_lt H]
  · exact ⟨by linarith [R.2], by linarith [R.1]⟩
  · exact ⟨by linarith [R.1], by linarith [R.2]⟩
  · linarith [fiveQuiet_lt H]

/-- **A highest robot between the ends sees both ends.** -/
theorem sixGoalEndsExit_top (H : Pair (-1) p a b) (hz : z ∈ fiveQuietInner a b) (top : ∀ y ∈ fiveQuietInner a b, p y 1 ≤ p z 1) : SeesOpaque p z a ∧ SeesOpaque p z b := by
  have low := fiveQuiet_low H hz
  have key : ∀ e, p e 1 = p a 1 → SeesOpaque p z e := fun e he => Distinct.sees_of fun l lz le t t0 t1 _ e1 => by
    rw [he] at e1
    have h1 : p z 1 < p l 1 := by nlinarith
    have h2 : p l 1 < p a 1 := by nlinarith
    have la : l ≠ a := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have lb : l ≠ b := fun h => by rw [h, H.lev] at h2; exact lt_irrefl _ h2
    exact absurd (top l (fiveQuiet_inner.2 ⟨la, lb⟩)) (not_le.2 h1)
  exact ⟨key a rfl, key b H.lev⟩

/-- **While the robots between the ends rest and no end goes in**, from round `u` to round `T`: the `Pair` stays, the ends only go out, on their level, and no open pair is added. -/
theorem sixGoalEndsExit_still (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)))
    (S : ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, c (r + 1) z = c r z) : ∀ r, u ≤ r → r ≤ T →
    Pair (-1) (c r) a b ∧ c r a 0 ≤ c u a 0 ∧ c u b 0 ≤ c r b 0 ∧ c r a 1 = c u a 1 ∧ (∀ z ∈ fiveQuietInner a b, c r z = c u z) ∧ sixGoalEndsMoveOpen (c r) a b ⊆ sixGoalEndsMoveOpen (c u) a b := by
  intro r ur
  induction r, ur using Nat.le_induction with
  | base => exact fun _ => ⟨H, le_rfl, le_rfl, rfl, fun _ _ => rfl, Finset.Subset.refl _⟩
  | succ r ur ih =>
    intro rT
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := ih (by omega)
    obtain ⟨P', k1, k2, k3, -⟩ := sixGoalEndsEpochs_ends hχ hr P (D r ur rT)
    exact ⟨P', k1.trans h1, h2.trans k2, k3.trans h3, fun z hz => (S r ur rT z hz).trans (h4 z hz),
      fun x hx => h5 (sixGoalEndsMove_openNext hχ hr P (D r ur rT) hx (S r ur rT _ (sixGoalEndsMove_openMem.1 hx).2.1))⟩

/-- **One end alone does not go out for long**, with at most 15 robots, while the robots between the ends rest and no end goes in: if the end `f` is active in round `s` and never moves, the other end does not move in three later rounds, with every robot active once more after them.
A highest robot between the ends sees `f`, so it is in the disc from round `s` on; after the first move it is strictly inside, and after the third one it is too close to the column of `f` to rest. -/
theorem sixGoalEndsExit_oneSide (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (H : Pair (-1) (c u) a b) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)))
    (S : ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, c (r + 1) z = c r z) {f : Fin n} (hf : f = a ∨ f = b) (F : ∀ r, u ≤ r → r < T → c (r + 1) f = c r f) {s r₁ r₂ r₃ : ℕ}
    (us : u ≤ s) (s1 : s ≤ r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3 : r₃ < T) (act : f ∈ σ s) (again : ∀ i, ∃ v, r₃ < v ∧ v < T ∧ i ∈ σ v)
    (M₁ : SixGoalEndsMoveRound (c r₁) (c (r₁ + 1))) (M₂ : SixGoalEndsMoveRound (c r₂) (c (r₂ + 1))) (M₃ : SixGoalEndsMoveRound (c r₃) (c (r₃ + 1))) : False := by
  have St := fun {u'} (h : u ≤ u') (hT : u' ≤ T) => sixGoalEndsExit_still hχ hr (sixGoalEndsExit_still hχ hr H D S u' h hT).1 (fun r h1 h2 => D r (h.trans h1) h2) fun r h1 h2 => S r (h.trans h1) h2
  have Pr := fun r (h : u ≤ r) (hT : r ≤ T) => (sixGoalEndsExit_still hχ hr H D S r h hT).1
  obtain ⟨y, hy, -⟩ := sixGoalEndsEpochs_needOut hχ hr (Pr r₁ (by omega) (by omega)) (D r₁ (by omega) (by omega)) M₁
  obtain ⟨z, hz, top⟩ := Finset.exists_max_image (fiveQuietInner a b) (fun i => c u i 1) ⟨y, hy⟩
  have sees : ∀ r, u ≤ r → r ≤ T → SeesOpaque (c r) z a ∧ SeesOpaque (c r) z b := fun r h1 h2 => by
    have K := sixGoalEndsExit_still hχ hr H D S r h1 h2
    exact sixGoalEndsExit_top K.1 hz fun i hi => by rw [K.2.2.2.2.1 i hi, K.2.2.2.2.1 z hz]; exact top i hi
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  -- `z` is in the disc in round `s`
  have Ps := Pr s us (by omega)
  have Ds : (c s z 1 - c s a 1) ^ 2 ≤ (c s z 0 - c s a 0) * (c s b 0 - c s z 0) := by
    by_contra out
    have ss := sees s us (by omega)
    have fr := F s us (by omega)
    rcases hf with rfl | rfl
    · have := (sixGoalEndsMove_outIff hχ hr Ps).2 ⟨act, z, za, zb, StageInside.sees_symm ss.1, out⟩
      rw [fr] at this; exact lt_irrefl _ this
    · have := (sixGoalEndsMove_outIff hχ hr (fiveSettledRun_right Ps)).2 ⟨act, z, zb, za, StageInside.sees_symm ss.2, fun h => out (by unfold Cap at h; rw [Ps.lev] at h; linarith)⟩
      rw [fr] at this; exact lt_irrefl _ this
  obtain ⟨v, v3, vT, hv⟩ := again z
  have P1 := Pr r₁ (by omega) (by omega)
  have Pv := Pr v (by omega) (by omega)
  obtain ⟨-, a1, b1, l1, z1, -⟩ := St us (by omega) r₁ s1 (by omega)
  have w1 := (sixGoalEndsEpochs_ends hχ hr P1 (D r₁ (by omega) (by omega))).2.2.2.2 M₁
  obtain ⟨-, a2, b2, l2, z2, -⟩ := St (u' := r₁) (by omega) (by omega) (r₁ + 1) (by omega) (by omega)
  obtain ⟨-, a3, b3, l3, z3, -⟩ := St (u' := r₁ + 1) (by omega) (by omega) r₂ (by omega) (by omega)
  have w2 := (sixGoalEndsEpochs_ends hχ hr (Pr r₂ (by omega) (by omega)) (D r₂ (by omega) (by omega))).2.2.2.2 M₂
  obtain ⟨-, a4, b4, l4, z4, -⟩ := St (u' := r₂ + 1) (by omega) (by omega) r₃ (by omega) (by omega)
  have w3 := (sixGoalEndsEpochs_ends hχ hr (Pr r₃ (by omega) (by omega)) (D r₃ (by omega) (by omega))).2.2.2.2 M₃
  obtain ⟨-, a5, b5, l5, z5, -⟩ := St (u' := r₃ + 1) (by omega) (by omega) v (by omega) (by omega)
  obtain ⟨-, a6, b6, l6, z6, -⟩ := St (u' := r₁) (by omega) (by omega) v (by omega) (by omega)
  have z1 := z1 z hz
  have z6 := z6 z hz
  obtain ⟨x0, y0⟩ := fiveQuiet_strict P1 hz
  have wide : 64 * (c r₁ b 0 - c r₁ a 0) ≤ c v b 0 - c v a 0 := by linarith
  have strict : (c v z 1 - c v a 1) ^ 2 < (c v z 0 - c v a 0) * (c v b 0 - c v z 0) := by
    rw [z6, l6, z1, l1]
    refine Ds.trans_lt ?_
    rw [← z1]
    have i1 : (c r₁ z 0 - c s a 0) * (c s b 0 - c r₁ z 0) ≤ (c r₁ z 0 - c r₁ a 0) * (c r₁ b 0 - c r₁ z 0) := by
      have Q := fiveQuiet_strict Ps hz
      rw [← z1] at Q
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    refine i1.trans_lt ?_
    rcases lt_or_ge (c v a 0) (c r₁ a 0) with h | h
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 y0), mul_nonneg (show 0 ≤ c r₁ z 0 - c v a 0 by linarith) (sub_nonneg.2 b6)]
    · have h' : c r₁ b 0 < c v b 0 := by linarith
      nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 x0), mul_nonneg (show 0 ≤ c v b 0 - c r₁ z 0 by linarith) (sub_nonneg.2 a6)]
  have lt := fiveQuiet_lt Pv
  obtain ⟨s', hs', es⟩ := hr.step v
  have rest := S v (by omega) vT z hz
  rw [es] at rest
  have sv := sees v (by omega) (by omega)
  have G := sixGoalEndsExit_legal hχ (hr.inj v) Pv hs' hv hz sv.1 sv.2 ((inDisc_iff lt).2 strict.le) (fun h => strict.ne ((onCirc_iff lt).1 h)) rest
  -- the distance of `z` to `f` has not changed since round `r₁`
  have ff : ∀ r, u ≤ r → r ≤ T → c r f = c u f := fun r ur => by
    induction r, ur using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r ur ih => exact fun h => (F r ur h).trans (ih (by omega))
  have f1 : c v f = c r₁ f := (ff v (by omega) (by omega)).trans (ff r₁ (by omega) (by omega)).symm
  have n15 : (n : ℝ) ≤ 15 := by exact_mod_cast hn
  rw [z6] at G
  rcases hf with rfl | rfl
  · have := mul_le_mul_of_nonneg_right n15 (sub_pos.2 x0).le
    have g := G.1
    rw [f1] at g wide
    linarith
  · have := mul_le_mul_of_nonneg_right n15 (sub_pos.2 y0).le
    have g := G.2
    rw [f1] at g wide
    linarith

/-- **If both ends go out, the number of open pairs goes down**, for every number of robots, while the robots between the ends rest and no end goes in: `e` moves in round `r` and the other end `f` in the same round or later. -/
theorem sixGoalEndsExit_drop (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1)))
    (S : ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, c (r + 1) z = c r z) {e f : Fin n} (ef : (e = a ∧ f = b) ∨ (e = b ∧ f = a)) {r r' : ℕ} (ur : u ≤ r) (rr : r ≤ r') (rT : r' < T)
    (Me : c (r + 1) e ≠ c r e) (Mf : c (r' + 1) f ≠ c r' f) : (sixGoalEndsMoveOpen (c T) a b).card < (sixGoalEndsMoveOpen (c u) a b).card := by
  have St := fun {u'} (h : u ≤ u') (hT : u' ≤ T) => sixGoalEndsExit_still hχ hr (sixGoalEndsExit_still hχ hr H D S u' h hT).1 (fun r h1 h2 => D r (h.trans h1) h2) fun r h1 h2 => S r (h.trans h1) h2
  obtain ⟨Pu, -, -, -, -, Ou⟩ := sixGoalEndsExit_still hχ hr H D S r ur (by omega)
  obtain ⟨P', a1, b1, l1, z1, -⟩ := St ur (by omega) r' rr (by omega)
  obtain ⟨P2, a2, b2, l2, -⟩ := sixGoalEndsEpochs_ends hχ hr P' (D r' (by omega) rT)
  have OT := (St (u' := r' + 1) (by omega) (by omega) T (by omega) le_rfl).2.2.2.2.2
  obtain ⟨-, ea, eb, -⟩ := sixGoalEndsEpochs_ends hχ hr Pu (D r ur (by omega))
  -- `e` sees somebody outside
  obtain ⟨j, hj, sj, out⟩ : ∃ j ∈ fiveQuietInner a b, SeesOpaque (c r) e j ∧ ¬ InDisc (c r a) (c r b) (c r j) := by
    have lt := fiveQuiet_lt Pu
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases fiveBills_end hχ hr Pu (by linarith) with h | ⟨-, h, -⟩
      · exact absurd h Me
      obtain ⟨-, j, j1, j2, sj, o⟩ := (sixGoalEndsMove_outIff hχ hr Pu).1 (by linarith [fiveFarWidth_pos Pu])
      exact ⟨j, fiveQuiet_inner.2 ⟨j1, j2⟩, sj, fun h => o ((inDisc_iff lt).1 h)⟩
    · have Q := fiveSettledRun_right Pu
      rcases fiveBills_end hχ hr Q (by linarith) with h | ⟨-, h, -⟩
      · exact absurd h Me
      obtain ⟨-, j, j1, j2, sj, o⟩ := (sixGoalEndsMove_outIff hχ hr Q).1 (by linarith [fiveFarWidth_pos Q])
      refine ⟨j, fiveQuiet_inner.2 ⟨j2, j1⟩, sj, fun h => o ?_⟩
      have h := (inDisc_iff lt).1 h
      unfold Cap; rw [Pu.lev]; linarith
  by_cases op : (e, j) ∈ sixGoalEndsMoveOpen (c r) a b
  · have h1 := sixGoalEndsMove_openDrop hχ hr Pu (D r ur (by omega)) (S r ur (by omega)) Me op sj
    have h2 := Finset.card_le_card (St (u' := r + 1) (by omega) (by omega) T (by omega) le_rfl).2.2.2.2.2
    exact (h2.trans_lt h1).trans_le (Finset.card_le_card Ou)
  have he : e = a ∨ e = b := ef.imp And.left And.left
  have hf : f = a ∨ f = b := ef.symm.imp And.right And.right
  have se : FiveOutsideSettled (c r) e j := by
    by_contra h; exact op (sixGoalEndsMove_openMem.2 ⟨he, hj, h⟩)
  have of : (f, j) ∈ sixGoalEndsMoveOpen (c r) a b := sixGoalEndsMove_openMem.2 ⟨hf, hj, fun sf => out (by
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fiveOutside_both Pu hj se sf
    · exact fiveOutside_both Pu hj sf se)⟩
  refine Finset.card_lt_card ⟨OT.trans ((fun x hx => ?_ : sixGoalEndsMoveOpen (c (r' + 1)) a b ⊆ _)), fun K => (sixGoalEndsMove_openMem.1 (OT (K (Ou of)))).2.2 ?_⟩
  · exact (sixGoalEndsExit_still hχ hr H D S (r' + 1) (by omega) (by omega)).2.2.2.2.2 hx
  obtain ⟨j0, j1⟩ := fiveQuiet_strict Pu hj
  have zz : c (r' + 1) j = c r j := (S r' (by omega) rT j hj).trans (z1 j hj)
  have lv := P2.lev
  have lv' := Pu.lev
  unfold FiveOutsideSettled at se ⊢
  show 3 * (c (r' + 1) f 1 - c (r' + 1) j 1) ≤ |c (r' + 1) f 0 - c (r' + 1) j 0|
  rw [zz]
  rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases fiveBills_end hχ hr (fiveSettledRun_right P') (by linarith) with h | ⟨-, h, -⟩
    · exact absurd h Mf
    unfold fiveFarWidth at h
    rw [abs_of_neg (by linarith)] at se
    rw [abs_of_pos (by linarith), lv, l2, l1]
    linarith
  · rcases fiveBills_end hχ hr P' (by linarith) with h | ⟨-, h, -⟩
    · exact absurd h Mf
    unfold fiveFarWidth at h
    rw [abs_of_pos (by linarith)] at se
    rw [abs_of_neg (by linarith), l2, l1]
    linarith

/-- An end moves in the epoch `i`. -/
def SixGoalEndsExitBusy (c : ℕ → Config n) (t : ℕ → ℕ) (i : ℕ) : Prop := ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ SixGoalEndsMoveRound (c r) (c (r + 1))

/-- Some robot between the ends moves in the epoch `i`. -/
def SixGoalEndsExitInner (c : ℕ → Config n) (t : ℕ → ℕ) (a b : Fin n) (i : ℕ) : Prop := ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ ∃ z ∈ fiveQuietInner a b, c (r + 1) z ≠ c r z

variable {t : ℕ → ℕ} {N : ℕ}

theorem sixGoalEndsExit_mono (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) {i k : ℕ} (ik : i ≤ k) (kN : k ≤ N) : t i ≤ t k := by
  induction k, ik using Nat.le_induction with
  | base => exact le_rfl
  | succ k ik ih => exact (ih (by omega)).trans (hE k (by omega)).1

/-- **Five epochs with a way out cost an open pair**, while the robots between the ends rest and no end goes in; at most 15 robots.  The five epochs need not be consecutive. -/
theorem sixGoalEndsExit_five (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) {lo i₀ i₁ i₂ i₃ i₄ : ℕ} (h0 : lo ≤ i₀) (h1 : i₀ < i₁) (h2 : i₁ < i₂) (h3 : i₂ < i₃)
    (h4 : i₃ < i₄) (h5 : i₄ < N) (H : Pair (-1) (c (t lo)) a b) (D : ∀ r, t lo ≤ r → r < t (i₄ + 1) → ¬ Departure (c r) (c (r + 1)))
    (S : ∀ r, t lo ≤ r → r < t (i₄ + 1) → ∀ z ∈ fiveQuietInner a b, c (r + 1) z = c r z) (B₀ : SixGoalEndsExitBusy c t i₀) (B₁ : SixGoalEndsExitBusy c t i₁) (B₂ : SixGoalEndsExitBusy c t i₂)
    (B₃ : SixGoalEndsExitBusy c t i₃) : (sixGoalEndsMoveOpen (c (t (i₄ + 1))) a b).card < (sixGoalEndsMoveOpen (c (t lo)) a b).card := by
  by_contra no
  have mono := fun {i k : ℕ} (ik : i ≤ k) (kN : k ≤ N) => sixGoalEndsExit_mono hE ik kN
  obtain ⟨r₀, a0, b0, M₀⟩ := B₀
  obtain ⟨r₁, a1, b1, M₁⟩ := B₁
  obtain ⟨r₂, a2, b2, M₂⟩ := B₂
  obtain ⟨r₃, a3, b3, M₃⟩ := B₃
  have m0 := mono h0 (by omega)
  have m1 := mono (show i₀ + 1 ≤ i₁ from h1) (by omega)
  have m2 := mono (show i₁ + 1 ≤ i₂ from h2) (by omega)
  have m3 := mono (show i₂ + 1 ≤ i₃ from h3) (by omega)
  have m4 := mono (show i₃ + 1 ≤ i₄ from h4) (by omega)
  have m5 := mono (show i₄ ≤ i₄ + 1 by omega) (by omega)
  have key : ∀ e f, ((e = a ∧ f = b) ∨ (e = b ∧ f = a)) → c (r₀ + 1) e ≠ c r₀ e → False := fun e f ef Me => by
    have F : ∀ r, t lo ≤ r → r < t (i₄ + 1) → c (r + 1) f = c r f := fun r q1 q2 => by
      by_contra Mf
      rcases le_total r₀ r with h | h
      · exact no (sixGoalEndsExit_drop hχ hr H D S ef (by omega) h q2 Me Mf)
      · exact no (sixGoalEndsExit_drop hχ hr H D S (e := f) (f := e) (ef.symm.imp And.symm And.symm) q1 h (by omega) Mf Me)
    obtain ⟨s, s1, s2, hs⟩ := (hE i₀ (by omega)).2 f
    refine sixGoalEndsExit_oneSide hχ hr hn H D S (ef.symm.imp And.right And.right) F (s := s) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (by omega) (by omega) (by omega) (by omega) (by omega) hs (fun i => ?_) M₁ M₂ M₃
    obtain ⟨v, v1, v2, hv⟩ := (hE i₄ h5).2 i
    exact ⟨v, by omega, v2, hv⟩
  rcases (sixGoalEndsMove_who (sixGoalEndsExit_still hχ hr H D S r₀ (by omega) (by omega)).1).1 M₀ with h | h
  · exact key a b (Or.inl ⟨rfl, rfl⟩) h
  · exact key b a (Or.inr ⟨rfl, rfl⟩) h

/-- **The epochs with a way out while the robots between the ends rest are bounded**: from a `Pair` at the start of the epoch `lo`, as long as no end goes in and nobody between the ends moves, an end moves in at most `10 k + 4` of the epochs, `k` the number of robots between the ends;
at most 15 robots. -/
theorem sixGoalEndsExit_restCount (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) {lo : ℕ} (H : Pair (-1) (c (t lo)) a b)
    (D : ∀ r, t lo ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) (S : ∀ r, t lo ≤ r → r < t N → ∀ z ∈ fiveQuietInner a b, c (r + 1) z = c r z) :
    ((Finset.Ico lo N).filter (SixGoalEndsExitBusy c t)).card ≤ 10 * (fiveQuietInner a b).card + 4 := by
  set A := (Finset.Ico lo N).filter (SixGoalEndsExitBusy c t) with hA
  let g := A.orderEmbOfFin rfl
  have gm : ∀ i, lo ≤ g i ∧ g i < N ∧ SixGoalEndsExitBusy c t (g i) := fun i => by
    have := Finset.orderEmbOfFin_mem A rfl i
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hA.le this)
    exact ⟨(Finset.mem_Ico.1 h1).1, (Finset.mem_Ico.1 h1).2, h2⟩
  have lt : ∀ {i k : Fin A.card}, i < k → g i < g k := fun h => (A.orderEmbOfFin rfl).strictMono h
  -- after `5 q` of them at least `q` open pairs are gone
  have key : ∀ q, 5 * q ≤ A.card → ∃ w, lo ≤ w ∧ (w ≤ N ∨ q = 0) ∧ (∀ i : Fin A.card, 5 * q ≤ i.1 → w ≤ g i) ∧ (sixGoalEndsMoveOpen (c (t w)) a b).card + q ≤ (sixGoalEndsMoveOpen (c (t lo)) a b).card := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨lo, le_rfl, Or.inr rfl, fun i _ => (gm i).1, le_rfl⟩
    | succ q ih =>
      intro hq
      obtain ⟨w, w1, -, w3, w4⟩ := ih (by omega)
      let x : ∀ d, d < 5 → Fin A.card := fun d hd => ⟨5 * q + d, by omega⟩
      have G4 := gm (x 4 (by omega))
      have ww : w ≤ g (x 0 (by omega)) := w3 _ (by simp [x])
      have o1 : g (x 0 (by omega)) < g (x 1 (by omega)) := lt (by simp [x])
      have o2 : g (x 1 (by omega)) < g (x 2 (by omega)) := lt (by simp [x])
      have o3 : g (x 2 (by omega)) < g (x 3 (by omega)) := lt (by simp [x])
      have o4 : g (x 3 (by omega)) < g (x 4 (by omega)) := lt (by simp [x])
      have e1 := sixGoalEndsExit_mono hE w1 (by omega)
      have e2 := sixGoalEndsExit_mono hE (show g (x 4 (by omega)) + 1 ≤ N from G4.2.1) le_rfl
      have dr := sixGoalEndsExit_five hχ hr hn hE ww o1 o2 o3 o4 G4.2.1 (sixGoalEndsExit_still hχ hr H D S (t w) e1 (sixGoalEndsExit_mono hE (by omega) le_rfl)).1 (fun r r1 r2 => D r (e1.trans r1) (r2.trans_le e2))
        (fun r r1 r2 => S r (e1.trans r1) (r2.trans_le e2)) (gm _).2.2 (gm _).2.2 (gm _).2.2 (gm _).2.2
      refine ⟨g (x 4 (by omega)) + 1, by omega, Or.inl G4.2.1, fun i hi => ?_, by omega⟩
      have : x 4 (by omega) < i := by show 5 * q + 4 < i.1; omega
      exact lt this
  by_contra h
  have op := sixGoalEndsMove_openLe (p := c (t lo)) (a := a) (b := b)
  obtain ⟨w, -, -, -, h4⟩ := key (2 * (fiveQuietInner a b).card + 1) (by omega)
  omega

/-- **The epochs with a way out are paid by the epochs in which a robot between the ends moves**: in every stretch of consecutive epochs from a `Pair` in which no end goes in, for every fair run, every choice and at most 15 robots. -/
theorem sixGoalEndsExit_paid (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (H : Pair (-1) (c (t 0)) a b) : ∀ N, (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) →
    (∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) → ((Finset.range N).filter (SixGoalEndsExitBusy c t)).card ≤
      10 * (fiveQuietInner a b).card + 4 + (10 * (fiveQuietInner a b).card + 5) * ((Finset.range N).filter (SixGoalEndsExitInner c t a b)).card := by
  set K := 10 * (fiveQuietInner a b).card + 4 with hK
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hE D
    -- the `Pair` stays
    have Pr : ∀ r, t 0 ≤ r → r ≤ t N → Pair (-1) (c r) a b := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => H
      | succ r h ih' => exact fun h' => (sixGoalEndsEpochs_ends hχ hr (ih' (by omega)) (D r h h')).1
    -- after the epoch `lo` nobody between the ends moves
    have tail : ∀ lo, lo ≤ N → (∀ i, lo ≤ i → i < N → ¬ SixGoalEndsExitInner c t a b i) → ((Finset.Ico lo N).filter (SixGoalEndsExitBusy c t)).card ≤ K := fun lo hlo no => by
      have e1 := sixGoalEndsExit_mono hE (Nat.zero_le lo) hlo
      refine sixGoalEndsExit_restCount hχ hr hn hE (Pr _ e1 (sixGoalEndsExit_mono hE hlo le_rfl)) (fun r r1 r2 => D r (e1.trans r1) r2) fun r r1 r2 z hz => ?_
      by_contra hm
      obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find (t := fun i => t (lo + i)) (N := N - lo) r1 (by simpa [Nat.add_sub_cancel' hlo] using r2)
      exact no (lo + i) (by omega) (by omega) ⟨r, i2, i3, z, hz, hm⟩
    rcases ((Finset.range N).filter (SixGoalEndsExitInner c t a b)).eq_empty_or_nonempty with h | h
    · have := tail 0 (Nat.zero_le N) fun i _ hi hin => by
        have : i ∈ (Finset.range N).filter (SixGoalEndsExitInner c t a b) := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hin⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty _)
      rw [← Finset.range_eq_Ico] at this
      exact this.trans (Nat.le_add_right _ _)
    obtain ⟨q, hq, qmax⟩ := Finset.exists_max_image _ id h
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
    have q1 := Finset.mem_range.1 q1
    have I := ih q q1 (fun i hi => hE i (by omega)) fun r r1 r2 => D r r1 (r2.trans_le (sixGoalEndsExit_mono hE q1.le le_rfl))
    have J := tail (q + 1) q1 fun i i1 i2 hin => by
      have := qmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 i2, hin⟩)
      simp only [id] at this; omega
    have c1 : ((Finset.range N).filter (SixGoalEndsExitBusy c t)).card ≤ ((Finset.range q).filter (SixGoalEndsExitBusy c t)).card + 1 + ((Finset.Ico (q + 1) N).filter (SixGoalEndsExitBusy c t)).card := by
      have sub : (Finset.range N).filter (SixGoalEndsExitBusy c t) ⊆ ((Finset.range q).filter (SixGoalEndsExitBusy c t) ∪ {q}) ∪ (Finset.Ico (q + 1) N).filter (SixGoalEndsExitBusy c t) := fun i hi => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at hi ⊢
        rcases lt_trichotomy i q with h | h | h
        · exact Or.inl (Or.inl ⟨h, hi.2⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨⟨h, hi.1⟩, hi.2⟩
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _))
      rw [Finset.card_singleton]
    have c2 : ((Finset.range q).filter (SixGoalEndsExitInner c t a b)).card + 1 ≤ ((Finset.range N).filter (SixGoalEndsExitInner c t a b)).card := by
      have nq : q ∉ (Finset.range q).filter (SixGoalEndsExitInner c t a b) := fun h => lt_irrefl _ (Finset.mem_range.1 (Finset.mem_filter.1 h).1)
      rw [← Finset.card_insert_of_notMem nq]
      refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hq
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 h1).trans q1), h2⟩
    have c3 := Nat.mul_le_mul_left (K + 1) c2
    have e5 : 10 * (fiveQuietInner a b).card + 5 = K + 1 := by omega
    rw [e5]
    rw [e5] at I
    rw [Nat.mul_add, Nat.mul_one] at c3
    omega

/-- **Six robots**: in every stretch of consecutive epochs from a `Pair` in which no end goes in, an end moves in at most `44 + 45 M` epochs, `M` the number of epochs in which a robot between the ends moves.  In particular in at most 44 epochs while these robots rest. -/
theorem sixGoalEndsExit_six {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c (t 0)) a b)
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (D : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) :
    ((Finset.range N).filter (SixGoalEndsExitBusy c t)).card ≤ 44 + 45 * ((Finset.range N).filter (SixGoalEndsExitInner c t a b)).card := by
  have four : (fiveQuietInner a b).card = 4 := by
    have ab : a ≠ b := fun h => by have := fiveQuiet_lt H; rw [h] at this; exact lt_irrefl _ this
    have e : fiveQuietInner a b = (Finset.univ.erase a).erase b := by ext j; simp [fiveQuiet_inner, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp [ab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have := sixGoalEndsExit_paid hχ hr (by omega) H N hE D
  rw [four] at this
  exact this

/-! ## At most two robots in the disc: the argument in coordinates -/

section Two

variable {ι : Type} {X D : ℕ → ι → ℝ} {W : ℕ → ℝ} {act : ℕ → Set ι} {I O : ι → Prop} {R : ℕ → ι → Prop} {f y g h i k q : ι} {u r v w T K : ℕ} {τ : ℕ → ℕ}

/-- The place of `i` after round `r` is less than a third of the way to every other column away from its column before. -/
def SixGoalEndsExitShort (X : ℕ → ι → ℝ) (W : ℕ → ℝ) (I O : ι → Prop) (r : ℕ) (i : ι) : Prop :=
  3 * |X (r + 1) i - X r i| < X r i ∧ 3 * |X (r + 1) i - X r i| < W r - X r i ∧ ∀ k, (I k ∨ O k) → X r k ≠ X r i → 3 * |X (r + 1) i - X r i| < |X r k - X r i|

/-- Another robot is on the way from `i` to the end at rest, or on the way from `i` to the other end. -/
def SixGoalEndsExitHid (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (I : ι → Prop) (r : ℕ) (i : ι) : Prop :=
  ∃ l, I l ∧ l ≠ i ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ((X r l = t * X r i ∧ D r l = t * D r i) ∨ (X r l = X r i + t * (W r - X r i) ∧ D r l = (1 - t) * D r i))

/-- A move from inside, and a move from the circle. -/
def SixGoalEndsExitMove (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (I O : ι → Prop) (R : ℕ → ι → Prop) (r : ℕ) (i : ι) : Prop :=
  (D r i ^ 2 < X r i * (W r - X r i) → SixGoalEndsExitShort X W I O r i ∧ D r i < D (r + 1) i ∧ ¬ R (r + 1) i ∧
    (D (r + 1) i ^ 2 = X (r + 1) i * (W r - X (r + 1) i) ∨ (∃ k, (I k ∨ O k) ∧ k ≠ i ∧ X r k = X r i) ∨
      ∃ k l, (I k ∨ O k) ∧ (I l ∨ O l) ∧ D r k = D r i ∧ D r l = D r i ∧ X r k < X r i ∧ X r i < X r l)) ∧
  (D r i ^ 2 = X r i * (W r - X r i) →
    (D (r + 1) i ^ 2 = X (r + 1) i * (W r - X (r + 1) i) ∧ SixGoalEndsExitShort X W I O r i ∧ (2 * X r i < W r → X (r + 1) i < X r i) ∧
      (¬ R (r + 1) i ∨ ∀ k, I k → k ≠ i → D r k ^ 2 = X r k * (W r - X r k))) ∨
    ((R r i ∨ ∀ k, I k → k ≠ i → D r k ^ 2 = X r k * (W r - X r k)) ∧ SixGoalEndsExitShort X W I O r i ∧ 3 * W r < 10 * X r i) ∨
    (D (r + 1) i ^ 2 = X (r + 1) i * (W r - X (r + 1) i) ∧ W r ≤ 3 * D (r + 1) i ∧ ∀ k, I k → k ≠ i → D r k ^ 2 = X r k * (W r - X r k)))

/-- **A stretch of a run in coordinates**: one end `f` rests, `X` is the distance to its column, `D` the depth below it, `W` the distance of the ends.  `I` are the robots in the disc, at most two, `O` those outside; they rest, and `y` is one of the closest to the
column of `f`.  Everything is a fact about single rounds; `sixGoalEndsExit_phase` proves it for runs. -/
structure SixGoalEndsExitPhase (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (act : ℕ → Set ι) (I O : ι → Prop) (R : ℕ → ι → Prop) (f y : ι) (u T : ℕ) : Prop where
  wstep : ∀ r, u ≤ r → r < T → W (r + 1) = W r ∨ 4 * W r ≤ W (r + 1)
  pos : ∀ r, u ≤ r → r ≤ T → ∀ i, (I i ∨ O i) → 0 < X r i ∧ X r i < W r ∧ 0 < D r i
  two : ∀ i j k, I i → I j → I k → i ≠ j → i ≠ k → j ≠ k → False
  oy : O y
  still : ∀ r, u ≤ r → r ≤ T → ∀ i, O i → X r i = X u i ∧ D r i = D u i
  least : ∀ i, O i → X u y ≤ X u i
  deep : ∀ r, u ≤ r → r ≤ T → ∀ i, O i → X r i * W r < D r i ^ 2
  small : ∀ r, u ≤ r → r ≤ T → 16 * X r y ≤ W r
  disc : ∀ r, u ≤ r → r ≤ T → ∀ i, I i → D r i ^ 2 ≤ X r i * (W r - X r i)
  cover : ∀ r, u ≤ r → r < T → f ∈ act r → ∃ h, I h ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X r h = t * X r y ∧ D r h = t * D r y
  idle : ∀ r, u ≤ r → r < T → ∀ i, I i → X (r + 1) i = X r i → D (r + 1) i = D r i ∧ (W (r + 1) = W r → R (r + 1) i → R r i)
  wait : ∀ r, u ≤ r → r < T → ∀ i, I i → i ∈ act r → X (r + 1) i = X r i → D r i ^ 2 < X r i * (W r - X r i) → SixGoalEndsExitHid X D W I r i ∨ W r ≤ 60 * X r i
  fresh : ∀ r, u ≤ r → r < T → ∀ i, I i → 4 * W r ≤ W (r + 1) → D (r + 1) i ^ 2 < X (r + 1) i * (W (r + 1) - X (r + 1) i) ∧ 4 * X (r + 1) i ≤ W (r + 1)
  move : ∀ r, u ≤ r → r < T → ∀ i, I i → X (r + 1) i ≠ X r i → SixGoalEndsExitMove X D W I O R r i
  off : ∀ r, u ≤ r → r < T → ∀ i, I i → X (r + 1) i ≠ X r i → X (r + 1) i * D r y ≠ D (r + 1) i * X r y ∨
    ∃ k, (I k ∨ O k) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X r k = X r i + t * (X r y - X r i) ∧ D r k = D r i + t * (D r y - D r i)

/-- Times with every robot active and an end going out between two of them. -/
structure SixGoalEndsExitTicks (W : ℕ → ℝ) (act : ℕ → Set ι) (τ : ℕ → ℕ) (u T K : ℕ) : Prop where
  lo : u ≤ τ 0
  hi : τ K ≤ T
  mono : ∀ j, j < K → τ j ≤ τ (j + 1)
  all : ∀ j, j < K → ∀ i, ∃ r, τ j ≤ r ∧ r < τ (j + 1) ∧ i ∈ act r
  grow : ∀ j, j < K → ∃ r, τ j ≤ r ∧ r < τ (j + 1) ∧ 4 * W r ≤ W (r + 1)

namespace SixGoalEndsExitPhase

variable (S : SixGoalEndsExitPhase X D W act I O R f y u T)

include S

theorem wpos (h1 : u ≤ r) (h2 : r ≤ T) : 0 < W r := by
  obtain ⟨a, b, -⟩ := S.pos r h1 h2 y (Or.inr S.oy); linarith

theorem wmono (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) : W r ≤ W v := by
  induction v, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ v h ih =>
    refine (ih (by omega)).trans ?_
    have := S.wpos (h1.trans h) (by omega)
    rcases S.wstep v (h1.trans h) (by omega) with e | e
    · exact e.ge
    · linarith

theorem xy (h1 : u ≤ r) (h2 : r ≤ T) : X r y = X u y ∧ D r y = D u y := S.still r h1 h2 y S.oy

theorem outRight (h1 : u ≤ r) (h2 : r ≤ T) (ho : O k) : X r y ≤ X r k := by
  rw [(S.xy h1 h2).1, (S.still r h1 h2 k ho).1]; exact S.least k ho

/-- A robot of the disc is flanked only by an outside robot on the side of `f` and a robot of the disc on the other side. -/
theorem noFlank (h1 : u ≤ r) (h2 : r ≤ T) (hi : I i) (small : X r i ≤ X r y ∨ ∀ k, I k → k ≠ i → X r k ≤ X r y) :
    ¬ ∃ k l, (I k ∨ O k) ∧ (I l ∨ O l) ∧ D r k = D r i ∧ D r l = D r i ∧ X r k < X r i ∧ X r i < X r l := by
  rintro ⟨k, l, hk, hl, -, dl, xk, xl⟩
  rcases hl with hl | hl
  · rcases hk with hk | hk
    · exact S.two i k l hi hk hl (fun e => by rw [e] at xk; exact lt_irrefl _ xk) (fun e => by rw [e] at xl; exact lt_irrefl _ xl) fun e => by rw [e] at xk; exact lt_asymm xk xl
    · have := S.outRight h1 h2 hk
      rcases small with s | s
      · linarith
      · linarith [s l hl fun e => by rw [e] at xl; exact lt_irrefl _ xl]
  · have a := S.deep r h1 h2 l hl
    have b := S.disc r h1 h2 i hi
    obtain ⟨p1, p2, -⟩ := S.pos r h1 h2 i (Or.inl hi)
    rw [dl] at a
    nlinarith [mul_pos (sub_pos.2 xl) (S.wpos h1 h2), mul_pos p1 p1]

/-- A round of a robot of the disc: it rests, or it goes to a place close by, or far away from the column of `f`. -/
theorem gen (h1 : u ≤ r) (h2 : r < T) (hi : I i) : X (r + 1) i = X r i ∨ SixGoalEndsExitShort X W I O r i ∨ W r ≤ 9 * X (r + 1) i := by
  by_cases e : X (r + 1) i = X r i
  · exact Or.inl e
  refine Or.inr ?_
  obtain ⟨M1, M2⟩ := S.move r h1 h2 i hi e
  rcases (S.disc r h1 h2.le i hi).lt_or_eq with d | d
  · exact Or.inl (M1 d).1
  rcases M2 d with ⟨-, s, -⟩ | ⟨-, s, -⟩ | ⟨c, l, -⟩
  · exact Or.inl s
  · exact Or.inl s
  · right
    have w := S.wpos h1 h2.le
    have x := (S.pos (r + 1) (by omega) h2 i (Or.inl hi)).1
    by_contra no
    have no := not_le.1 no
    nlinarith [mul_self_le_mul_self w.le l, mul_pos x x, mul_pos w (sub_pos.2 no)]

theorem yNext (h1 : u ≤ r) (h2 : r < T) : X (r + 1) y = X r y := by rw [(S.xy (r := r + 1) (by omega) h2).1, (S.xy h1 h2.le).1]

/-- A robot beyond the column of `y` stays there. -/
theorem beyond (h1 : u ≤ r) (h2 : r < T) (hi : I i) (hx : X r y < X r i) : X (r + 1) y < X (r + 1) i := by
  rw [S.yNext h1 h2]
  rcases S.gen h1 h2 hi with e | ⟨-, -, e⟩ | e
  · rw [e]; exact hx
  · have := e y (Or.inr S.oy) hx.ne
    rw [abs_of_neg (sub_neg.2 hx)] at this
    linarith [neg_abs_le (X (r + 1) i - X r i), abs_nonneg (X (r + 1) i - X r i)]
  · linarith [S.small r h1 h2.le, (S.pos r h1 h2.le y (Or.inr S.oy)).1]

theorem beyondAll (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) (hi : I i) (hx : X r y < X r i) : X v y < X v i := by
  induction v, h2 using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact S.beyond (h1.trans h) (by omega) hi (ih (by omega))

/-- After its first move a robot is never again in the column of `y`. -/
theorem offY (h1 : u ≤ r) (h2 : r < T) (hi : I i) (hx : X r i ≠ X r y ∨ X (r + 1) i ≠ X r i) : X (r + 1) i ≠ X (r + 1) y := by
  rcases lt_trichotomy (X r y) (X r i) with c | c | c
  · exact (S.beyond h1 h2 hi c).ne'
  · rw [S.yNext h1 h2, c]; exact hx.resolve_left fun h => h c.symm
  rw [S.yNext h1 h2]
  rcases S.gen h1 h2 hi with e | ⟨-, -, e⟩ | e
  · rw [e]; exact c.ne
  · have := e y (Or.inr S.oy) c.ne'
    rw [abs_of_pos (sub_pos.2 c)] at this
    have h : X (r + 1) i < X r y := by linarith [le_abs_self (X (r + 1) i - X r i), abs_nonneg (X (r + 1) i - X r i)]
    exact h.ne
  · have := S.small r h1 h2.le
    have := (S.pos r h1 h2.le y (Or.inr S.oy)).1
    exact fun h => by linarith

theorem offYAll (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) (hi : I i) (hx : X r i ≠ X r y) : X v i ≠ X v y := by
  induction v, h2 using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact S.offY (h1.trans h) (by omega) hi (Or.inl (ih (by omega)))

/-- The order of two robots of the disc stays, unless the first one goes beyond the column of `y`. -/
theorem order (h1 : u ≤ r) (h2 : r < T) (hh : I h) (hk : I k) (hx : X r h < X r k ∨ X r y < X r h) : X (r + 1) h < X (r + 1) k ∨ X (r + 1) y < X (r + 1) h := by
  by_cases b : X r y < X r h
  · exact Or.inr (S.beyond h1 h2 hh b)
  have hx := hx.resolve_right b
  have sm := S.small r h1 h2.le
  have yp := (S.pos r h1 h2.le y (Or.inr S.oy)).1
  have a1 := le_abs_self (X (r + 1) h - X r h)
  have a2 := neg_abs_le (X (r + 1) k - X r k)
  have a3 := abs_nonneg (X (r + 1) h - X r h)
  have a4 := abs_nonneg (X (r + 1) k - X r k)
  have eh : (X (r + 1) h = X r h ∨ SixGoalEndsExitShort X W I O r h) ∨ W r ≤ 9 * X (r + 1) h := or_assoc.2 (S.gen h1 h2 hh)
  rcases eh with eh | eh
  swap
  · right; rw [S.yNext h1 h2]; linarith
  left
  have s1 : 3 * |X (r + 1) h - X r h| ≤ X r k - X r h ∧ 3 * |X (r + 1) h - X r h| ≤ X r h := by
    rcases eh with e | ⟨e1, -, e⟩
    · rw [e, sub_self, abs_zero]; exact ⟨by linarith, by linarith [(S.pos r h1 h2.le h (Or.inl hh)).1]⟩
    · have := e k (Or.inl hk) hx.ne'
      rw [abs_of_pos (sub_pos.2 hx)] at this
      exact ⟨this.le, e1.le⟩
  rcases S.gen h1 h2 hk with e | ⟨-, -, e⟩ | e
  · rw [e]; linarith
  · have := e h (Or.inl hh) hx.ne
    rw [abs_of_neg (sub_neg.2 hx)] at this
    linarith
  · linarith

theorem orderAll (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) (hh : I h) (hk : I k) (hx : X r h < X r k ∨ X r y < X r h) : X v h < X v k ∨ X v y < X v h := by
  induction v, h2 using Nat.le_induction with
  | base => exact hx
  | succ v h ih => exact S.order (h1.trans h) (by omega) hh hk (ih (by omega))

theorem restAll (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) (hi : I i) (no : ∀ w, r ≤ w → w < v → X (w + 1) i = X w i) : X v i = X r i ∧ D v i = D r i := by
  induction v, h2 using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ v h ih =>
    obtain ⟨e1, e2⟩ := ih (by omega) fun w w1 w2 => no w w1 (by omega)
    have e := no v h (by omega)
    exact ⟨e.trans e1, (S.idle v (h1.trans h) (by omega) i hi e).1.trans e2⟩

/-- A robot at rest is strictly inside after the ends have gone further apart. -/
theorem strict (h1 : u ≤ r) (h2 : r ≤ v) (h3 : v ≤ T) (hi : I i) (e : X v i = X r i ∧ D v i = D r i) (hw : W r < W v) : D v i ^ 2 < X v i * (W v - X v i) := by
  have d := S.disc r h1 (h2.trans h3) i hi
  have x := (S.pos r h1 (h2.trans h3) i (Or.inl hi)).1
  rw [e.1, e.2]; nlinarith [mul_pos x (sub_pos.2 hw)]

/-! ### A robot of the disc moves in time -/

/-- What `g` is like once it cannot hide an end from the resting robot `q` any more. -/
def Clear (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (I O : ι → Prop) (R : ℕ → ι → Prop) (q g : ι) (r : ℕ) : Prop :=
  (∀ k, (I k ∨ O k) → k ≠ g → X r k ≠ X r g) ∧ (X r q < X r g → D r q ≤ D r g) ∧ (X r g < X r q → D r q * X r g < D r g * X r q) ∧
    ((D r g ^ 2 = X r g * (W r - X r g) ∧ ¬ R r g ∧ 9 * X r g ≤ 4 * W r) ∨ (D r g ^ 2 < X r g * (W r - X r g) ∧ 4 * X r g ≤ W r))

omit S in
/-- A place on the circle against a place of the disc: beyond it, it is lower; before it, it is steeper. -/
theorem circAgainst {x d x' d' w : ℝ} (x0 : 0 < x) (x0' : 0 < x') (d0' : 0 < d') (hd : d ^ 2 ≤ x * (w - x)) (hd' : d' ^ 2 = x' * (w - x')) (sum : x + x' ≤ w) :
    (x < x' → d ≤ d') ∧ (x' < x → d * x' < d' * x) := by
  constructor
  · intro h
    refine le_of_sq_le_sq ?_ d0'.le
    nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 sum)]
  · intro h
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, hd']
    have h1 := mul_le_mul_of_nonneg_right hd (sq_nonneg x')
    have w0 : 0 < w := by linarith
    nlinarith [mul_pos (mul_pos x0 x0') (mul_pos w0 (sub_pos.2 h))]

/-- The columns after a round in which only `g` moves, by a short move. -/
theorem free (h1 : u ≤ r) (h2 : r < T) (hq : I q) (hg : I g) (gq : g ≠ q) (eq : X (r + 1) q = X r q) (m : X (r + 1) g ≠ X r g) (s : SixGoalEndsExitShort X W I O r g) :
    (∀ k, (I k ∨ O k) → k ≠ g → X (r + 1) k ≠ X (r + 1) g) ∧ (X r g ≠ X r q → (X (r + 1) q < X (r + 1) g ↔ X r q < X r g)) := by
  have rest : ∀ k, (I k ∨ O k) → k ≠ g → X (r + 1) k = X r k := fun k hk kg => by
    rcases hk with hk | hk
    · by_cases kq : k = q
      · rw [kq]; exact eq
      · exact (S.two k q g hk hq hg kq kg gq.symm).elim
    · rw [(S.still r h1 h2.le k hk).1, (S.still (r + 1) (by omega) h2 k hk).1]
  have p1 := le_abs_self (X (r + 1) g - X r g)
  have p2 := neg_abs_le (X (r + 1) g - X r g)
  have p3 := abs_nonneg (X (r + 1) g - X r g)
  constructor
  · intro k hk kg e
    rw [rest k hk kg] at e
    by_cases c : X r k = X r g
    · exact m (by rw [← e, c])
    · have := s.2.2 k hk c
      rw [e] at this; linarith
  · intro c
    have := s.2.2 q (Or.inl hq) c.symm
    rw [eq]
    rcases lt_or_gt_of_ne c with c | c
    · rw [abs_of_pos (sub_pos.2 c)] at this
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · rw [abs_of_neg (sub_neg.2 c)] at this
      exact ⟨fun _ => c, fun _ => by linarith⟩

/-- The robot `g` lands on the circle by a short move and is then clear of `q`. -/
theorem clearLand (h1 : u ≤ r) (h2 : r < T) (hq : I q) (hg : I g) (gq : g ≠ q) (eq : X (r + 1) q = X r q) (hx : X r q ≤ X r y) (m : X (r + 1) g ≠ X r g) (s : SixGoalEndsExitShort X W I O r g)
    (nR : ¬ R (r + 1) g) (land : D (r + 1) g ^ 2 = X (r + 1) g * (W r - X (r + 1) g)) (b : 9 * X (r + 1) g ≤ 4 * W r) : Clear X D W I O R q g (r + 1) := by
  have F := (S.free h1 h2 hq hg gq eq m s).1
  have dq := (S.idle r h1 h2 q hq eq).1
  obtain ⟨g0, -, g2⟩ := S.pos (r + 1) (by omega) h2 g (Or.inl hg)
  obtain ⟨q0, -, -⟩ := S.pos r h1 h2.le q (Or.inl hq)
  have sm := S.small r h1 h2.le
  have w := S.wpos h1 h2.le
  obtain ⟨c1, c2⟩ := circAgainst q0 g0 g2 (S.disc r h1 h2.le q hq) land (by linarith)
  refine ⟨F, by rw [eq, dq]; exact c1, by rw [eq, dq]; exact c2, ?_⟩
  rcases S.wstep r h1 h2 with e | e
  · exact Or.inl ⟨by rw [e]; exact land, nR, by rw [e]; exact b⟩
  · exact Or.inr (S.fresh r h1 h2 g hg e)

/-- Clear stays clear while `q` rests strictly inside. -/
theorem clearNext (h1 : u ≤ r) (h2 : r < T) (hq : I q) (hg : I g) (gq : g ≠ q) (eq : X (r + 1) q = X r q) (hx : X r q ≤ X r y) (sq : D r q ^ 2 < X r q * (W r - X r q)) (C : Clear X D W I O R q g r) :
    Clear X D W I O R q g (r + 1) := by
  obtain ⟨F, c1, c2, c3⟩ := C
  have dq := (S.idle r h1 h2 q hq eq).1
  have w := S.wpos h1 h2.le
  have g0 := (S.pos r h1 h2.le g (Or.inl hg)).1
  by_cases m : X (r + 1) g = X r g
  · obtain ⟨dg, rg⟩ := S.idle r h1 h2 g hg m
    refine ⟨fun k hk kg => ?_, by rw [eq, dq, m, dg]; exact c1, by rw [eq, dq, m, dg]; exact c2, ?_⟩
    · rw [m]
      rcases hk with hk | hk
      · by_cases kq : k = q
        · rw [kq, eq]; exact F q (Or.inl hq) gq.symm
        · exact (S.two k q g hk hq hg kq kg gq.symm).elim
      · rw [(S.still (r + 1) (by omega) h2 k hk).1, ← (S.still r h1 h2.le k hk).1]; exact F k (Or.inr hk) kg
    · rcases S.wstep r h1 h2 with e | e
      · rw [m, dg, e]; exact c3.imp (fun h => ⟨h.1, fun h' => h.2.1 (rg e h'), h.2.2⟩) id
      · exact Or.inr (S.fresh r h1 h2 g hg e)
  obtain ⟨M1, M2⟩ := S.move r h1 h2 g hg m
  rcases c3 with ⟨c, nr, b⟩ | ⟨c, b⟩
  · rcases M2 c with ⟨l, s, o, nR⟩ | ⟨e | e, -⟩ | ⟨-, -, e⟩
    · exact S.clearLand h1 h2 hq hg gq eq hx m s (nR.resolve_right fun e => sq.ne (e q hq gq.symm)) l (by linarith [o (by linarith)])
    · exact absurd e nr
    · exact absurd (e q hq gq.symm) sq.ne
    · exact absurd (e q hq gq.symm) sq.ne
  · obtain ⟨s, -, nR, l⟩ := M1 c
    rcases l with l | ⟨k, hk, kg, e⟩ | l
    · refine S.clearLand h1 h2 hq hg gq eq hx m s nR l ?_
      linarith [s.1, le_abs_self (X (r + 1) g - X r g)]
    · exact absurd e (F k hk kg)
    · refine absurd l (S.noFlank h1 h2.le hg (Or.inr fun k hk kg => ?_))
      by_cases kq : k = q
      · rw [kq]; exact hx
      · exact (S.two k q g hk hq hg kq kg gq.symm).elim

/-- Before `g` is clear it is strictly inside: `Early` before its first move, `Alone` after it. -/
def Early (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (g : ι) (r : ℕ) : Prop := D r g ^ 2 < X r g * (W r - X r g) ∧ 4 * X r g ≤ W r

def Alone (X D : ℕ → ι → ℝ) (W : ℕ → ℝ) (I O : ι → Prop) (g : ι) (r : ℕ) : Prop :=
  D r g ^ 2 < X r g * (W r - X r g) ∧ 3 * X r g ≤ W r ∧ ∀ k, (I k ∨ O k) → k ≠ g → X r k ≠ X r g

theorem earlyNext (h1 : u ≤ r) (h2 : r < T) (hq : I q) (hg : I g) (gq : g ≠ q) (eq : X (r + 1) q = X r q) (hx : X r q ≤ X r y) (E : Early X D W g r) :
    (X (r + 1) g = X r g ∧ Early X D W g (r + 1)) ∨ (X (r + 1) g ≠ X r g ∧ (Alone X D W I O g (r + 1) ∨ Clear X D W I O R q g (r + 1))) := by
  obtain ⟨c, b⟩ := E
  have w := S.wpos h1 h2.le
  by_cases m : X (r + 1) g = X r g
  · refine Or.inl ⟨m, ?_⟩
    rcases S.wstep r h1 h2 with e | e
    · unfold Early; rw [m, (S.idle r h1 h2 g hg m).1, e]; exact ⟨c, b⟩
    · exact S.fresh r h1 h2 g hg e
  refine Or.inr ⟨m, ?_⟩
  obtain ⟨s, -, nR, l⟩ := (S.move r h1 h2 g hg m).1 c
  have b' : 3 * X (r + 1) g ≤ W r := by linarith [s.1, le_abs_self (X (r + 1) g - X r g)]
  have F := (S.free h1 h2 hq hg gq eq m s).1
  by_cases l' : D (r + 1) g ^ 2 = X (r + 1) g * (W r - X (r + 1) g)
  · exact Or.inr (S.clearLand h1 h2 hq hg gq eq hx m s nR l' (by linarith))
  rcases S.wstep r h1 h2 with e | e
  · refine Or.inl ⟨lt_of_le_of_ne (S.disc (r + 1) (by omega) h2 g hg) (by rw [e]; exact l'), by rw [e]; exact b', F⟩
  · obtain ⟨f1, f2⟩ := S.fresh r h1 h2 g hg e
    have := (S.pos (r + 1) (by omega) h2 g (Or.inl hg)).1
    exact Or.inl ⟨f1, by linarith, F⟩

theorem aloneNext (h1 : u ≤ r) (h2 : r < T) (hq : I q) (hg : I g) (gq : g ≠ q) (eq : X (r + 1) q = X r q) (hx : X r q ≤ X r y) (E : Alone X D W I O g r) :
    (X (r + 1) g = X r g ∧ Alone X D W I O g (r + 1)) ∨ (X (r + 1) g ≠ X r g ∧ Clear X D W I O R q g (r + 1)) := by
  obtain ⟨c, b, F⟩ := E
  have w := S.wpos h1 h2.le
  by_cases m : X (r + 1) g = X r g
  · refine Or.inl ⟨m, ?_⟩
    have F' : ∀ k, (I k ∨ O k) → k ≠ g → X (r + 1) k ≠ X (r + 1) g := fun k hk kg => by
      rw [m]
      rcases hk with hk | hk
      · by_cases kq : k = q
        · rw [kq, eq]; exact F q (Or.inl hq) gq.symm
        · exact (S.two k q g hk hq hg kq kg gq.symm).elim
      · rw [(S.still (r + 1) (by omega) h2 k hk).1, ← (S.still r h1 h2.le k hk).1]; exact F k (Or.inr hk) kg
    rcases S.wstep r h1 h2 with e | e
    · exact ⟨by rw [m, (S.idle r h1 h2 g hg m).1, e]; exact c, by rw [m, e]; exact b, F'⟩
    · obtain ⟨f1, f2⟩ := S.fresh r h1 h2 g hg e
      have := (S.pos (r + 1) (by omega) h2 g (Or.inl hg)).1
      exact ⟨f1, by linarith, F'⟩
  refine Or.inr ⟨m, ?_⟩
  obtain ⟨s, -, nR, l⟩ := (S.move r h1 h2 g hg m).1 c
  rcases l with l | ⟨k, hk, kg, e⟩ | l
  · exact S.clearLand h1 h2 hq hg gq eq hx m s nR l (by linarith [s.1, le_abs_self (X (r + 1) g - X r g)])
  · exact absurd e (F k hk kg)
  · refine absurd l (S.noFlank h1 h2.le hg (Or.inr fun k hk kg => ?_))
    by_cases kq : k = q
    · rw [kq]; exact hx
    · exact (S.two k q g hk hq hg kq kg gq.symm).elim

variable (H : SixGoalEndsExitTicks W act τ u T K)

include H

omit S in
theorem actAt {a b : ℕ} (e : b = a + 1) (h : b ≤ K) (i : ι) : ∃ r, τ a ≤ r ∧ r < τ b ∧ i ∈ act r := by
  subst e; exact H.all a h i

omit S in
theorem growAt {a b : ℕ} (e : b = a + 1) (h : b ≤ K) : ∃ r, τ a ≤ r ∧ r < τ b ∧ 4 * W r ≤ W (r + 1) := by
  subst e; exact H.grow a h

omit S in
theorem tick {j l : ℕ} (h1 : j ≤ l) (h2 : l ≤ K) : u ≤ τ j ∧ τ j ≤ τ l ∧ τ l ≤ T := by
  have key : ∀ j l, j ≤ l → l ≤ K → τ j ≤ τ l := fun j l h => by
    induction l, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l h ih => exact fun h' => (ih (by omega)).trans (H.mono l (by omega))
  exact ⟨H.lo.trans (key 0 j (Nat.zero_le j) (h1.trans h2)), key j l h1 h2, (key l K h2 le_rfl).trans H.hi⟩

theorem grows {j : ℕ} (h : j < K) : 4 * W (τ j) ≤ W (τ (j + 1)) := by
  obtain ⟨a1, a2, a3⟩ := tick H (show j ≤ j + 1 by omega) h
  obtain ⟨r, r1, r2, e⟩ := growAt H rfl h
  linarith [S.wmono a1 r1 (by omega), S.wmono (r := r + 1) (v := τ (j + 1)) (by omega) (by omega) a3]

theorem grows3 {j b : ℕ} (e : b = j + 3) (h : b ≤ K) : 64 * W (τ j) ≤ W (τ b) := by
  subst e
  linarith [S.grows H (j := j) (by omega), S.grows H (j := j + 1) (by omega), S.grows H (j := j + 2) (by omega)]

/-- While `q` rests, the other robot of the disc moves within five ticks. -/
theorem other {j a b : ℕ} (e : b = a + 5) (ja : j + 3 ≤ a) (aK : b ≤ K) (hq : I q) (no : ∀ r, τ j ≤ r → r < τ b → X (r + 1) q = X r q) :
    ∃ g, I g ∧ g ≠ q ∧ ∃ r, τ a ≤ r ∧ r < τ b ∧ X (r + 1) g ≠ X r g := by
  subst e
  obtain ⟨j1, j2, -⟩ := tick H (j := j) (l := a) (by omega) (by omega)
  obtain ⟨a1, a2, a3⟩ := tick H (j := a + 1) (l := a + 4) (by omega) (by omega)
  obtain ⟨-, a4, -⟩ := tick H (j := a) (l := a + 1) (by omega) (by omega)
  obtain ⟨-, b2, b3⟩ := tick H (j := a + 4) (l := a + 5) (by omega) (by omega)
  obtain ⟨r, r1, r2, hr⟩ := actAt H (a := a) (b := a + 1) rfl (by omega) q
  obtain ⟨-, c2, -⟩ := tick H (j := j + 3) (l := a) (by omega) (by omega)
  obtain ⟨-, c3, -⟩ := tick H (j := j) (l := j + 3) (by omega) (by omega)
  have eq := S.restAll j1 (show τ j ≤ r by omega) (by omega) hq fun w w1 w2 => no w w1 (by omega)
  have w0 := S.wpos j1 (by omega : τ j ≤ T)
  have w1 := S.grows3 H (j := j) (b := j + 3) rfl (by omega)
  have w2 := S.wmono (r := τ (j + 3)) (v := r) (by omega) (by omega) (by omega)
  have st := S.strict j1 (show τ j ≤ r by omega) (by omega) hq eq (by linarith)
  obtain ⟨q0, q1, -⟩ := S.pos (τ j) j1 (by omega) q (Or.inl hq)
  rcases S.wait r (by omega) (by omega) q hq hr (no r (by omega) (by omega)) st with ⟨g, hg, gq, t, t0, t1, hid⟩ | hid
  swap
  · rw [eq.1] at hid; linarith
  refine ⟨g, hg, gq, ?_⟩
  by_contra rg
  push Not at rg
  obtain ⟨v, v1, v2, hv⟩ := actAt H (a := a + 4) (b := a + 5) rfl (by omega) g
  have eg := S.restAll (show u ≤ r by omega) (show r ≤ v by omega) (by omega) hg fun w w1 w2 => rg w (by omega) (by omega)
  have eq' := S.restAll (show u ≤ r by omega) (show r ≤ v by omega) (by omega) hq fun w w1 w2 => no w (by omega) (by omega)
  have w3 := S.grows3 H (j := a + 1) (b := a + 4) rfl (by omega)
  have w4 := S.wmono (r := r) (v := τ (a + 1)) (by omega) (by omega) (by omega)
  have w5 := S.wmono (r := τ (a + 4)) (v := v) (by omega) v1 (by omega)
  have wr := S.wpos (r := r) (by omega) (by omega)
  have sg := S.strict (show u ≤ r by omega) (show r ≤ v by omega) (by omega) hg eg (by linarith)
  obtain ⟨-, g1, g2⟩ := S.pos r (by omega) (by omega) g (Or.inl hg)
  have qd := (S.pos r (by omega) (by omega) q (Or.inl hq)).2.2
  have hi : D r g < D r q := by rcases hid with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> nlinarith
  rcases S.wait v (by omega) (by omega) g hg hv (rg v (by omega) (by omega)) sg with ⟨l, hl, lg, t', t0', t1', hid'⟩ | hid'
  · have lq : l = q := by_contra fun lq => S.two l q g hl hq hg lq lg gq.symm
    rw [lq, eg.1, eg.2, eq'.1, eq'.2] at hid'
    rcases hid' with ⟨-, h⟩ | ⟨-, h⟩ <;> nlinarith
  · rw [eg.1] at hid'; linarith

/-- **A robot of the disc that is not beyond the column of `y` moves within fourteen ticks.** -/
theorem moves {j b : ℕ} (e : b = j + 14) (jK : b ≤ K) (hq : I q) (hx : X (τ j) q ≤ X (τ j) y) : ∃ r, τ j ≤ r ∧ r < τ b ∧ X (r + 1) q ≠ X r q := by
  subst e
  by_contra no
  push Not at no
  have tk := fun {a b : ℕ} (h1 : a ≤ b) (h2 : b ≤ K) => tick H h1 h2
  obtain ⟨j1, j2, j3⟩ := tk (show j ≤ j + 14 by omega) jK
  obtain ⟨-, l1, -⟩ := tk (show j + 1 ≤ j + 3 by omega) (by omega)
  obtain ⟨-, l0, -⟩ := tk (show j ≤ j + 1 by omega) (by omega)
  obtain ⟨-, l2, -⟩ := tk (show j + 3 ≤ j + 8 by omega) (by omega)
  obtain ⟨-, l3, -⟩ := tk (show j + 8 ≤ j + 13 by omega) (by omega)
  obtain ⟨-, l4, -⟩ := tk (show j + 13 ≤ j + 14 by omega) (by omega)
  obtain ⟨g, hg, gq, m1, a1, a2, a3⟩ := S.other H (j := j) (a := j + 3) (b := j + 8) rfl le_rfl (by omega) hq fun r r1 r2 => no r r1 (by omega)
  obtain ⟨g', hg', gq', m2, b1, b2, b3⟩ := S.other H (j := j) (a := j + 8) (b := j + 13) rfl (by omega) (by omega) hq fun r r1 r2 => no r r1 (by omega)
  have gg : g' = g := by_contra fun e => S.two g' g q hg' hg hq e gq' gq
  rw [gg] at b3
  obtain ⟨r0, c1, c2, c3⟩ := growAt H (a := j) (b := j + 1) rfl (by omega)
  have place := fun r (h1 : τ j ≤ r) (h2 : r ≤ τ (j + 14)) => S.restAll j1 h1 (by omega) hq fun w w1 w2 => no w w1 (by omega)
  have xq : ∀ r, τ j ≤ r → r ≤ τ (j + 14) → X r q ≤ X r y := fun r h1 h2 => by rw [(place r h1 h2).1, (S.xy (r := r) (by omega) (by omega)).1, ← (S.xy j1 (by omega)).1]; exact hx
  have w0 := S.wpos j1 (by omega : τ j ≤ T)
  have sq : ∀ r, r0 + 1 ≤ r → r ≤ τ (j + 14) → D r q ^ 2 < X r q * (W r - X r q) := fun r h1 h2 =>
    S.strict j1 (by omega) (by omega) hq (place r (by omega) h2) (by linarith [S.wmono j1 c1 (by omega), S.wmono (r := r0 + 1) (v := r) (by omega) h1 (by omega)])
  -- `Clear` stays
  have cl : ∀ r v, r0 + 1 ≤ r → r ≤ v → v ≤ τ (j + 14) → Clear X D W I O R q g r → Clear X D W I O R q g v := fun r v h1 h2 h3 C => by
    induction v, h2 using Nat.le_induction with
    | base => exact C
    | succ v h ih => exact S.clearNext (by omega) (by omega) hq hg gq (no v (by omega) (by omega)) (xq v (by omega) (by omega)) (sq v (by omega) (by omega)) (ih (by omega))
  have al : ∀ r v, r0 + 1 ≤ r → r ≤ v → v ≤ τ (j + 14) → Alone X D W I O g r → Alone X D W I O g v ∨ Clear X D W I O R q g v := fun r v h1 h2 h3 C => by
    induction v, h2 using Nat.le_induction with
    | base => exact Or.inl C
    | succ v h ih =>
      rcases ih (by omega) with C | C
      · exact (S.aloneNext (by omega) (by omega) hq hg gq (no v (by omega) (by omega)) (xq v (by omega) (by omega)) C).imp And.right And.right
      · exact Or.inr (cl v (v + 1) (by omega) (by omega) h3 C)
  have ea : ∀ v, r0 + 1 ≤ v → v ≤ τ (j + 14) → Early X D W g v ∨ Alone X D W I O g v ∨ Clear X D W I O R q g v := fun v h => by
    induction v, h using Nat.le_induction with
    | base => exact fun _ => Or.inl (S.fresh r0 (by omega) (by omega) g hg c3)
    | succ v h ih =>
      intro h3
      rcases ih (by omega) with C | C
      · exact (S.earlyNext (by omega) (by omega) hq hg gq (no v (by omega) (by omega)) (xq v (by omega) (by omega)) C).imp And.right And.right
      · rcases C with C | C
        · exact Or.inr (al v (v + 1) (by omega) (by omega) h3 C)
        · exact Or.inr (Or.inr (cl v (v + 1) (by omega) (by omega) h3 C))
  have s1 : Alone X D W I O g (m1 + 1) ∨ Clear X D W I O R q g (m1 + 1) := by
    rcases ea m1 (by omega) (by omega) with C | C | C
    · exact ((S.earlyNext (by omega) (by omega) hq hg gq (no m1 (by omega) (by omega)) (xq m1 (by omega) (by omega)) C).resolve_left fun h => a3 h.1).2
    · exact al m1 (m1 + 1) (by omega) (by omega) (by omega) C
    · exact Or.inr (cl m1 (m1 + 1) (by omega) (by omega) (by omega) C)
  have s2 : Clear X D W I O R q g (m2 + 1) := by
    have : Alone X D W I O g m2 ∨ Clear X D W I O R q g m2 := s1.elim (al _ m2 (by omega) (by omega) (by omega)) fun C => Or.inr (cl _ m2 (by omega) (by omega) (by omega) C)
    rcases this with C | C
    · exact ((S.aloneNext (by omega) (by omega) hq hg gq (no m2 (by omega) (by omega)) (xq m2 (by omega) (by omega)) C).resolve_left fun h => b3 h.1).2
    · exact cl m2 (m2 + 1) (by omega) (by omega) (by omega) C
  -- `q` is active once more
  obtain ⟨v, v1, v2, hv⟩ := actAt H (a := j + 13) (b := j + 14) rfl (by omega) q
  obtain ⟨-, d1, d2, -⟩ := cl _ v (by omega) (by omega) (by omega) s2
  obtain ⟨q0, q1, q2⟩ := S.pos v (by omega) (by omega) q (Or.inl hq)
  rcases S.wait v (by omega) (by omega) q hq hv (no v (by omega) v2) (sq v (by omega) (by omega)) with ⟨l, hl, lq, t, t0, t1, hid⟩ | hid
  · have lg : l = g := by_contra fun lg => S.two l g q hl hg hq lg lq gq
    rw [lg] at hid
    rcases hid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := d2 (by rw [h1]; nlinarith)
      rw [h1, h2] at this; linarith
    · have := d1 (by rw [h1]; nlinarith [mul_pos t0 (sub_pos.2 q1)])
      rw [h2] at this; nlinarith
  · have e := S.grows3 H (j := j) (b := j + 3) rfl (by omega)
    have e' := S.wmono (r := τ (j + 3)) (v := v) (by omega) (by omega) (by omega)
    have := (S.pos (τ j) j1 (by omega) q (Or.inl hq)).2.1
    rw [(place v (by omega) (by omega)).1] at hid
    linarith

/-! ### Nobody covers `y` for ever -/

omit H in
/-- `h` covers `y` in round `v`, and it came to its place in a round in which `k` was between it and `y`. -/
theorem coverBy (hv : f ∈ act v) (h1 : u ≤ w) (h2 : w ≤ v) (h3 : v < T) (ne : ∀ i, I i → X w i ≠ X w y) (mv : ∀ i, I i → X w i ≤ X w y → ∃ r, w ≤ r ∧ r < v ∧ X (r + 1) i ≠ X r i) :
    ∃ h k, I h ∧ I k ∧ h ≠ k ∧ (∃ t : ℝ, 0 < t ∧ t < 1 ∧ X v h = t * X v y ∧ D v h = t * D v y) ∧
      ∃ r, w ≤ r ∧ r < v ∧ X (r + 1) h ≠ X r h ∧ X v h = X (r + 1) h ∧ D v h = D (r + 1) h ∧ (∀ s, r + 1 ≤ s → s < v → X (s + 1) h = X s h) ∧ X r h < X r k ∧ X r k < X r y := by
  obtain ⟨h, hh, t, t0, t1, e0, e1⟩ := S.cover v (by omega) h3 hv
  have yv := (S.pos v (by omega) h3.le y (Or.inr S.oy)).1
  have hy : X v h < X v y := by rw [e0]; nlinarith
  have back : ∀ r, w ≤ r → r ≤ v → X r h < X r y := fun r r1 r2 => by
    rcases lt_trichotomy (X r h) (X r y) with c | c | c
    · exact c
    · exact absurd c (S.offYAll h1 r1 (by omega) hh (ne h hh))
    · exact absurd (S.beyondAll (by omega) r2 h3.le hh c) (not_lt.2 hy.le)
  have fin := Finset.exists_max_image ((Finset.Ico w v).filter fun r => X (r + 1) h ≠ X r h) id (by
    obtain ⟨r, r1, r2, r3⟩ := mv h hh (back w le_rfl h2).le
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1, r2⟩, r3⟩⟩)
  obtain ⟨r, hr, mx⟩ := fin
  obtain ⟨hr, r3⟩ := Finset.mem_filter.1 hr
  obtain ⟨r1, r2⟩ := Finset.mem_Ico.1 hr
  have rest : ∀ s, r + 1 ≤ s → s < v → X (s + 1) h = X s h := fun s s1 s2 => by
    by_contra c
    have := mx s (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, s2⟩, c⟩)
    simp only [id] at this; omega
  obtain ⟨p1, p2⟩ := S.restAll (show u ≤ r + 1 by omega) (show r + 1 ≤ v by omega) h3.le hh rest
  have yr := S.xy (r := r) (by omega) (by omega)
  have yv' := S.xy (r := v) (by omega) (by omega)
  rcases S.off r (by omega) (by omega) h hh r3 with c | ⟨k, hk, s, s0, s1, k0, k1⟩
  · refine absurd ?_ c
    rw [← p1, ← p2, e0, e1, yr.1, yr.2, yv'.1, yv'.2]; ring
  have xr := back r r1 r2.le
  have kh : X r h < X r k := by rw [k0]; nlinarith
  have ky : X r k < X r y := by rw [k0]; nlinarith
  have hk : I k := hk.resolve_right fun o => absurd (S.outRight (by omega) (by omega) o) (not_le.2 ky)
  exact ⟨h, k, hh, hk, fun e => by rw [e] at kh; exact lt_irrefl _ kh, ⟨t, t0, t1, e0, e1⟩, r, r1, r2, r3, p1, p2, rest, kh, ky⟩

omit S H in
/-- The place of a robot that covers `y`, against the circle of the distance `w` of the ends. -/
theorem coverReal {x d a b t w : ℝ} (a0 : 0 < a) (t0 : 0 < t) (ex : x = t * a) (ed : d = t * b) : (d ^ 2 ≤ x * (w - x) → (a ^ 2 + b ^ 2) * x ≤ a ^ 2 * w) ∧ (d ^ 2 = x * (w - x) → (a ^ 2 + b ^ 2) * x = a ^ 2 * w) := by
  have key : a * (x * (w - x) - d ^ 2) = t * (a ^ 2 * w - (a ^ 2 + b ^ 2) * x) := by rw [ex, ed]; ring
  constructor
  · intro h
    have : 0 ≤ t * (a ^ 2 * w - (a ^ 2 + b ^ 2) * x) := by rw [← key]; exact mul_nonneg a0.le (sub_nonneg.2 h)
    linarith [nonneg_of_mul_nonneg_right this t0]
  · intro h
    rw [h, sub_self, mul_zero] at key
    rcases mul_eq_zero.1 key.symm with e | e <;> linarith

omit H in
/-- **How far the robot `h` nearest to the column of `f` is from it**: `N X ≤ B λ W` before a landing gives `N X ≤ B (4 / 3) λ W` at the landing, and the landing is on the circle. -/
theorem nearLand (h1 : u ≤ r) (h2 : r < T) (hh : I h) (hk : I k) (hx : X r h < X r k) (xy : X r h < X r y) (m : X (r + 1) h ≠ X r h) (go : ¬ X (r + 1) y < X (r + 1) h) {N B μ : ℝ} (N0 : 0 < N) (B0 : 0 < B) (μ0 : 0 < μ)
    (c : (D r h ^ 2 = X r h * (W r - X r h) ∧ 3 * (N * X r h) ≤ 4 * (B * (μ * W r))) ∨ N * X r h ≤ B * (μ * W r)) :
    D (r + 1) h ^ 2 = X (r + 1) h * (W r - X (r + 1) h) ∧ 3 * (N * X (r + 1) h) ≤ 4 * (B * (μ * W r)) := by
  have w := S.wpos h1 h2.le
  have sm := S.small r h1 h2.le
  have yp := (S.pos r h1 h2.le y (Or.inr S.oy)).1
  have xp := (S.pos r h1 h2.le h (Or.inl hh)).1
  obtain ⟨M1, M2⟩ := S.move r h1 h2 h hh m
  have pq : 0 < B * (μ * W r) := by positivity
  rcases (S.disc r h1 h2.le h hh).lt_or_eq with d | d
  · obtain ⟨s, -, -, l⟩ := M1 d
    have c : N * X r h ≤ B * (μ * W r) := c.resolve_left fun h => d.ne h.1
    have e : 3 * X (r + 1) h ≤ 4 * X r h := by linarith [s.1, le_abs_self (X (r + 1) h - X r h)]
    rcases l with l | ⟨v, hv, vh, e⟩ | l
    · exact ⟨l, by nlinarith⟩
    · rcases hv with hv | hv
      · have : v = k := by_contra fun vk => S.two v k h hv hk hh vk vh fun e => by rw [e] at hx; exact lt_irrefl _ hx
        rw [this] at e; linarith
      · linarith [S.outRight h1 h2.le hv]
    · exact absurd l (S.noFlank h1 h2.le hh (Or.inl xy.le))
  · rcases M2 d with ⟨l, -, o, -⟩ | ⟨-, -, e⟩ | ⟨l, e, -⟩
    · refine ⟨l, ?_⟩
      have o := mul_le_mul_of_nonneg_left (o (by linarith)).le N0.le
      rcases c with ⟨-, c⟩ | c <;> linarith
    · linarith
    · exfalso
      refine go ?_
      rw [S.yNext h1 h2]
      have x := (S.pos (r + 1) (by omega) h2 h (Or.inl hh)).1
      by_contra no
      have no := not_lt.1 no
      nlinarith [mul_self_le_mul_self w.le e, mul_pos x x, mul_pos w x]

omit H in
/-- The bound is kept over a round. -/
theorem nearNext (h1 : u ≤ r) (h2 : r < T) (hh : I h) (hk : I k) (hx : X r h < X r k) (xy : X r h < X r y) (go : ¬ X (r + 1) y < X (r + 1) h) {N B μ : ℝ} (N0 : 0 < N) (B0 : 0 < B) (μ0 : 0 < μ)
    (c : (D r h ^ 2 = X r h * (W r - X r h) ∧ 3 * (N * X r h) ≤ 4 * (B * (μ * W r))) ∨ N * X r h ≤ B * (μ * W r)) :
    ((D (r + 1) h ^ 2 = X (r + 1) h * (W (r + 1) - X (r + 1) h) ∧ 3 * (N * X (r + 1) h) ≤ 4 * (B * (μ * W (r + 1)))) ∨ N * X (r + 1) h ≤ B * (μ * W (r + 1))) ∧
      (4 * W r ≤ W (r + 1) → 3 * (N * X (r + 1) h) ≤ B * (μ * W (r + 1))) := by
  have w := S.wpos h1 h2.le
  have pq : 0 < B * (μ * W r) := by positivity
  have grow : 4 * W r ≤ W (r + 1) → 4 * (B * (μ * W r)) ≤ B * (μ * W (r + 1)) := fun e => by nlinarith [mul_le_mul_of_nonneg_left e (mul_pos B0 μ0).le]
  have bd : 3 * (N * X (r + 1) h) ≤ 4 * (B * (μ * W r)) := by
    by_cases m : X (r + 1) h = X r h
    · rw [m]; rcases c with ⟨-, c⟩ | c <;> linarith
    · exact (S.nearLand h1 h2 hh hk hx xy m go N0 B0 μ0 c).2
  refine ⟨?_, fun e => bd.trans (grow e)⟩
  rcases S.wstep r h1 h2 with e | e
  · by_cases m : X (r + 1) h = X r h
    · rw [m, (S.idle r h1 h2 h hh m).1, e]; exact c
    · rw [e]; exact Or.inl (S.nearLand h1 h2 hh hk hx xy m go N0 B0 μ0 c)
  · have := bd.trans (grow e)
    have : 0 < B * (μ * W (r + 1)) := by have := grow e; linarith
    exact Or.inr (by linarith)

/-- **In coordinates: there are no 45 ticks.** -/
theorem absurd45 (hK : 45 ≤ K) : False := by
  have tk := fun {a b : ℕ} (h1 : a ≤ b) (h2 : b ≤ K) => tick H h1 h2
  obtain ⟨u0, t0, -⟩ := tk (show 0 ≤ 14 by omega) (by omega)
  obtain ⟨u14, t14, -⟩ := tk (show 14 ≤ 28 by omega) (by omega)
  obtain ⟨u28, t28, T28⟩ := tk (show 28 ≤ 29 by omega) (by omega)
  obtain ⟨u29, t29, T29⟩ := tk (show 29 ≤ 30 by omega) (by omega)
  obtain ⟨u30, t30, T30⟩ := tk (show 30 ≤ 44 by omega) (by omega)
  obtain ⟨u44, t44, T44⟩ := tk (show 44 ≤ 45 by omega) (by omega)
  -- after 14 ticks nobody is in the column of `y`
  have ne : ∀ i, I i → X (τ 14) i ≠ X (τ 14) y := fun i hi => by
    rcases lt_or_ge (X (τ 0) y) (X (τ 0) i) with c | c
    · exact (S.beyondAll u0 t0 (by omega) hi c).ne'
    · obtain ⟨r, r1, r2, r3⟩ := S.moves H (j := 0) (b := 14) rfl (by omega) hi c
      exact S.offYAll (r := r + 1) (by omega) (by omega) (by omega) hi (S.offY (by omega) (by omega) hi (Or.inr r3))
  have mv : ∀ v, τ 28 ≤ v → ∀ i, I i → X (τ 14) i ≤ X (τ 14) y → ∃ r, τ 14 ≤ r ∧ r < v ∧ X (r + 1) i ≠ X r i := fun v hv i hi hx => by
    obtain ⟨r, r1, r2, r3⟩ := S.moves H (j := 14) (b := 28) rfl (by omega) hi hx
    exact ⟨r, r1, by omega, r3⟩
  obtain ⟨v, v1, v2, hv⟩ := actAt H (a := 28) (b := 29) rfl (by omega) f
  obtain ⟨h, k, hh, hk, hne, ⟨t, tp, -, e0, e1⟩, r, r1, r2, -, -, -, -, o1, o2⟩ := S.coverBy hv u14 (by omega) (by omega) ne (mv v v1)
  -- the order of `h` and `k`
  have ord : ∀ s, r ≤ s → s ≤ T → X s h < X s k ∨ X s y < X s h := fun s s1 s2 => S.orderAll (by omega) s1 s2 hh hk (Or.inl o1)
  -- `h` covers `y` later, too
  obtain ⟨v', a1, a2, ha⟩ := actAt H (a := 44) (b := 45) rfl (by omega) f
  obtain ⟨h', k', hh', hk', hne', ⟨t', tp', tl', e0', e1'⟩, r', b1, b2, b3, b4, b5, b6, o1', o2'⟩ := S.coverBy ha u14 (by omega) (by omega) ne (mv v' (by omega))
  have eh : h' = h := by
    by_contra c
    have c1 : h' = k := by_contra fun c' => S.two h' h k hh' hh hk c c' hne
    have c2 : k' = h := by_contra fun c' => S.two k' h k hk' hh hk c' (fun e => hne' (c1.trans e.symm)) hne
    rw [c1, c2] at o1'
    rw [c2] at o2'
    rcases le_total r r' with l | l
    · rcases ord r' l (by omega) with d | d <;> linarith
    · rcases S.orderAll (by omega) l (by omega) hk hh (Or.inl o1') with d | d <;> linarith
  rw [eh] at e0' e1' b3 b4 b5 b6
  have yv' := (S.pos v' (by omega) (by omega) y (Or.inr S.oy)).1
  -- `h` never goes beyond `y` before `v'`
  have stay : ∀ s, r ≤ s → s ≤ v' → ¬ X s y < X s h := fun s s1 s2 c => by
    have := S.beyondAll (r := s) (v := v') (by omega) s2 (by omega) hh c
    rw [e0'] at this; nlinarith
  have left : ∀ s, r ≤ s → s ≤ v' → X s h < X s k ∧ X s h < X s y := fun s s1 s2 => by
    refine ⟨(ord s s1 (by omega)).resolve_right (stay s s1 s2), lt_of_le_of_ne (not_lt.1 (stay s s1 s2)) (S.offYAll u14 (by omega) (by omega) hh (ne h hh))⟩
  -- the bound for the place of `h`
  have yv := S.pos v (by omega) (by omega) y (Or.inr S.oy)
  set B := X u y ^ 2 with hB
  set N := X u y ^ 2 + D u y ^ 2 with hN
  have ev := S.xy (r := v) (by omega) (by omega)
  have ev' := S.xy (r := v') (by omega) (by omega)
  rw [ev.1, ev.2] at yv
  have B0 : 0 < B := pow_pos yv.1 2
  have N0 : 0 < N := by have := sq_nonneg (D u y); rw [hN]; linarith
  have st := (coverReal (w := W v) (S.pos v (by omega) (by omega) y (Or.inr S.oy)).1 tp e0 e1).1 (S.disc v (by omega) (by omega) h hh)
  rw [ev.1, ev.2] at st
  have L : ∀ {μ : ℝ} {s s' : ℕ}, 0 < μ → v ≤ s → s ≤ s' → s' ≤ v' → ((D s h ^ 2 = X s h * (W s - X s h) ∧ 3 * (N * X s h) ≤ 4 * (B * (μ * W s))) ∨ N * X s h ≤ B * (μ * W s)) →
      ((D s' h ^ 2 = X s' h * (W s' - X s' h) ∧ 3 * (N * X s' h) ≤ 4 * (B * (μ * W s'))) ∨ N * X s' h ≤ B * (μ * W s')) := fun {μ s s'} μ0 h1 h2 h3 c => by
    induction s', h2 using Nat.le_induction with
    | base => exact c
    | succ s' h2 ih => exact (S.nearNext (by omega) (by omega) hh hk (left s' (by omega) (by omega)).1 (left s' (by omega) (by omega)).2 (stay _ (by omega) h3) N0 B0 μ0 (ih (by omega))).1
  obtain ⟨w, w1, w2, w3⟩ := growAt H (a := 29) (b := 30) rfl (by omega)
  have c1 := L (μ := 1) one_pos le_rfl (show v ≤ w by omega) (by omega) (Or.inr (by rw [one_mul]; exact st))
  have c2 := (S.nearNext (r := w) (by omega) (by omega) hh hk (left w (by omega) (by omega)).1 (left w (by omega) (by omega)).2 (stay _ (by omega) (by omega)) N0 B0 one_pos c1).2 w3
  -- `h` moves once more, and its last landing is on the circle, too close to `f`
  obtain ⟨m, m1, m2, m3⟩ := S.moves H (j := 30) (b := 44) rfl (by omega) hh (left (τ 30) (by omega) (by omega)).2.le
  have mr : m ≤ r' := by
    by_contra c
    exact m3 (b6 m (by omega) (by omega))
  have c3 := L (μ := 1 / 3) (by norm_num) (show v ≤ w + 1 by omega) (show w + 1 ≤ r' by omega) (by omega) (Or.inr (by linarith))
  obtain ⟨d1, d2⟩ := S.nearLand (r := r') (by omega) (by omega) hh hk (left r' (by omega) (by omega)).1 (left r' (by omega) (by omega)).2 b3 (stay _ (by omega) (by omega)) N0 B0 (by norm_num : (0 : ℝ) < 1 / 3) c3
  rw [← b4, ← b5] at d1
  have d3 := (coverReal yv' tp' e0' e1').2 d1
  rw [ev'.1, ev'.2, b4] at d3
  have := mul_pos B0 (S.wpos (r := r') (by omega) (by omega))
  linarith

end SixGoalEndsExitPhase

end Two

/-! ## At most two robots in the disc: from runs to coordinates -/

/-- The distance of a place `z` to the column of the end `A` at rest: `o` is `1` for the left end and `-1` for the right one. -/
def sixGoalEndsExitX (o : ℝ) (A z : P) : ℝ := o * (z 0 - A 0)

/-- `f` is the left end and `o = 1`, or it is the right end and `o = -1`. -/
def SixGoalEndsExitSide (o : ℝ) (a b f : Fin n) : Prop := (o = 1 ∧ f = a) ∨ (o = -1 ∧ f = b)

theorem sixGoalEndsExit_xDisc {o : ℝ} {f : Fin n} (hf : SixGoalEndsExitSide o a b f) (H : Pair (-1) p a b) (z : P) :
    (InDisc (p a) (p b) z ↔ (p a 1 - z 1) ^ 2 ≤ sixGoalEndsExitX o (p f) z * (p b 0 - p a 0 - sixGoalEndsExitX o (p f) z)) ∧
      (OnCirc (p a) (p b) z ↔ (p a 1 - z 1) ^ 2 = sixGoalEndsExitX o (p f) z * (p b 0 - p a 0 - sixGoalEndsExitX o (p f) z)) := by
  have lt := fiveQuiet_lt H
  rw [inDisc_iff lt, onCirc_iff lt]
  unfold sixGoalEndsExitX
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> constructor <;> intro h <;> linarith

theorem sixGoalEndsExit_xPos {o : ℝ} {f : Fin n} (hf : SixGoalEndsExitSide o a b f) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) :
    0 < sixGoalEndsExitX o (p f) (p j) ∧ sixGoalEndsExitX o (p f) (p j) < p b 0 - p a 0 ∧ 0 < p a 1 - p j 1 := by
  obtain ⟨h1, h2⟩ := fiveQuiet_strict H hj
  have h3 := fiveQuiet_low H hj
  unfold sixGoalEndsExitX
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem sixGoalEndsExit_xAbs {o : ℝ} {f : Fin n} (hf : SixGoalEndsExitSide o a b f) (A z z' : P) : |sixGoalEndsExitX o A z - sixGoalEndsExitX o A z'| = |z 0 - z' 0| := by
  unfold sixGoalEndsExitX
  rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · congr 1; ring
  · rw [abs_sub_comm]; congr 1; ring

theorem sixGoalEndsExit_xInj {o : ℝ} {f : Fin n} (hf : SixGoalEndsExitSide o a b f) {A z z' : P} : sixGoalEndsExitX o A z = sixGoalEndsExitX o A z' ↔ z 0 = z' 0 := by
  unfold sixGoalEndsExitX
  rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> intro h <;> linarith

/-- The disc is convex: a robot between two robots of the disc is in the disc. -/
theorem sixGoalEndsExit_convex {A B : P} {i l k : Fin n} (hi : InDisc A B (p i)) (hk : InDisc A B (p k)) (h : StageInside.Between p i l k) : InDisc A B (p l) := by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  unfold InDisc at *
  rw [e0, e1]
  nlinarith [mul_le_mul_of_nonneg_left hi (sub_pos.2 t1).le, mul_le_mul_of_nonneg_left hk t0.le, mul_nonneg (mul_pos t0 (sub_pos.2 t1)).le (sq_nonneg (p k 0 - p i 0)),
    mul_nonneg (mul_pos t0 (sub_pos.2 t1)).le (sq_nonneg (p k 1 - p i 1))]

theorem sixGoalEndsExit_endsIn (H : Pair (-1) p a b) : InDisc (p a) (p b) (p a) ∧ InDisc (p a) (p b) (p b) := by
  have lt := fiveQuiet_lt H
  rw [inDisc_iff lt, inDisc_iff lt, H.lev]
  constructor <;> simp

/-- At most two robots between the ends are in the disc. -/
def SixGoalEndsExitTwo (p : Config n) (a b : Fin n) : Prop :=
  ∀ i ∈ fiveQuietInner a b, ∀ k ∈ fiveQuietInner a b, ∀ l ∈ fiveQuietInner a b, InDisc (p a) (p b) (p i) → InDisc (p a) (p b) (p k) → InDisc (p a) (p b) (p l) → i ≠ k → i ≠ l → k ≠ l → False

/-- Who hides a robot or an end in the disc from a robot of the disc is itself in the disc. -/
theorem sixGoalEndsExit_hider (hp : Function.Injective p) (H : Pair (-1) p a b) {i k : Fin n} (hi : i ∈ fiveQuietInner a b) (di : InDisc (p a) (p b) (p i)) (dk : InDisc (p a) (p b) (p k)) (h : ¬ SeesOpaque p i k) :
    ∃ l ∈ fiveQuietInner a b, l ≠ i ∧ l ≠ k ∧ InDisc (p a) (p b) (p l) ∧ StageInside.Between p i l k := by
  obtain ⟨l, l1, l2, l3, l4, B⟩ := sixGoalCircle_hider hp H (fiveQuiet_low H hi) h
  exact ⟨l, fiveQuiet_inner.2 ⟨l1, l2⟩, l3, l4, sixGoalEndsExit_convex di dk B, B⟩

/-- **With at most two robots in the disc a robot of the disc that moves sees both ends**, for every number of robots. -/
theorem sixGoalEndsExit_seesBoth {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (two : SixGoalEndsExitTwo p a b)
    (hj : j ∈ fiveQuietInner a b) (dj : InDisc (p a) (p b) (p j)) (hm : step5 χ n m col τ s p j ≠ p j) : SeesOpaque p j a ∧ SeesOpaque p j b := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  by_cases so : SeesOpaque p j a ∨ SeesOpaque p j b
  · obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs ja jb so).resolve_left hm
    exact ⟨sa, sb⟩
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨d1, d2⟩ := sixGoalEndsExit_endsIn H
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  obtain ⟨l, hl, lj, -, dl, t, t0, t1, e0, -⟩ := sixGoalEndsExit_hider hp H hj dj d1 na
  obtain ⟨k, hk, kj, -, dk, v, v0, v1, f0, -⟩ := sixGoalEndsExit_hider hp H hj dj d2 nb
  refine (two j hj l hl k hk dj dl dk lj.symm kj.symm fun e => ?_).elim
  rw [e, f0] at e0
  nlinarith [mul_pos t0 (sub_pos.2 j0), mul_pos v0 (sub_pos.2 j1)]

/-- If a robot of the disc sees only robots of the circle between the ends, the other robot of the disc is on the circle. -/
theorem sixGoalEndsExit_allCirc (hp : Function.Injective p) (H : Pair (-1) p a b) (two : SixGoalEndsExitTwo p a b) (hj : j ∈ fiveQuietInner a b) (dj : InDisc (p a) (p b) (p j))
    (all : ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) {k : Fin n} (hk : k ∈ fiveQuietInner a b) (kj : k ≠ j) (dk : InDisc (p a) (p b) (p k)) : OnCirc (p a) (p b) (p k) := by
  refine all k hk kj ?_
  by_contra h
  obtain ⟨l, hl, lj, lk, dl, -⟩ := sixGoalEndsExit_hider hp H hj dj dk h
  exact two j hj l hl k hk dj dl dk lj.symm kj.symm lk

/-- Two places of the circle below the ends in one column are one place. -/
theorem sixGoalEndsExit_oneCol {A B x z : P} (hab : A 0 < B 0) (hx : OnCirc A B x) (hz : OnCirc A B z) (lx : x 1 < A 1) (lz : z 1 < A 1) (e : x 0 = z 0) : x = z := by
  have hx := (onCirc_iff hab).1 hx
  have hz := (onCirc_iff hab).1 hz
  rw [e, ← hz] at hx
  have : (A 1 - x 1) ^ 2 = (A 1 - z 1) ^ 2 := by linarith [show (x 1 - A 1) ^ 2 = (A 1 - x 1) ^ 2 by ring, show (z 1 - A 1) ^ 2 = (A 1 - z 1) ^ 2 by ring]
  have := (sq_eq_sq₀ (by linarith) (by linarith)).1 this
  exact P_ext e (by linarith)

/-- **One move of a robot of the disc that sees both ends**, for every number of robots. -/
theorem sixGoalEndsExit_oneMove {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b)
    (dj : InDisc (p a) (p b) (p j)) (sa : SeesOpaque p j a) (sb : SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) {x : P} (ex : step5 χ n m col τ s p j = x) :
    x 0 ≠ p j 0 ∧ (∀ y ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p y) → SeesOpaque p j y → turn (p a) (p y) x ≠ 0 ∧ turn (p b) (p y) x ≠ 0) ∧
      (¬ OnCirc (p a) (p b) (p j) → FiveHiddenShort p j x ∧ x 1 < p j 1 ∧ (OnCirc (p a) (p b) x → ¬ FiveSingleBlindRat (p a) (p b) x) ∧ (OnCirc (p a) (p b) x ∨ FiveQuietReason p j)) ∧
      (OnCirc (p a) (p b) (p j) →
        (OnCirc (p a) (p b) x ∧ FiveHiddenShort p j x ∧ (2 * p j 0 ≠ p a 0 + p b 0 → 0 < (x 0 - p j 0) * (2 * p j 0 - (p a 0 + p b 0))) ∧
          (¬ FiveSingleBlindRat (p a) (p b) x ∨ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k))) ∨
        ((FiveSingleBlindRat (p a) (p b) (p j) ∨ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) ∧ FiveHiddenShort p j x ∧ 5 * |2 * p j 0 - (p a 0 + p b 0)| < 2 * (p b 0 - p a 0)) ∨
        (OnCirc (p a) (p b) x ∧ p b 0 - p a 0 ≤ 3 * (p a 1 - x 1) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k))) := by
  have hab := fiveQuiet_lt H
  have jl := fiveQuiet_low H hj
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have K := sixGoalCircle_kind (m := m) (col := col) (τ := τ) hχ hp H hs hj (Or.inl sa) hm
  have C := fun hC => fiveHidden_circle (m := m) (col := col) (τ := τ) hχ hp H hs hj sa sb hC hm
  rw [ex] at K C hm
  refine ⟨?_, fun y hy oy sy => ?_, fun hC => ?_, fun hC => ?_⟩
  · rcases K with M | F
    · exact M.ne
    · intro e
      rcases C F.circ with ⟨c, up, -⟩ | ⟨-, -, -, -, -, ne, -⟩ | ⟨c, -⟩
      · have := sixGoalEndsExit_oneCol hab c F.circ F.low jl e
        rw [this] at up; exact lt_irrefl _ up
      · exact ne e
      · exact hm (sixGoalEndsExit_oneCol hab c F.circ F.low jl e)
  · have yj : y ≠ j := fun e => oy (e ▸ dj)
    obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
    rcases K with M | F
    · exact ⟨M.off a y ja.symm yj ya.symm sa sy, M.off b y jb.symm yj yb.symm sb sy⟩
    · exact absurd (le_of_eq (F.all y hy yj sy)) oy
  · rcases K with M | F
    · rcases M.kind with ⟨-, l, k⟩ | ⟨h, -⟩
      · exact ⟨M.short, l, M.rat, k.imp id And.left⟩
      · exact absurd h hC
    · exact absurd F.circ hC
  · have full : ¬ FiveQuietMove p a b j x → ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k) := fun h => (K.resolve_left h).all
    rcases C hC with ⟨c, -, sh, o⟩ | ⟨-, -, -, sh, mid, -, all⟩ | ⟨c, -, d, all⟩
    · refine Or.inl ⟨c, sh, o, ?_⟩
      by_cases M : FiveQuietMove p a b j x
      · exact Or.inl (M.rat c)
      · exact Or.inr (full M)
    · refine Or.inr (Or.inl ⟨?_, sh, mid⟩)
      by_cases M : FiveQuietMove p a b j x
      · rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h | ⟨v, vj, sv, ov, -⟩⟩
        · exact absurd hC h
        · exact Or.inl h
        · refine absurd ?_ ov
          by_cases va : v = a
          · rw [va]; exact (sixGoalEndsExit_endsIn H).1
          by_cases vb : v = b
          · rw [vb]; exact (sixGoalEndsExit_endsIn H).2
          exact all v (fiveQuiet_inner.2 ⟨va, vb⟩) vj sv
      · exact Or.inr (full M)
    · exact Or.inr (Or.inr ⟨c, d, all⟩)

/-- **From runs to coordinates.**  In the rounds from `U` to `V` the end `f` rests, no end goes in, the same robots are outside the disc all the time and rest there, at least one and all but at most two; the ends go out by the factor 16 before `u` and by the factor 4 after `T`. -/
theorem sixGoalEndsExit_phase (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) {o : ℝ} {f : Fin n} (hf : SixGoalEndsExitSide o a b f) {U V : ℕ} (Uu : U ≤ u) (uT : u ≤ T) (TV : T ≤ V)
    (P : ∀ r, U ≤ r → r ≤ V → Pair (-1) (c r) a b) (Dp : ∀ r, U ≤ r → r < V → ¬ Departure (c r) (c (r + 1))) (F : ∀ r, U ≤ r → r < V → c (r + 1) f = c r f)
    (din : ∀ r, U ≤ r → r ≤ V → ∀ z ∈ fiveQuietInner a b, (InDisc (c r a) (c r b) (c r z) ↔ InDisc (c U a) (c U b) (c U z)))
    (out : ∀ r, U ≤ r → r < V → ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c U a) (c U b) (c U z) → c (r + 1) z = c r z)
    (two : SixGoalEndsExitTwo (c U) a b) (ex : SixGoalEndsEpochsOut (c U) a b) (w1 : 16 * (c U b 0 - c U a 0) ≤ c u b 0 - c u a 0) (w2 : 4 * (c T b 0 - c T a 0) ≤ c V b 0 - c V a 0) :
    ∃ y, SixGoalEndsExitPhase (fun r i => sixGoalEndsExitX o (c r f) (c r i)) (fun r i => c r a 1 - c r i 1) (fun r => c r b 0 - c r a 0) σ
      (fun i => i ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U i)) (fun i => i ∈ fiveQuietInner a b ∧ ¬ InDisc (c U a) (c U b) (c U i))
      (fun r i => OnCirc (c r a) (c r b) (c r i) ∧ FiveSingleBlindRat (c r a) (c r b) (c r i)) f y u T := by
  -- one round for the ends
  have E := fun r (h1 : U ≤ r) (h2 : r < V) => sixGoalEndsEpochs_ends hχ hr (P r h1 h2.le) (Dp r h1 h2)
  have wst : ∀ r, U ≤ r → r < V → (c (r + 1) a = c r a ∧ c (r + 1) b = c r b) ∨ 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 := fun r h1 h2 => by
    by_cases h : SixGoalEndsMoveRound (c r) (c (r + 1))
    · exact Or.inr ((E r h1 h2).2.2.2.2 h)
    · have := (sixGoalEndsMove_who (P r h1 h2.le)).not.1 h
      push Not at this
      exact Or.inl this
  have mono : ∀ r s, U ≤ r → r ≤ s → s ≤ V → c r b 0 - c r a 0 ≤ c s b 0 - c s a 0 := fun r s h1 h2 => by
    induction s, h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ s h ih => exact fun h' => (ih (by omega)).trans (by obtain ⟨-, k1, k2, -⟩ := E s (by omega) h'; linarith)
  have stay : ∀ r, U ≤ r → r ≤ V → c r f = c U f ∧ c r a 1 = c U a 1 ∧ ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c U a) (c U b) (c U z) → c r z = c U z := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    | succ r h ih =>
      intro h'
      obtain ⟨e1, e2, e3⟩ := ih (by omega)
      exact ⟨(F r h h').trans e1, (E r h h').2.2.2.1.trans e2, fun z hz oz => (out r h h' z hz oz).trans (e3 z hz oz)⟩
  have twoR : ∀ r, U ≤ r → r ≤ V → SixGoalEndsExitTwo (c r) a b := fun r h1 h2 i hi k hk l hl di dk dl => two i hi k hk l hl ((din r h1 h2 i hi).1 di) ((din r h1 h2 k hk).1 dk) ((din r h1 h2 l hl).1 dl)
  -- the closest outside robot
  obtain ⟨z0, hz0, oz0⟩ := ex
  obtain ⟨y, hy, least⟩ := Finset.exists_min_image ((fiveQuietInner a b).filter fun i => ¬ InDisc (c U a) (c U b) (c U i)) (fun i => sixGoalEndsExitX o (c u f) (c u i)) ⟨z0, Finset.mem_filter.2 ⟨hz0, oz0⟩⟩
  obtain ⟨hy, oy⟩ := Finset.mem_filter.1 hy
  have least : ∀ i, i ∈ fiveQuietInner a b ∧ ¬ InDisc (c U a) (c U b) (c U i) → sixGoalEndsExitX o (c u f) (c u y) ≤ sixGoalEndsExitX o (c u f) (c u i) := fun i hi => least i (Finset.mem_filter.2 hi)
  have still : ∀ r, u ≤ r → r ≤ T → ∀ i, i ∈ fiveQuietInner a b ∧ ¬ InDisc (c U a) (c U b) (c U i) → sixGoalEndsExitX o (c r f) (c r i) = sixGoalEndsExitX o (c u f) (c u i) ∧ c r a 1 - c r i 1 = c u a 1 - c u i 1 := fun r h1 h2 i hi => by
    obtain ⟨e1, e2, e3⟩ := stay r (by omega) (by omega)
    obtain ⟨g1, g2, g3⟩ := stay u (by omega) (by omega)
    rw [e1, e2, e3 i hi.1 hi.2, g1, g2, g3 i hi.1 hi.2]; exact ⟨rfl, rfl⟩
  have pos := fun r (h1 : U ≤ r) (h2 : r ≤ V) i (hi : i ∈ fiveQuietInner a b) => sixGoalEndsExit_xPos hf (P r h1 h2) hi
  have xd := fun r (h1 : U ≤ r) (h2 : r ≤ V) z => sixGoalEndsExit_xDisc hf (P r h1 h2) z
  -- a round in which a robot of the disc moves
  have mv : ∀ r, u ≤ r → r < T → ∀ i, i ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U i) → c (r + 1) i ≠ c r i → ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ c (r + 1) = step5 χ n m col (σ r) s (c r) ∧
      InDisc (c r a) (c r b) (c r i) ∧ SeesOpaque (c r) i a ∧ SeesOpaque (c r) i b := fun r h1 h2 i hi hm => by
    obtain ⟨s, hs, es⟩ := hr.step r
    have di := (din r (by omega) (by omega) i hi.1).2 hi.2
    rw [es] at hm
    exact ⟨s, hs, es, di, sixGoalEndsExit_seesBoth hχ (hr.inj r) hs (P r (by omega) (by omega)) (twoR r (by omega) (by omega)) hi.1 di hm⟩
  have col0 : ∀ r, u ≤ r → r < T → ∀ i, sixGoalEndsExitX o (c (r + 1) f) (c (r + 1) i) = sixGoalEndsExitX o (c r f) (c r i) ↔ c (r + 1) i 0 = c r i 0 := fun r h1 h2 i => by
    rw [F r (by omega) (by omega)]; exact sixGoalEndsExit_xInj hf
  have idle : ∀ r, u ≤ r → r < T → ∀ i, i ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U i) → c (r + 1) i 0 = c r i 0 → c (r + 1) i = c r i := fun r h1 h2 i hi e => by
    by_contra hm
    obtain ⟨s, hs, es, di, sa, sb⟩ := mv r h1 h2 i hi hm
    exact (sixGoalEndsExit_oneMove hχ (hr.inj r) hs (P r (by omega) (by omega)) hi.1 di sa sb (by rw [← es]; exact hm) (by rw [es])).1 e
  have short : ∀ r, u ≤ r → r < T → ∀ i, i ∈ fiveQuietInner a b → FiveHiddenShort (c r) i (c (r + 1) i) →
      SixGoalEndsExitShort (fun r i => sixGoalEndsExitX o (c r f) (c r i)) (fun r => c r b 0 - c r a 0) (fun i => i ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U i))
        (fun i => i ∈ fiveQuietInner a b ∧ ¬ InDisc (c U a) (c U b) (c U i)) r i := fun r h1 h2 i hi sh => by
    obtain ⟨i0, i1⟩ := fiveQuiet_strict (P r (by omega) (by omega)) hi
    have s1 := sh a i0.ne
    have s2 := sh b i1.ne'
    rw [abs_of_neg (sub_neg.2 i0)] at s1
    rw [abs_of_pos (sub_pos.2 i1)] at s2
    have e := sixGoalEndsExit_xAbs hf (c r f) (c (r + 1) i) (c r i)
    unfold SixGoalEndsExitShort
    simp only [F r (show U ≤ r by omega) (show r < V by omega), e]
    refine ⟨?_, ?_, fun k _ hk => ?_⟩
    · unfold sixGoalEndsExitX; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · unfold sixGoalEndsExitX; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · rw [sixGoalEndsExit_xAbs hf]
      have := sh k fun h => hk ((sixGoalEndsExit_xInj hf).2 h)
      linarith
  have low : ∀ r, U ≤ r → r ≤ V → ∀ {k i : Fin n}, i ∈ fiveQuietInner a b → c r k 1 ≤ c r i 1 → k ∈ fiveQuietInner a b := fun r h1 h2 k i hi h => by
    have := fiveQuiet_low (P r h1 h2) hi
    exact fiveQuiet_inner.2 ⟨fun e => by rw [e] at h; linarith, fun e => by rw [e, (P r h1 h2).lev] at h; linarith⟩
  have cls : ∀ {k : Fin n}, k ∈ fiveQuietInner a b → (k ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U k)) ∨ (k ∈ fiveQuietInner a b ∧ ¬ InDisc (c U a) (c U b) (c U k)) := fun {k} hk => by
    by_cases h : InDisc (c U a) (c U b) (c U k)
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr ⟨hk, h⟩
  refine ⟨y, ?_⟩
  constructor
  case wstep =>
    intro r h1 h2
    exact (wst r (by omega) (by omega)).imp (fun h => by simp only [h.1, h.2]) id
  case pos => exact fun r h1 h2 i hi => pos r (by omega) (by omega) i (hi.elim And.left And.left)
  case two => exact fun i j k hi hj hk => two i hi.1 j hj.1 k hk.1 hi.2 hj.2 hk.2
  case oy => exact ⟨hy, oy⟩
  case still => exact still
  case least => exact least
  case deep =>
    intro r h1 h2 i hi
    have o1 := (xd V (by omega) le_rfl (c V i)).1.not.1 fun h => hi.2 ((din V (by omega) le_rfl i hi.1).1 h)
    obtain ⟨e1, e2, e3⟩ := stay r (by omega) (by omega)
    obtain ⟨g1, g2, g3⟩ := stay V (by omega) le_rfl
    obtain ⟨p1, p2, -⟩ := pos r (by omega) (by omega) i hi.1
    have m1 := mono r T (by omega) h2 TV
    rw [g1, g2, g3 i hi.1 hi.2] at o1
    rw [e1, e3 i hi.1 hi.2] at p1 p2
    simp only [e1, e2, e3 i hi.1 hi.2]
    nlinarith [not_le.1 o1]
  case small =>
    intro r h1 h2
    obtain ⟨e1, e2, e3⟩ := stay r (by omega) (by omega)
    obtain ⟨-, p2, -⟩ := pos U le_rfl (by omega) y hy
    have m1 := mono u r Uu h1 (by omega)
    simp only [e1, e3 y hy oy]
    linarith
  case disc => exact fun r h1 h2 i hi => (xd r (by omega) (by omega) (c r i)).1.1 ((din r (by omega) (by omega) i hi.1).2 hi.2)
  case cover =>
    intro r h1 h2 hs
    have H := P r (by omega) (by omega)
    have oyr : ¬ InDisc (c r a) (c r b) (c r y) := fun h => oy ((din r (by omega) (by omega) y hy).1 h)
    have lt := fiveQuiet_lt H
    have Fr := F r (by omega) (by omega)
    obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
    have ns : ¬ SeesOpaque (c r) f y := fun sy => by
      rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have := (sixGoalEndsMove_outIff hχ hr H).2 ⟨hs, y, ya, yb, sy, fun h => oyr ((inDisc_iff lt).2 h)⟩
        rw [Fr] at this; exact lt_irrefl _ this
      · have := (sixGoalEndsMove_outIff hχ hr (fiveSettledRun_right H)).2 ⟨hs, y, yb, ya, sy, fun h => oyr ((inDisc_iff lt).2 (by unfold Cap at h; rw [H.lev] at h; linarith))⟩
        rw [Fr] at this; exact lt_irrefl _ this
    obtain ⟨l, l1, l2, ly, lf, t, t0, t1, e0, e1⟩ := sixGoalCircle_hider (hr.inj r) H (fiveQuiet_low H hy) fun h => ns (StageInside.sees_symm h)
    have hl : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨l1, l2⟩
    have f1 : c r f 1 = c r a 1 := by rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [rfl, H.lev]
    have x0 : sixGoalEndsExitX o (c r f) (c r l) = (1 - t) * sixGoalEndsExitX o (c r f) (c r y) := by unfold sixGoalEndsExitX; rw [e0]; ring
    refine ⟨l, (cls hl).resolve_right fun ho => ?_, 1 - t, by linarith, by linarith, x0, ?_⟩
    · have a1 := least l ho
      rw [← (still r h1 h2.le l ho).1, ← (still r h1 h2.le y ⟨hy, oy⟩).1, x0] at a1
      nlinarith [(pos r (by omega) (by omega) y hy).1]
    · show c r a 1 - c r l 1 = (1 - t) * (c r a 1 - c r y 1)
      rw [e1, f1]; ring
  case idle =>
    intro r h1 h2 i hi e
    have e' := idle r h1 h2 i hi ((col0 r h1 h2 i).1 e)
    refine ⟨by simp only [e', (E r (by omega) (by omega)).2.2.2.1], fun hw hR => ?_⟩
    rcases wst r (by omega) (by omega) with ⟨q1, q2⟩ | q
    · simp only [q1, q2, e'] at hR; exact hR
    · have := fiveQuiet_lt (P r (by omega) (by omega))
      simp only at hw; linarith
  case wait =>
    intro r h1 h2 i hi hs e st
    have H := P r (by omega) (by omega)
    have e' := idle r h1 h2 i hi ((col0 r h1 h2 i).1 e)
    have di := (din r (by omega) (by omega) i hi.1).2 hi.2
    obtain ⟨p1, p2, p3⟩ := pos r (by omega) (by omega) i hi.1
    have n15 : (n : ℝ) ≤ 15 := by exact_mod_cast hn
    have hid : ∀ v, InDisc (c r a) (c r b) (c r v) → c r v 1 = c r a 1 → ¬ SeesOpaque (c r) i v → ∃ l, (l ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U l)) ∧ l ≠ i ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        sixGoalEndsExitX o (c r f) (c r l) = sixGoalEndsExitX o (c r f) (c r i) + t * (sixGoalEndsExitX o (c r f) (c r v) - sixGoalEndsExitX o (c r f) (c r i)) ∧ c r a 1 - c r l 1 = (1 - t) * (c r a 1 - c r i 1) := fun v dv v1 nv => by
      obtain ⟨l, hl, li, -, dl, t, t0, t1, e0, e1⟩ := sixGoalEndsExit_hider (hr.inj r) H hi.1 di dv nv
      exact ⟨l, ⟨hl, (din r (by omega) (by omega) l hl).1 dl⟩, li, t, t0, t1, by unfold sixGoalEndsExitX; rw [e0]; ring, by rw [e1, v1]; ring⟩
    obtain ⟨da, db⟩ := sixGoalEndsExit_endsIn H
    have near : ∀ v, (v = a ∨ v = b) → ¬ SeesOpaque (c r) i v → SixGoalEndsExitHid (fun r i => sixGoalEndsExitX o (c r f) (c r i)) (fun r i => c r a 1 - c r i 1) (fun r => c r b 0 - c r a 0)
        (fun i => i ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U i)) r i := fun v hv nv => by
      obtain ⟨l, hl, li, t, t0, t1, e0, e1⟩ := hid v (by rcases hv with rfl | rfl <;> assumption) (by rcases hv with rfl | rfl; exacts [rfl, H.lev]) nv
      have xv : sixGoalEndsExitX o (c r f) (c r v) = 0 ∨ sixGoalEndsExitX o (c r f) (c r v) = c r b 0 - c r a 0 := by
        unfold sixGoalEndsExitX
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl
        · left; ring
        · right; ring
        · right; ring
        · left; ring
      rcases xv with xv | xv
      · exact ⟨l, hl, li, 1 - t, by linarith, by linarith, Or.inl ⟨by simp only [e0, xv]; ring, e1⟩⟩
      · exact ⟨l, hl, li, t, t0, t1, Or.inr ⟨by simp only [e0, xv], e1⟩⟩
    by_cases sa : SeesOpaque (c r) i a
    swap
    · exact Or.inl (near a (Or.inl rfl) sa)
    by_cases sb : SeesOpaque (c r) i b
    swap
    · exact Or.inl (near b (Or.inr rfl) sb)
    right
    obtain ⟨s, hs', es⟩ := hr.step r
    rw [es] at e'
    have G := sixGoalEndsExit_legal hχ (hr.inj r) H hs' hs hi.1 sa sb di (fun h => st.ne ((xd r (by omega) (by omega) (c r i)).2.1 h)) e'
    have : c r b 0 - c r a 0 ≤ 4 * n * sixGoalEndsExitX o (c r f) (c r i) := by
      unfold sixGoalEndsExitX
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [G.1]
      · linarith [G.2]
    exact this.trans (by nlinarith)
  case fresh =>
    intro r h1 h2 i hi hw
    have H := P r (by omega) (by omega)
    have H' := P (r + 1) (by omega) (by omega)
    have lt := fiveQuiet_lt H
    have di := (din r (by omega) (by omega) i hi.1).2 hi.2
    obtain ⟨-, g1, g2, g3, -⟩ := E r (by omega) (by omega)
    have N : SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) i) := by
      by_cases hm : c (r + 1) i = c r i
      · rw [hm]; exact sixGoalEndsEpochs_nearOf lt di
      · obtain ⟨s, hs, es, -, sa, -⟩ := mv r h1 h2 i hi hm
        rw [es] at hm ⊢
        exact sixGoalEndsEpochs_landing hχ (hr.inj r) hs H hi.1 (Or.inl sa) hm
    have l' := fiveQuiet_low H' hi.1
    rw [g3] at l'
    have sq : 0 < (c (r + 1) i 1 - c r a 1) ^ 2 := pow_pos (sub_pos.2 l') 2 |>.trans_eq (by ring)
    have y0 : c r a 0 < c (r + 1) i 0 := lt_of_le_of_ne N.left fun h => by have := N.toA; rw [← h, sub_self, mul_zero] at this; linarith
    have y1 : c (r + 1) i 0 < c r b 0 := lt_of_le_of_ne N.right fun h => by have := N.toB; rw [h, sub_self, mul_zero] at this; linarith
    have D1 := (xd (r + 1) (by omega) (by omega) _).1.1 (sixGoalEndsEpochs_inside lt N g1 g2 g3 hw)
    have D2 := fun h => sixGoalEndsEpochs_off N y0 y1 g1 g2 g3 hw ((xd (r + 1) (by omega) (by omega) _).2.2 h)
    refine ⟨lt_of_le_of_ne D1 D2, ?_⟩
    have Fr := F r (by omega) (by omega)
    simp only [Fr]
    unfold sixGoalEndsExitX
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  case move =>
    intro r h1 h2 i hi hne
    have H := P r (by omega) (by omega)
    have hm : c (r + 1) i ≠ c r i := fun h => hne ((col0 r h1 h2 i).2 (by rw [h]))
    obtain ⟨s, hs, es, di, sa, sb⟩ := mv r h1 h2 i hi hm
    obtain ⟨-, -, M1, M2⟩ := sixGoalEndsExit_oneMove hχ (hr.inj r) hs H hi.1 di sa sb (by rw [← es]; exact hm) (show _ = c (r + 1) i by rw [es])
    have a1 := (E r (by omega) (by omega)).2.2.2.1
    have Fr := F r (by omega) (by omega)
    have cj := (xd r (by omega) (by omega) (c r i)).2
    have cx := (xd r (by omega) (by omega) (c (r + 1) i)).2
    have li := fiveQuiet_low H hi.1
    have all : (∀ k ∈ fiveQuietInner a b, k ≠ i → SeesOpaque (c r) i k → OnCirc (c r a) (c r b) (c r k)) → ∀ k, (k ∈ fiveQuietInner a b ∧ InDisc (c U a) (c U b) (c U k)) → k ≠ i →
        (c r a 1 - c r k 1) ^ 2 = sixGoalEndsExitX o (c r f) (c r k) * (c r b 0 - c r a 0 - sixGoalEndsExitX o (c r f) (c r k)) := fun h k hk ki =>
      (xd r (by omega) (by omega) (c r k)).2.1 (sixGoalEndsExit_allCirc (hr.inj r) H (twoR r (by omega) (by omega)) hi.1 di h hk.1 ki ((din r (by omega) (by omega) k hk.1).2 hk.2))
    -- rational places after the round
    have nR : (OnCirc (c r a) (c r b) (c (r + 1) i) → ¬ FiveSingleBlindRat (c r a) (c r b) (c (r + 1) i)) → ¬ (OnCirc (c (r + 1) a) (c (r + 1) b) (c (r + 1) i) ∧ FiveSingleBlindRat (c (r + 1) a) (c (r + 1) b) (c (r + 1) i)) := by
      rintro h ⟨h3, h4⟩
      rcases wst r (by omega) (by omega) with ⟨q1, q2⟩ | q
      · rw [q1, q2] at h3 h4; exact h h3 h4
      · obtain ⟨-, g1, g2, g3, -⟩ := E r (by omega) (by omega)
        have N : SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) i) := by
          rw [es] at hm ⊢
          exact sixGoalEndsEpochs_landing hχ (hr.inj r) hs H hi.1 (Or.inl sa) hm
        have l' := fiveQuiet_low (P (r + 1) (by omega) (by omega)) hi.1
        rw [g3] at l'
        have sq : 0 < (c (r + 1) i 1 - c r a 1) ^ 2 := pow_pos (sub_pos.2 l') 2 |>.trans_eq (by ring)
        have y0 : c r a 0 < c (r + 1) i 0 := lt_of_le_of_ne N.left fun h => by have := N.toA; rw [← h, sub_self, mul_zero] at this; linarith
        have y1 : c (r + 1) i 0 < c r b 0 := lt_of_le_of_ne N.right fun h => by have := N.toB; rw [h, sub_self, mul_zero] at this; linarith
        exact sixGoalEndsEpochs_off N y0 y1 g1 g2 g3 q h3
    unfold SixGoalEndsExitMove
    simp only [a1, Fr]
    have sh := short r h1 h2 i hi.1
    constructor
    · intro st
      obtain ⟨m1, m2, m3, m4⟩ := M1 fun h => st.ne (cj.1 h)
      refine ⟨sh m1, by linarith, by have := nR m3; rw [← a1] at *; exact this, ?_⟩
      rcases m4 with m4 | ⟨k, ki, -, k0, k1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
      · exact Or.inl (cx.1 m4)
      · exact Or.inr (Or.inl ⟨k, cls (low r (by omega) (by omega) hi.1 k1.le), ki, (sixGoalEndsExit_xInj hf).2 k0⟩)
      · have hk := cls (low r (by omega) (by omega) hi.1 k1.le)
        have hl := cls (low r (by omega) (by omega) hi.1 l1.le)
        refine Or.inr (Or.inr ?_)
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨k, l, hk, hl, by rw [k1], by rw [l1], by unfold sixGoalEndsExitX; linarith, by unfold sixGoalEndsExitX; linarith⟩
        · exact ⟨l, k, hl, hk, by rw [l1], by rw [k1], by unfold sixGoalEndsExitX; linarith, by unfold sixGoalEndsExitX; linarith⟩
    · intro ci
      rcases M2 (cj.2 ci) with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
      · refine Or.inl ⟨cx.1 m1, sh m2, fun h => ?_, m4.imp (fun h => nR fun _ => h) all⟩
        have := m3 (fun e => by revert h; unfold sixGoalEndsExitX; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h <;> linarith)
        revert h
        unfold sixGoalEndsExitX
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h
        · by_contra no; nlinarith
        · by_contra no; nlinarith
      · refine Or.inr (Or.inl ⟨m1.imp (fun h => ⟨cj.2 ci, h⟩) all, sh m2, ?_⟩)
        obtain ⟨m4, m5⟩ := abs_lt.1 (show |2 * c r i 0 - (c r a 0 + c r b 0)| < 2 / 5 * (c r b 0 - c r a 0) by linarith)
        unfold sixGoalEndsExitX
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      · exact Or.inr (Or.inr ⟨cx.1 m1, m2, all m3⟩)
  case off =>
    intro r h1 h2 i hi hne
    have H := P r (by omega) (by omega)
    have hm : c (r + 1) i ≠ c r i := fun h => hne ((col0 r h1 h2 i).2 (by rw [h]))
    obtain ⟨s, hs, es, di, sa, sb⟩ := mv r h1 h2 i hi hm
    have a1 := (E r (by omega) (by omega)).2.2.2.1
    have Fr := F r (by omega) (by omega)
    have oyr : ¬ InDisc (c r a) (c r b) (c r y) := fun h => oy ((din r (by omega) (by omega) y hy).1 h)
    by_cases sy : SeesOpaque (c r) i y
    · left
      obtain ⟨t1, t2⟩ := (sixGoalEndsExit_oneMove hχ (hr.inj r) hs H hi.1 di sa sb (by rw [← es]; exact hm) (show _ = c (r + 1) i by rw [es])).2.1 y hy oyr sy
      simp only [a1, Fr]
      intro e
      have lev := H.lev
      unfold sixGoalEndsExitX at e
      unfold turn at t1 t2
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t1 (by linarith)
      · exact t2 (by rw [lev]; linarith)
    · right
      obtain ⟨l, l1, l2, -, -, t, t0, t1, e0, e1⟩ := sixGoalCircle_hider (hr.inj r) H (fiveQuiet_low H hi.1) sy
      exact ⟨l, cls (fiveQuiet_inner.2 ⟨l1, l2⟩), t, t0, t1, by simp only [sixGoalEndsExitX]; rw [e0]; ring, by simp only; rw [e1]; ring⟩

/-! ## At most two robots in the disc: the count in epochs -/

/-- The robots between the ends that are in the disc. -/
def sixGoalEndsExitIn (p : Config n) (a b : Fin n) : Finset (Fin n) := (fiveQuietInner a b).filter fun z => InDisc (p a) (p b) (p z)

/-- In the window no robot between the ends lands outside the disc over the ends of the next round. -/
def SixGoalEndsExitNoExit (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Prop :=
  ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, c (r + 1) z ≠ c r z → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)

/-- While no end goes in and nobody lands outside, the `Pair` stays, the ends only go out on their level, and nobody leaves the disc. -/
theorem sixGoalEndsExit_grow (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (L : SixGoalEndsExitNoExit c a b u T) :
    ∀ r, u ≤ r → r ≤ T → Pair (-1) (c r) a b ∧ c r a 0 ≤ c u a 0 ∧ c u b 0 ≤ c r b 0 ∧ c r a 1 = c u a 1 ∧ sixGoalEndsExitIn (c u) a b ⊆ sixGoalEndsExitIn (c r) a b := by
  intro r ur
  induction r, ur using Nat.le_induction with
  | base => exact fun _ => ⟨H, le_rfl, le_rfl, rfl, Finset.Subset.refl _⟩
  | succ r ur ih =>
    intro rT
    obtain ⟨P, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨P', k1, k2, k3, -⟩ := sixGoalEndsEpochs_ends hχ hr P (D r ur rT)
    refine ⟨P', k1.trans h1, h2.trans k2, k3.trans h3, fun z hz => ?_⟩
    obtain ⟨hz, dz⟩ := Finset.mem_filter.1 (h4 hz)
    refine Finset.mem_filter.2 ⟨hz, ?_⟩
    by_cases e : c (r + 1) z = c r z
    swap
    · exact L r ur rT z hz e
    obtain ⟨z0, z1⟩ := fiveQuiet_strict P hz
    rw [inDisc_iff (fiveQuiet_lt P)] at dz
    rw [e, inDisc_iff (fiveQuiet_lt P'), k3]
    exact dz.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

/-- **If one end goes out and later the other one, somebody comes into the disc**, for every number of robots. -/
theorem sixGoalEndsExit_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (L : SixGoalEndsExitNoExit c a b u T)
    {e f : Fin n} (ef : (e = a ∧ f = b) ∨ (e = b ∧ f = a)) {r r' : ℕ} (ur : u ≤ r) (rr : r < r') (rT : r' < T) (Me : c (r + 1) e ≠ c r e) (Mf : c (r' + 1) f ≠ c r' f) :
    sixGoalEndsExitIn (c u) a b ⊂ sixGoalEndsExitIn (c T) a b := by
  refine (sixGoalEndsExit_grow hχ hr H D L T (by omega) le_rfl).2.2.2.2.ssubset_of_ne fun same => ?_
  have G := sixGoalEndsExit_grow hχ hr H D L
  -- who is outside once is outside all the time, and rests
  have out : ∀ s, u ≤ s → s ≤ T → ∀ s', u ≤ s' → s' ≤ T → ∀ z ∈ fiveQuietInner a b, InDisc (c s a) (c s b) (c s z) → InDisc (c s' a) (c s' b) (c s' z) := fun s h1 h2 s' h1' h2' z hz dz => by
    have g := (sixGoalEndsExit_grow hχ hr (G s h1 h2).1 (fun r a1 a2 => D r (h1.trans a1) a2) (fun r a1 a2 => L r (h1.trans a1) a2) T h2 le_rfl).2.2.2.2 (Finset.mem_filter.2 ⟨hz, dz⟩)
    rw [← show sixGoalEndsExitIn (c u) a b = sixGoalEndsExitIn (c T) a b from same] at g
    exact (Finset.mem_filter.1 ((G s' h1' h2').2.2.2.2 g)).2
  have rest : ∀ s, u ≤ s → s < T → ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c u a) (c u b) (c u z) → c (s + 1) z = c s z := fun s h1 h2 z hz oz => by
    by_contra m
    exact oz (out (s + 1) (by omega) h2 u le_rfl (by omega) z hz (L s h1 h2 z hz m))
  have restAll : ∀ s, r ≤ s → s ≤ T → ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c u a) (c u b) (c u z) → c s z = c r z := fun s h1 => by
    induction s, h1 using Nat.le_induction with
    | base => exact fun _ _ _ _ => rfl
    | succ s h ih => exact fun h' z hz oz => (rest s (by omega) h' z hz oz).trans (ih (by omega) z hz oz)
  have Pu := (G r ur (by omega)).1
  have P1 := (G (r + 1) (by omega) (by omega)).1
  have P' := (G r' (by omega) (by omega)).1
  obtain ⟨-, a1, b1, l1, -⟩ := sixGoalEndsExit_grow hχ hr P1 (fun r a1 a2 => D r (by omega) a2) (fun r a1 a2 => L r (by omega) a2) r' (by omega) (by omega)
  obtain ⟨P2, a2, b2, l2, -⟩ := sixGoalEndsEpochs_ends hχ hr P' (D r' (by omega) rT)
  obtain ⟨-, ea, eb, -⟩ := sixGoalEndsEpochs_ends hχ hr Pu (D r ur (by omega))
  -- `e` sees somebody outside, who is then settled for `e`
  obtain ⟨j, hj, oj, se⟩ : ∃ j ∈ fiveQuietInner a b, ¬ InDisc (c u a) (c u b) (c u j) ∧ FiveOutsideSettled (c (r + 1)) e j := by
    have lt := fiveQuiet_lt Pu
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases fiveBills_end hχ hr Pu (by linarith) with h | ⟨h0, h, -⟩
      · exact absurd h Me
      have go := fiveFarWidth_pos Pu
      obtain ⟨-, j, j1, j2, sj, o⟩ := (sixGoalEndsMove_outIff hχ hr Pu).1 (by linarith)
      have hj := fiveQuiet_inner.2 ⟨j1, j2⟩
      have oj : ¬ InDisc (c u e) (c u f) (c u j) := fun h => o ((inDisc_iff lt).1 (out u le_rfl (by omega) r ur (by omega) j hj h))
      exact ⟨j, hj, oj, fiveOutside_seen hr Pu (by linarith) j1 j2 sj (rest r ur (by omega) j hj oj) h0⟩
    · have Q := fiveSettledRun_right Pu
      rcases fiveBills_end hχ hr Q (by linarith) with h | ⟨h0, h, -⟩
      · exact absurd h Me
      have go := fiveFarWidth_pos Q
      obtain ⟨-, j, j1, j2, sj, o⟩ := (sixGoalEndsMove_outIff hχ hr Q).1 (by linarith)
      have hj := fiveQuiet_inner.2 ⟨j2, j1⟩
      have oj : ¬ InDisc (c u f) (c u e) (c u j) := fun h => o (by
        have h := (inDisc_iff lt).1 (out u le_rfl (by omega) r ur (by omega) j hj h)
        unfold Cap; rw [Pu.lev]; linarith)
      exact ⟨j, hj, oj, fiveOutside_seen hr Q (by linarith) j1 j2 sj (rest r ur (by omega) j hj oj) h0⟩
  obtain ⟨j0, j1⟩ := fiveQuiet_strict P1 hj
  have z1 : c (r + 1) j = c r j := restAll _ (by omega) (by omega) j hj oj
  have z2 : c (r' + 1) j = c r j := restAll _ (by omega) (by omega) j hj oj
  have lv := P2.lev
  have lv' := P1.lev
  have lv2 := P'.lev
  have both : FiveOutsideSettled (c (r' + 1)) a j ∧ FiveOutsideSettled (c (r' + 1)) b j := by
    unfold FiveOutsideSettled at se ⊢
    rw [z2]
    rw [z1] at se j0 j1
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases fiveBills_end hχ hr (fiveSettledRun_right P') (by linarith) with h | ⟨-, h, -⟩
      · exact absurd h Mf
      unfold fiveFarWidth at h
      rw [abs_of_neg (by linarith)] at se
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith), lv, l2, l1]
      constructor <;> linarith
    · rcases fiveBills_end hχ hr P' (by linarith) with h | ⟨-, h, -⟩
      · exact absurd h Mf
      unfold fiveFarWidth at h
      rw [abs_of_pos (by linarith)] at se
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith), lv, l2, l1]
      constructor <;> linarith
  exact oj (out (r' + 1) (by omega) rT u le_rfl (by omega) j hj (fiveOutside_both P2 hj both.1 both.2))

/-- **49 epochs with a way out bring somebody into the disc**, if no end goes in, nobody lands outside, and at most two robots are in the disc at the start of them and stay the only ones. -/
theorem sixGoalEndsExit_block (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) {lo : ℕ} {g : ℕ → ℕ} (g0 : lo ≤ g 0) (gs : ∀ j, j < 48 → g j < g (j + 1)) (gN : g 48 < N)
    (B : ∀ j, j ≤ 48 → SixGoalEndsExitBusy c t (g j)) (H : Pair (-1) (c (t lo)) a b) (D : ∀ r, t lo ≤ r → r < t (g 48 + 1) → ¬ Departure (c r) (c (r + 1)))
    (L : SixGoalEndsExitNoExit c a b (t lo) (t (g 48 + 1))) (two : SixGoalEndsExitTwo (c (t lo)) a b) : sixGoalEndsExitIn (c (t lo)) a b ⊂ sixGoalEndsExitIn (c (t (g 48 + 1))) a b := by
  by_contra no
  have gm : ∀ i k, i ≤ k → k ≤ 48 → g i + (k - i) ≤ g k := fun i k h => by
    induction k, h using Nat.le_induction with
    | base => intro _; omega
    | succ k h ih => intro h'; have := ih (by omega); have := gs k (by omega); omega
  have mono := fun {i k : ℕ} (ik : i ≤ k) (kN : k ≤ N) => sixGoalEndsExit_mono hE ik kN
  have G := sixGoalEndsExit_grow hχ hr H D L
  set V := t (g 48 + 1) with hV
  have tg : ∀ j, j ≤ 48 → t lo ≤ t (g j) ∧ t (g j + 1) ≤ V := fun j hj => ⟨mono (g0.trans (by have := gm 0 j (by omega) hj; omega)) (by have := gm j 48 hj le_rfl; omega), mono (by have := gm j 48 hj le_rfl; omega) gN⟩
  have next : ∀ j, j < 48 → t (g j + 1) ≤ t (g (j + 1)) := fun j hj => mono (gs j hj) (by have := gm (j + 1) 48 (by omega) le_rfl; omega)
  have ep : ∀ j, j ≤ 48 → RoundEpoch σ (t (g j)) (t (g j + 1)) := fun j hj => hE _ (by have := gm j 48 hj le_rfl; omega)
  have same : sixGoalEndsExitIn (c (t lo)) a b = sixGoalEndsExitIn (c V) a b := by
    by_contra h; exact no ((G V ((tg 48 le_rfl).1.trans ((ep 48 le_rfl).1)) le_rfl).2.2.2.2.ssubset_of_ne h)
  -- a robot is in the disc at one time of the window iff it is at every other time
  have din : ∀ s, t lo ≤ s → s ≤ V → ∀ s', t lo ≤ s' → s' ≤ V → ∀ z ∈ fiveQuietInner a b, InDisc (c s a) (c s b) (c s z) → InDisc (c s' a) (c s' b) (c s' z) := fun s h1 h2 s' h1' h2' z hz dz => by
    have g := (sixGoalEndsExit_grow hχ hr (G s h1 h2).1 (fun r a1 a2 => D r (h1.trans a1) a2) (fun r a1 a2 => L r (h1.trans a1) a2) V h2 le_rfl).2.2.2.2 (Finset.mem_filter.2 ⟨hz, dz⟩)
    rw [← same] at g
    exact (Finset.mem_filter.1 ((G s' h1' h2').2.2.2.2 g)).2
  -- the first of them fixes the end that goes out
  obtain ⟨r₀, a0, b0, M₀⟩ := B 0 (by omega)
  have t0 := tg 0 (by omega)
  have t1 := tg 1 (by omega)
  have n0 : t (g 0 + 1) ≤ t (g 1) := next 0 (by omega)
  have e1 := (ep 1 (by omega)).1
  obtain ⟨o, f, hf, F⟩ : ∃ (o : ℝ) (f : Fin n), SixGoalEndsExitSide o a b f ∧ ∀ r, t (g 1) ≤ r → r < V → c (r + 1) f = c r f := by
    have key : ∀ e f, ((e = a ∧ f = b) ∨ (e = b ∧ f = a)) → c (r₀ + 1) e ≠ c r₀ e → ∀ r, t (g 1) ≤ r → r < V → c (r + 1) f = c r f := fun e f ef Me r h1 h2 => by
      by_contra Mf
      exact no (sixGoalEndsExit_both hχ hr H D L ef (r := r₀) (r' := r) (by omega) (by omega) h2 Me Mf)
    rcases (sixGoalEndsMove_who (G r₀ (by omega) (by omega)).1).1 M₀ with h | h
    · exact ⟨-1, b, Or.inr ⟨rfl, rfl⟩, key a b (Or.inl ⟨rfl, rfl⟩) h⟩
    · exact ⟨1, a, Or.inl ⟨rfl, rfl⟩, key b a (Or.inr ⟨rfl, rfl⟩) h⟩
  have wid : ∀ s, t lo ≤ s → ∀ s', s ≤ s' → s' ≤ V → c s b 0 - c s a 0 ≤ c s' b 0 - c s' a 0 := fun s h1 s' h2 h3 => by
    obtain ⟨-, k1, k2, -⟩ := sixGoalEndsExit_grow hχ hr (G s h1 (by omega)).1 (fun r a1 a2 => D r (h1.trans a1) a2) (fun r a1 a2 => L r (h1.trans a1) a2) s' h2 h3
    linarith
  -- each of them makes the ends four times as far apart
  have four : ∀ j, j ≤ 48 → ∃ r, t (g j) ≤ r ∧ r < t (g j + 1) ∧ 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 := fun j hj => by
    obtain ⟨r, h1, h2, M⟩ := B j hj
    have := tg j hj
    exact ⟨r, h1, h2, (sixGoalEndsEpochs_ends hχ hr (G r (by omega) (by omega)).1 (D r (by omega) (by omega))).2.2.2.2 M⟩
  have four' : ∀ j, j ≤ 48 → 4 * (c (t (g j)) b 0 - c (t (g j)) a 0) ≤ c (t (g j + 1)) b 0 - c (t (g j + 1)) a 0 := fun j hj => by
    obtain ⟨r, h1, h2, h3⟩ := four j hj
    have := tg j hj
    linarith [wid (t (g j)) (by omega) r h1 (by omega), wid (r + 1) (by omega) (t (g j + 1)) h2 (by omega)]
  have t2 := tg 2 (by omega)
  have t3 := tg 3 (by omega)
  have t47 := tg 47 (by omega)
  have t48 := tg 48 (by omega)
  have n1 : t (g 1 + 1) ≤ t (g 2) := next 1 (by omega)
  have n2 : t (g 2 + 1) ≤ t (g 3) := next 2 (by omega)
  have n47 : t (g 47 + 1) ≤ t (g 48) := next 47 (by omega)
  have e2 := (ep 2 (by omega)).1
  have e48 := (ep 48 (by omega)).1
  have m3 : t (g 3) ≤ t (g 48) := mono (by have := gm 3 48 (by omega) le_rfl; omega) gN.le
  have w1 := four' 1 (by omega)
  have w2 := four' 2 (by omega)
  have w48 := four' 48 le_rfl
  have w12 := wid _ (by omega) _ n1 (by omega)
  have w23 := wid _ (by omega) _ n2 (by omega)
  have ex := sixGoalEndsEpochs_needOut hχ hr (G r₀ (by omega) (by omega)).1 (D r₀ (by omega) (by omega)) M₀
  obtain ⟨y, Φ⟩ := sixGoalEndsExit_phase hχ hr hn hf (U := t (g 1)) (u := t (g 3)) (T := t (g 48)) (V := V) (by omega) m3 (by omega) (fun r h1 h2 => (G r (by omega) h2).1) (fun r h1 h2 => D r (by omega) h2) F
    (fun r h1 h2 z hz => ⟨din r (by omega) h2 _ (by omega) (by omega) z hz, din _ (by omega) (by omega) r (by omega) h2 z hz⟩)
    (fun r h1 h2 z hz oz => by
      by_contra m
      exact oz (din (r + 1) (by omega) h2 _ (by omega) (by omega) z hz (L r (by omega) h2 z hz m)))
    (fun i hi k hk l hl di dk dl => two i hi k hk l hl (din _ (by omega) (by omega) _ le_rfl (by omega) i hi di) (din _ (by omega) (by omega) _ le_rfl (by omega) k hk dk) (din _ (by omega) (by omega) _ le_rfl (by omega) l hl dl))
    (by obtain ⟨z, hz, oz⟩ := ex; exact ⟨z, hz, fun h => oz (din _ (by omega) (by omega) _ (by omega) (by omega) z hz h)⟩) (by linarith) w48
  refine Φ.absurd45 (τ := fun j => t (g (j + 3))) (K := 45) ⟨le_rfl, le_rfl, fun j hj => ?_, fun j hj i => ?_, fun j hj => ?_⟩ le_rfl
  · exact (ep (j + 3) (by omega)).1.trans (next (j + 3) (by omega))
  · obtain ⟨r, h1, h2, h3⟩ := (ep (j + 3) (by omega)).2 i
    exact ⟨r, h1, h2.trans_le (next (j + 3) (by omega)), h3⟩
  · obtain ⟨r, h1, h2, h3⟩ := four (j + 3) (by omega)
    exact ⟨r, h1, h2.trans_le (next (j + 3) (by omega)), h3⟩

/-- **Two robots in the disc: an end moves in at most 146 epochs**, without a number of moves of the robots between the ends, for all `n ≤ 15`: in a stretch of consecutive epochs from a `Pair` in which no end goes in, no robot between the ends lands outside the disc, and at most two of them are in the disc in each round. -/
theorem sixGoalEndsExit_twoIn (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n ≤ 15) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b) (D : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1)))
    (L : SixGoalEndsExitNoExit c a b (t 0) (t N)) (two : ∀ r, t 0 ≤ r → r ≤ t N → SixGoalEndsExitTwo (c r) a b) : ((Finset.range N).filter (SixGoalEndsExitBusy c t)).card ≤ 146 := by
  set A := (Finset.range N).filter (SixGoalEndsExitBusy c t) with hA
  by_contra big
  have big : 147 ≤ A.card := by omega
  let g : ℕ → ℕ := fun i => if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have gm : ∀ i, i < 147 → g i < N ∧ SixGoalEndsExitBusy c t (g i) := fun i hi => by
    have h : i < A.card := by omega
    have := Finset.orderEmbOfFin_mem A rfl ⟨i, h⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hA.le this)
    simp only [g, dite_eq_left h]
    exact ⟨Finset.mem_range.1 h1, h2⟩
  have gs : ∀ i, i + 1 < 147 → g i < g (i + 1) := fun i hi => by
    simp only [g, dite_eq_left (show i < A.card by omega), dite_eq_left (show i + 1 < A.card by omega)]
    exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  have mono := fun {i k : ℕ} (ik : i ≤ k) (kN : k ≤ N) => sixGoalEndsExit_mono hE ik kN
  -- after `49 q` of them at least `q` robots are in the disc
  have key : ∀ q, q ≤ 3 → ∃ w, w ≤ N ∧ (q < 3 → w ≤ g (49 * q)) ∧ q ≤ (sixGoalEndsExitIn (c (t w)) a b).card := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨0, by omega, fun _ => by omega, by omega⟩
    | succ q ih =>
      intro hq
      obtain ⟨w, w1, w2, w3⟩ := ih (by omega)
      have G48 := gm (49 * q + 48) (by omega)
      have T1 := mono (show 0 ≤ w by omega) w1
      have T2 := mono (show g (49 * q + 48) + 1 ≤ N from G48.1) le_rfl
      have T3 := mono w1 le_rfl
      have := sixGoalEndsExit_block hχ hr hn hE (lo := w) (g := fun j => g (49 * q + j)) (w2 (by omega)) (fun j hj => gs (49 * q + j) (by omega)) G48.1 (fun j hj => (gm (49 * q + j) (by omega)).2)
        (sixGoalEndsExit_grow hχ hr H D L _ T1 T3).1 (fun r h1 h2 => D r (T1.trans h1) (h2.trans_le T2)) (fun r h1 h2 => L r (T1.trans h1) (h2.trans_le T2)) (two _ T1 T3)
      refine ⟨g (49 * q + 48) + 1, G48.1, fun h => ?_, by have := Finset.card_lt_card this; omega⟩
      have := gs (49 * q + 48) (by omega)
      rw [show 49 * (q + 1) = 49 * q + 48 + 1 by ring]; exact this
  obtain ⟨w, w1, -, w3⟩ := key 3 le_rfl
  obtain ⟨i, k, l, hi, hk, hl, ik, il, kl⟩ := Finset.two_lt_card_iff.1 (show 2 < _ from w3)
  obtain ⟨hi, di⟩ := Finset.mem_filter.1 hi
  obtain ⟨hk, dk⟩ := Finset.mem_filter.1 hk
  obtain ⟨hl, dl⟩ := Finset.mem_filter.1 hl
  exact two (t w) (mono (by omega) w1) (mono w1 le_rfl) i hi k hk l hl di dk dl ik il kl

/-- **Six robots: of 147 epochs with a way out one has a way in, a landing outside the disc, or a third robot in the disc.**  This is the `n = 6` contrapositive of `sixGoalEndsExit_twoIn`: it assumes only `Chooser χ`, `Run`, consecutive epochs and a `Pair` at the start, and concludes one of the three disjuncts from `147 ≤` the number of busy epochs. -/
theorem sixGoalEndsExit_sixTwo {col : Fin 6 → Fin m} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1)))
    (H : Pair (-1) (c (t 0)) a b) (big : 147 ≤ ((Finset.range N).filter (SixGoalEndsExitBusy c t)).card) :
    (∃ r, t 0 ≤ r ∧ r < t N ∧ Departure (c r) (c (r + 1))) ∨ (∃ r, t 0 ≤ r ∧ r < t N ∧ ∃ z ∈ fiveQuietInner a b, c (r + 1) z ≠ c r z ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)) ∨
      ∃ r, t 0 ≤ r ∧ r ≤ t N ∧ 3 ≤ (sixGoalEndsExitIn (c r) a b).card := by
  by_contra no
  push Not at no
  obtain ⟨D, L, W⟩ := no
  have := sixGoalEndsExit_twoIn hχ hr (by omega) hE H D L fun r h1 h2 i hi k hk l hl di dk dl ik il kl =>
    absurd (W r h1 h2) (not_lt.2 (Finset.two_lt_card_iff.2 ⟨i, k, l, Finset.mem_filter.2 ⟨hi, di⟩, Finset.mem_filter.2 ⟨hk, dk⟩, Finset.mem_filter.2 ⟨hl, dl⟩, ik, il, kl⟩))
  omega

/-! ## A blind exit by a short move does occur -/

section Example

/-- Six robots: the ends `0` at `(0, 0)` and `1` at `(10, 0)`; `2` at `(3, -2)`, `3` at `(6, -4)`, `4` at `(7, -3)`, `5` at `(9, -2)`.  Robot `2` hides the left end from `3`, robot `4` the right one, and `2` and `5` are level. -/
def sixGoalEndsExitCfg : Config 6 := ![!₂[0, 0], !₂[10, 0], !₂[3, -2], !₂[6, -4], !₂[7, -3], !₂[9, -2]]

theorem sixGoalEndsExit_cfg : (sixGoalEndsExitCfg 0 0 = 0 ∧ sixGoalEndsExitCfg 0 1 = 0) ∧ (sixGoalEndsExitCfg 1 0 = 10 ∧ sixGoalEndsExitCfg 1 1 = 0) ∧ (sixGoalEndsExitCfg 2 0 = 3 ∧ sixGoalEndsExitCfg 2 1 = -2) ∧
    (sixGoalEndsExitCfg 3 0 = 6 ∧ sixGoalEndsExitCfg 3 1 = -4) ∧ (sixGoalEndsExitCfg 4 0 = 7 ∧ sixGoalEndsExitCfg 4 1 = -3) ∧ (sixGoalEndsExitCfg 5 0 = 9 ∧ sixGoalEndsExitCfg 5 1 = -2) := by simp [sixGoalEndsExitCfg]

theorem sixGoalEndsExit_cfgPair : Pair (-1) sixGoalEndsExitCfg 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
  refine fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => ?_
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rw [a0, a1, b0]
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · rw [k0, k1]; norm_num
  · rw [z0, z1]; norm_num
  · rw [h0, h1]; norm_num
  · rw [l0, l1]; norm_num

theorem sixGoalEndsExit_cfgIn {j : Fin 6} (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) : InDisc (sixGoalEndsExitCfg 0) (sixGoalEndsExitCfg 1) (sixGoalEndsExitCfg j) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
  refine (inDisc_iff (by rw [a0, b0]; norm_num)).2 ?_
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rw [a0, a1, b0]
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · rw [k0, k1]; norm_num
  · rw [z0, z1]; norm_num
  · rw [h0, h1]; norm_num
  · rw [l0, l1]; norm_num

theorem sixGoalEndsExit_cfgInj : Function.Injective sixGoalEndsExitCfg := by
  obtain ⟨⟨a0, -⟩, ⟨b0, -⟩, ⟨k0, -⟩, ⟨z0, -⟩, ⟨h0, -⟩, ⟨l0, -⟩⟩ := sixGoalEndsExit_cfg
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [a0, b0, k0, z0, h0, l0] at e0; norm_num at e0)

/-- Robot `3` sees the robots `2`, `4`, `5` and nobody else. -/
theorem sixGoalEndsExit_cfgSees (j : Fin 6) (hj : j ≠ 3) : SeesOpaque sixGoalEndsExitCfg 3 j ↔ j = 2 ∨ j = 4 ∨ j = 5 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
  have hides : ∀ {l j : Fin 6} (t : ℝ), l ≠ 3 → l ≠ j → 0 < t → t < 1 → sixGoalEndsExitCfg l 0 = sixGoalEndsExitCfg 3 0 + t * (sixGoalEndsExitCfg j 0 - sixGoalEndsExitCfg 3 0) →
      sixGoalEndsExitCfg l 1 = sixGoalEndsExitCfg 3 1 + t * (sixGoalEndsExitCfg j 1 - sixGoalEndsExitCfg 3 1) → ¬ SeesOpaque sixGoalEndsExitCfg 3 j := by
    intro l j t l3 lj t0 t1 e0 e1 h
    refine h l l3 lj ⟨1 - t, t, by linarith, t0, by ring, P_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e1]; ring
  have sees : ∀ j, j = 2 ∨ j = 4 ∨ j = 5 → SeesOpaque sixGoalEndsExitCfg 3 j := by
    intro j hj
    refine Distinct.sees_of fun l l3 lj t t0 t1 e0 e1 => ?_
    rcases hj with rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl l3
      | exact absurd rfl lj
      | (simp only [a0, a1, b0, b1, k0, k1, z0, z1, h0, h1, l0, l1] at e0 e1; linarith)
  refine ⟨fun h => ?_, sees j⟩
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h (hides (l := 2) (1 / 2) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [k0, z0, a0]; norm_num) (by rw [k1, z1, a1]; norm_num))
  · exact absurd h (hides (l := 4) (1 / 4) (by decide) (by decide) (by norm_num) (by norm_num) (by rw [h0, z0, b0]; norm_num) (by rw [h1, z1, b1]; norm_num))
  · exact Or.inl rfl
  · exact absurd rfl hj
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **Robot `3` moves**, for every choice, if the three robots it sees have one colour. -/
theorem sixGoalEndsExit_cfgMoves {col : Fin 6 → Fin m} (hχ : Chooser χ) (h4 : col 4 = col 2) (h5 : col 5 = col 2) : step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg 3 ≠ sixGoalEndsExitCfg 3 := by
  obtain ⟨-, -, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
  have hp := sixGoalEndsExit_cfgInj
  have sees := sixGoalEndsExit_cfgSees
  obtain ⟨n1, n2⟩ := mid_not_outer sixGoalEndsExit_cfgPair (j := 3) (by decide) (by decide)
  have hT := fivePairRounds_mid (col := col) (t := 1) (Or.inl rfl) hp n1 n2
  rw [fiveFlagFive_step (col := col) (τ := {3}) rfl]
  rw [fl_one] at hT
  generalize sixGoalEndsExitCfg = p at *
  have mem : ∀ y, y ∈ (globalView col p 3).image Prod.fst ↔ y = p 2 ∨ y = p 4 ∨ y = p 5 := fun y => by
    rw [mem_vis]
    constructor
    · rintro ⟨j, j3, sj, rfl⟩
      rcases (sees j j3).1 sj with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, by decide, (sees 2 (by decide)).2 (by simp), rfl⟩
      · exact ⟨4, by decide, (sees 4 (by decide)).2 (by simp), rfl⟩
      · exact ⟨5, by decide, (sees 5 (by decide)).2 (by simp), rfl⟩
  have hk : (viewAt (p 2) (p 5) (p 3) (globalView col p 3)).k ≤ 1 := by
    unfold View.k viewAt
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have one : ∀ x ∈ ((globalView col p 3).image fun o => (Program.unit (p 2) (p 5) o.1, o.2)).image Prod.snd, x = col 2 := fun x hx => by
      simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨_, ⟨_, ⟨j, ⟨j3, sj⟩, rfl⟩, rfl⟩, rfl⟩ := hx
      rcases (sees j j3).1 sj with rfl | rfl | rfl
      exacts [rfl, h4, h5]
    rw [one x hx, one y hy]
  have hz := own_not (col := col) (i := (3 : Fin 6)) hp
  unfold rule5By
  rw [ite_eq_right hT]
  generalize globalView col p 3 = V at *
  have eL : leftEnd (V.image Prod.fst) = p 2 := by
    obtain ⟨l1', l2'⟩ := left_mem (S := V.image Prod.fst) ⟨_, (mem _).2 (Or.inl rfl)⟩
    have := l2' _ ((mem _).2 (Or.inl rfl))
    rcases (mem _).1 l1' with h | h | h
    · exact h
    · rw [h, h0, k0] at this; norm_num at this
    · rw [h, l0, k0] at this; norm_num at this
  have eR : rightEnd (V.image Prod.fst) = p 5 := by
    obtain ⟨l1', l2'⟩ := right_mem (S := V.image Prod.fst) ⟨_, (mem _).2 (Or.inl rfl)⟩
    have := l2' _ ((mem _).2 (Or.inr (Or.inr rfl)))
    rcases (mem _).1 l1' with h | h | h
    · rw [h, l0, k0] at this; norm_num at this
    · rw [h, l0, h0] at this; norm_num at this
    · exact h
  rw [eL, eR]
  have lt : p 2 0 < p 5 0 := by rw [k0, l0]; norm_num
  have hD : InDisc (p 2) (p 5) (p 3) := (inDisc_iff lt).2 (by rw [k0, k1, z0, z1, l0]; norm_num)
  have hC : ¬ OnCirc (p 2) (p 5) (p 3) := fun h => by
    have h := (onCirc_iff lt).1 h
    rw [k0, k1, z0, z1, l0] at h; norm_num at h
  have low : p 3 1 < p 2 1 := by rw [z1, k1]; norm_num
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨by rw [k1, l1], lt⟩), ite_eq_right low.ne, ite_eq_right, ite_eq_right hC]
  swap
  · rintro (h | ⟨q, hq, q2, q5, h⟩)
    · exact lt_asymm h low
    · rcases (mem _).1 hq with rfl | rfl | rfl
      · exact q2 rfl
      · rw [k1, h1] at h; norm_num at h
      · exact q5 rfl
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 hD), ite_eq_right fun h => absurd h.2.1 (not_lt.2 hk)]
  have hc : ∃ x ∈ V.image Prod.fst, x 0 ≠ p 3 0 := ⟨_, (mem _).2 (Or.inl rfl), by rw [k0, z0]; norm_num⟩
  intro h
  split_ifs at h
  · exact (sink_low (a := p 2) (b := p 5) hχ hc hz).1.ne (congrArg (fun x : P => x 1) h)
  · exact (down_low hχ hc lt hD hC low).2.ne (congrArg (fun x : P => x 1) h)

/-- **It leaves the disc by a short move**, for every choice: it lands on the circle over the level robots `2` and `5`, outside the disc over the ends. -/
theorem sixGoalEndsExit_cfgOut {col : Fin 6 → Fin m} (hχ : Chooser χ) (h4 : col 4 = col 2) (h5 : col 5 = col 2) :
    OnCirc (sixGoalEndsExitCfg 2) (sixGoalEndsExitCfg 5) (step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg 3) ∧ 3 * |step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg 3 0 - sixGoalEndsExitCfg 3 0| < 1 ∧
      ¬ InDisc (sixGoalEndsExitCfg 0) (sixGoalEndsExitCfg 1) (step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg 3) := by
  have mv := sixGoalEndsExit_cfgMoves hχ h4 h5
  have sees := sixGoalEndsExit_cfgSees
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
  have H := sixGoalEndsExit_cfgPair
  obtain ⟨k, l, h, h', S⟩ := sixGoalInside_to (m := m) (col := col) (τ := {3}) (s := fun _ => 1) hχ sixGoalEndsExit_cfgInj H (fun _ => Or.inl rfl) (x := 3) (by decide) (by decide)
    (fun h => by rcases (sees 0 (by decide)).1 h with h | h | h <;> exact absurd h (by decide)) (fun h => by rcases (sees 1 (by decide)).1 h with h | h | h <;> exact absurd h (by decide)) mv
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 3) (by decide) (by decide)
  have s2 := (sees 2 (by decide)).2 (by simp)
  have s5 := (sees 5 (by decide)).2 (by simp)
  obtain ⟨i, i2, V⟩ := sixGoalEndsEpochs_view (m := m) (col := col) (τ := {3}) (s := fun _ => 1) hχ sixGoalEndsExit_cfgInj (fun _ => Or.inl rfl) n1 n2 ⟨2, by decide, s2, by rw [k0, z0]; norm_num⟩ ⟨5, by decide, s5, by rw [l0, z0]; norm_num⟩
    ⟨2, by decide, s2, by rw [k1, z1]; norm_num⟩ mv
  generalize step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg 3 = x at *
  generalize sixGoalEndsExitCfg = p at *
  have low : x 1 < -2 := by
    have c := V.ck
    have kd := V.kind
    rcases (sees i fun e => by rw [e] at c; exact lt_irrefl _ c).1 V.sk with rfl | rfl | rfl
    · rw [k1, z1] at kd
      rcases kd with e | ⟨-, e, -⟩
      · norm_num at e
      · exact e
    · rw [z0, h0] at c; norm_num at c
    · rw [z0, l0] at c; norm_num at c
  have ek : k = 2 := by
    have c := S.ck
    rcases (sees k S.nk).1 S.sk with rfl | rfl | rfl
    · rfl
    · rw [z0, h0] at c; norm_num at c
    · rw [z0, l0] at c; norm_num at c
  have el : l = 5 := by
    have c := S.cr
    rcases (sees l S.nr).1 S.sr with rfl | rfl | rfl
    · rw [z0, k0] at c; norm_num at c
    · rcases S.outr 5 (by decide) s5 with c | ⟨c, -⟩
      · rw [h0, l0] at c; norm_num at c
      · rw [h0, l0] at c; norm_num at c
    · rfl
  have kd := S.kind
  rw [ek, el] at kd
  have lt : p 2 0 < p 5 0 := by rw [k0, l0]; norm_num
  have ab : p 0 0 < p 1 0 := by rw [a0, b0]; norm_num
  have hC : ¬ OnCirc (p 2) (p 5) (p 3) := fun h => by
    have h := (onCirc_iff lt).1 h
    rw [k0, k1, z0, z1, l0] at h; norm_num at h
  rcases kd with e | ⟨-, -, -, g | ⟨g, -⟩⟩
  · rw [z1, k1] at e; norm_num at e
  swap
  · exact absurd g hC
  have sh := g.short 4 (by rw [h0, z0]; norm_num)
  rw [h0, z0] at sh
  norm_num at sh
  have on : OnCirc (p 2) (p 5) x := by
    rcases g.down hC with g | ⟨y, y3, sy, yl⟩
    · exact g
    · rcases (sees y y3).1 sy with rfl | rfl | rfl
      · rw [k1, z1] at yl; norm_num at yl
      · rw [h1, z1] at yl; norm_num at yl
      · rw [l1, z1] at yl; norm_num at yl
  refine ⟨on, by rw [z0]; linarith, fun hD => ?_⟩
  have e := (onCirc_iff lt).1 on
  have hD := (inDisc_iff ab).1 hD
  rw [k0, k1, l0] at e
  rw [a0, a1, b0] at hD
  have p1 := le_abs_self (x 0 - 6)
  have p2 := neg_abs_le (x 0 - 6)
  have x1 : 6 - 1 / 3 < x 0 := by linarith
  have x2 : x 0 < 6 + 1 / 3 := by linarith
  -- in the disc the depth `y` below the level of `2` and `5` is at most `35 / 12`, on the circle its square is at least `80 / 9`
  have i1 : -(x 1 + 2) ≤ 35 / 12 := by nlinarith
  have i2 : (-(x 1 + 2)) ^ 2 ≤ (35 / 12) ^ 2 := pow_le_pow_left₀ (by linarith) i1 2
  nlinarith [mul_pos (sub_pos.2 x1) (sub_pos.2 x2)]

/-- **A run of six robots in whose first round a robot that sees neither end leaves the disc by a short move**, for every choice: `Pair` and all robots in the disc at the start, and one robot outside after the round.  So the blind case of `sixGoalEndsEpochs_exit`
occurs, also without a long move. -/
theorem sixGoalEndsExit_occurs {col : Fin 6 → Fin m} (hχ : Chooser χ) (tw : Twice col) (h4 : col 4 = col 2) (h5 : col 5 = col 2) :
    ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧ Pair (-1) (c 0) 0 1 ∧ (∀ y ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (c 0 0) (c 0 1) (c 0 y)) ∧ ¬ SeesOpaque (c 0) 3 0 ∧ ¬ SeesOpaque (c 0) 3 1 ∧
      ¬ SixGoalEndsExitFull (c 0) 3 (c 1 3) ∧ SixGoalEndsEpochsExit (c 0) (c 1) 0 1 := by
  let σ : RoundSchedule (Fin 6) := fun t => if t = 0 then {3} else Set.univ
  have hσ : IsSSync σ := by
    refine ⟨fun t => ?_, fun a t => ⟨t + 1, by omega, ?_⟩⟩
    · show (if t = 0 then ({3} : Set (Fin 6)) else Set.univ).Nonempty
      split_ifs
      · exact ⟨3, rfl⟩
      · exact ⟨3, trivial⟩
    · show a ∈ (if t + 1 = 0 then ({3} : Set (Fin 6)) else Set.univ)
      rw [ite_eq_right (by omega)]; trivial
  have hr := fiveNextPair_isRun (col := col) hχ tw hσ (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) sixGoalEndsExit_cfgInj
  have s0 : fiveNextPairRun χ col σ (fun _ _ => 1) sixGoalEndsExitCfg 0 = sixGoalEndsExitCfg := rfl
  have s1 : fiveNextPairRun χ col σ (fun _ _ => 1) sixGoalEndsExitCfg 1 = step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg := by
    show step5 χ 6 m col (if (0 : ℕ) = 0 then {3} else Set.univ) (fun _ => 1) sixGoalEndsExitCfg = _
    rw [ite_eq_left rfl]
  refine ⟨σ, _, hr, ?_⟩
  rw [s0, s1]
  obtain ⟨on, -, out⟩ := sixGoalEndsExit_cfgOut (m := m) hχ h4 h5
  have sees := sixGoalEndsExit_cfgSees
  have rest : ∀ i : Fin 6, i ≠ 3 → step5 χ 6 m col {3} (fun _ => 1) sixGoalEndsExitCfg i = sixGoalEndsExitCfg i := fun i hi => ite_eq_right (by simpa using hi)
  refine ⟨sixGoalEndsExit_cfgPair, fun y hy => sixGoalEndsExit_cfgIn hy, fun h => ?_, fun h => ?_, ?_, ?_, 3, fiveQuiet_inner.2 ⟨by decide, by decide⟩, ?_⟩
  · rcases (sees 0 (by decide)).1 h with h | h | h <;> exact absurd h (by decide)
  · rcases (sees 1 (by decide)).1 h with h | h | h <;> exact absurd h (by decide)
  · obtain ⟨-, -, ⟨k0, k1⟩, ⟨z0, z1⟩, ⟨h0, h1⟩, ⟨l0, l1⟩⟩ := sixGoalEndsExit_cfg
    rintro ⟨k, l, lv, kl, C, si, -⟩
    -- the robots `2`, `4`, `5`, all in sight, and `3` would be on one circle with its middle on the level of `k`
    have q3 := (onCirc_iff kl).1 C
    have q2 := (onCirc_iff kl).1 (si 2 (by decide) ((sees 2 (by decide)).2 (by simp)))
    have q4 := (onCirc_iff kl).1 (si 4 (by decide) ((sees 4 (by decide)).2 (by simp)))
    have q5 := (onCirc_iff kl).1 (si 5 (by decide) ((sees 5 (by decide)).2 (by simp)))
    rw [z0, z1] at q3
    rw [k0, k1] at q2
    rw [h0, h1] at q4
    rw [l0, l1] at q5
    nlinarith
  · rintro ⟨y, hy, h⟩
    exact h (sixGoalEndsExit_cfgIn hy)
  · rw [rest 0 (by decide), rest 1 (by decide)]
    exact out

end Example

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
