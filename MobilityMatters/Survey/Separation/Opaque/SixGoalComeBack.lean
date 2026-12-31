module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalReturns

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, how a robot comes back into the disc

Hub task #7584 (continues #7572), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23).
**PARTIAL.  Items (1), (2a) and (2b) of the task are proved for every start if the ends have different colours or all robots have one colour.  Item (1) is OPEN for ends of one colour and more than one colour in the team; there (2a) is
OPEN too, and (2b) is proved only for windows in which nobody is strictly inside in any round.**
New for these colours: while one robot `z` rests outside and the three others are on the circle, nobody goes inside any more once two of the three are on irrational places (`sixGoalComeBack_noDive`).  This is a step, not a bound for (1).
Proved is, with nothing asked of who is inside or what anybody sees: a robot comes into the disc at most three times and moves at most 64 times outside it.  No theorem here assumes `SixGoalReturnsCalm`.  `FiveCircleFlagGoal χ 6 K` stays
OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, and every robot has its view as it is or turned over (`s i = ±1`).  "Base" is `SixGoalInsideBase`: `Pair o p e f` (`e`, `f` are the
ends, level, all others strictly lower and between their columns), exactly four robots between the ends, `z` one of them and outside the disc.  "Shape" is `SixGoalSecondShape`: Base, and what `sixGoalSecond_shape` gives for a move of `z`
(columns in the order `k`, `z`, `h`, `g`; `g` and `k` level and the ends of what `z` sees; `h` hides `e`, `k` hides `f`; `h` lower, `z` lowest).  "Down" is `SixGoalComeBackDown`.
"Settled" (`SixGoalComeBackSettled o p e f k z h g`): `Pair`, exactly four robots between the ends, their columns different and in the order `k`, `z`, `h`, `g`, and the two outer ones `k`, `g` on irrational places of the circle over the ends.
"Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside their disc.  "Settled window" from `u` to `T`: `Chooser χ`, `Run`, Settled in the round `u`, and in all its rounds the ends are a `Pair` and rest and somebody is loose.
"Inside window" from `u` to `T`: `Chooser χ`, `Run`, from `u` to `T` the ends are a `Pair` and rest, and in every round before `T` somebody is loose; blind robots are allowed.  "Plain" (`SixGoalComeBackPlain`): the ends have different
colours, or all robots have one colour.  "Line" (`SixGoalComeBackLine`): four robots between the ends in different columns, in the order `k`, `z`, `h`, `g`, and each of the outer ones, `k` and `g`, is Firm (`SixGoalComeBackFirm`): Plain, or
it is not on a rational place of the circle over the ends.  "Row" (`SixGoalComeBackRow`): Line, and if `k` is loose it does not hide `f` from `z`, and if `g` is loose it does not hide `e` from `h`.  "Done": `SixGoalComeBackDone`.
"Empty round": nobody is loose in it.  "Low" (`SixGoalComeBackLow`): Line, `k` and `g` are not loose, and `z` (`h`) is not level with `k` (`g`) if it is loose.  "Rest window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots
between the ends, `Pair (-1)` in the round `u`, and the ends rest from `u` to `T`.
"One" (`SixGoalComeBackOne o p e f z`): `Pair`, `z` between the ends and outside the disc, all others between the ends on the circle over the ends.  "Near" (`SixGoalComeBackNear`): `z` is beyond the tangent of the circle in this place.
"Spent" (`SixGoalComeBackSpent`): an irrational place that is not near, or a near place whose line through `z` meets the circle a second time in no rational place.  "Two" (`SixGoalComeBackTwo`): somebody is near on an irrational place, or
two robots are on spent places that are not on one line with `z`.

| source | Lean name | status |
|---|---|---|
| **(1) a robot between the ends comes into the disc at most three times, from any start, whoever is inside and whatever anybody sees** | `sixGoalComeBack_threeIns` | PROVED (CONDITIONAL: Plain), hypotheses: Rest window, Plain |
| **(1), all rounds in which a robot moves while it is outside: at most 64, from any start** | `sixGoalComeBack_outAll` | PROVED (CONDITIONAL: Plain), the same hypotheses and `u ≤ T` |
| (1) for ends of one colour and more than one colour in the team | no name | OPEN, no bound and no endless run |
| **after an empty round nobody leaves the disc any more** | `sixGoalComeBack_noneStay` | PROVED (CONDITIONAL: Plain), hypotheses: Rest window, Plain, the round `u` is empty |
| after an empty round every later round is empty or Low | `sixGoalComeBack_noneRun`, `sixGoalComeBack_noneNext`, `SixGoalComeBackLine.wayInNone` | PROVED (CONDITIONAL: Plain), hypotheses: `_noneRun`: as for `_noneStay`; `_noneNext`: `Chooser χ`, Round, four robots between the ends, Plain, the round is empty, the ends rest and are a `Pair` before and after it; `.wayInNone`: Line, the same, `z` outside before and in the disc after |
| Low stays, and from Low nobody leaves the disc | `SixGoalComeBackLow.next`, `.noExit`, `.noReason` | PROVED, hypotheses: Low; `.noReason`: `z` is loose; `.noExit`: `Chooser χ`, Round, the robot in the disc; `.next`: also Plain, somebody loose, the ends rest and are a `Pair` after the round |
| where `z` comes in: lower than `g` and `k`, off the line through its old place and `k`; and lower than the new place of `k` | `SixGoalComeBackLine.offOwn`, `.inLow` | PROVED, hypotheses: Line, `Chooser χ`, Round, `z` outside before and in the disc after; for `.inLow` also Plain and `k` not loose before |
| **(2b) alone: all rounds empty; at most one way in and at most 32 moves outside, for all colours** | `sixGoalComeBack_noneOnly`, `sixGoalComeBack_noneOut` | PROVED, hypotheses: Rest window (`_noneOnly`: any number of robots), every round from `u` to before `T` is empty |
| **(2a) rounds with a robot of the disc that sees neither end: a robot between the ends comes into the disc at most twice, from any start** | `sixGoalComeBack_twoIns` | PROVED (CONDITIONAL: Plain), hypotheses: Inside window (`o = -1`; `Pair` only in the round `u`), four robots between the ends, Plain |
| **(2a), all rounds in which a robot moves while it is outside: at most 48, from any start** | `sixGoalComeBack_allOut` | PROVED (CONDITIONAL: Plain), the same hypotheses |
| **no dive after two robots are on irrational places, for all colours**: the three others stay on the circle as long as `z` rests, and nobody is strictly inside | `sixGoalComeBack_noDive` | PROVED, hypotheses: Rest window; `z` between the ends, outside the disc, and at rest from `u` to `T`; in the round `u` the three others are on the circle, two of them on irrational places |
| the same read backwards: if somebody is strictly inside in the round `T`, then in every round before with the three on the circle at most one of them was on an irrational place | `sixGoalComeBack_beforeDive` | PROVED, hypotheses: Rest window; `z` as above |
| Two stays; with Two nobody goes inside | `SixGoalComeBackOne.twoNext`, `.onNext`, `sixGoalComeBack_threeRun`, `.start` | PROVED, hypotheses: One, Two, `Chooser χ`, Round; `.twoNext` (every number of robots): `z` and the ends rest, distinct positions after the round; `.onNext`: at most four robots between the ends; `_threeRun`: One and Two in the round `u`, Rest window, `z` rests; `.start`: One, distinct positions, two robots of the circle on irrational places |
| a robot of the circle that sees `z` stays on the circle; it moves only from a rational place, or if it hides `z` from an end, and then it is near and stays near | `SixGoalComeBackOne.seesMove`, `sixGoalComeBack_keepNear` | PROVED, hypotheses: One, `Chooser χ`, Round, the robot sees `z`; `_keepNear`: in the statement |
| a short step from a near place does not end behind another near place | `sixGoalComeBack_notBehind` | PROVED, hypotheses in the statement |
| the dive from a full semicircle: the robot and all robots that it sees between the ends are on rational places | `sixGoalComeBack_diveRat`, `sixGoalComeBack_diveFrame` | PROVED, hypotheses: Round, `Pair`, the robot is on the circle and sees both ends and nobody off the circle; `_diveFrame`: in the statement |
| small facts of One, and the places on the unit circle | `SixGoalComeBackOne.hidden`, `.seesDisc`, `.seesEnds`, `.noLoose`, `.spentSees`, `.spentStays`, `.notMatched`, `sixGoalComeBack_oneNear`, `_twoPlaces`, `_unit...`, `_uv...` | PROVED, hypotheses in the statements |
| (2a) for ends of one colour and more than one colour in the team, from any start | no name | OPEN; from Row it is the next line |
| the same two bounds for all colours, from Row | `sixGoalComeBack_twoInsRow`, `sixGoalComeBack_allOutRow` | PROVED (CONDITIONAL: Row in the round `u`), hypotheses: Inside window; for `_allOutRow` also `o = -1` and four robots between the ends |
| at most 16 moves outside for each way in and 16 more, whoever is strictly inside | `sixGoalComeBack_outByIns` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in the round `u`, the ends rest from `u` to `T`, four robots between them |
| after a way in the state is Row | `SixGoalComeBackLine.wayIn` | PROVED, hypotheses: Line, `Chooser χ`, Round, somebody loose, the ends rest and are a `Pair` after the round, `z` outside before and in the disc after |
| the move of an outside robot has the shape `SixGoalSecondShape` in the order of the columns | `sixGoalComeBack_shape_of`, `SixGoalComeBackLine.shape` | PROVED, hypotheses: Base and the order of the columns (`.shape`: Line, `z` outside), `Chooser χ`, Round, `z` moves |
| Row stays, and in Row nobody in the disc is blind; an outer robot that moves goes to an irrational place of the circle | `SixGoalComeBackRow.next`, `.seesEnd`, `SixGoalComeBackLine.kLand`, `sixGoalComeBack_rowRun` | PROVED, hypotheses: Row (`.kLand`: Line), distinct positions, for `.seesEnd` the robot in the disc; for the others `Chooser χ`, Round, somebody loose; for `.next` also the ends rest and are a `Pair` after the round; `_rowRun`: Inside window |
| a return costs a move of `k` to an irrational place, from a place that is not one; else Done, and then `z` rests for good | `sixGoalComeBack_return`, `SixGoalComeBackRow.exit`, `SixGoalComeBackDone.next`, `sixGoalComeBack_doneRun`, `sixGoalComeBack_noTwo`, `sixGoalComeBack_outerIns` | PROVED, hypotheses: Row or Done, and the round or the window as above |
| a robot on the circle that sees both ends does not go inside; if it sees somebody off the circle and moves, it goes up along the circle | `sixGoalComeBack_stayOn`, `sixGoalComeBack_stayCirc`, `sixGoalComeBack_seesOut` | PROVED (CONDITIONAL: Plain), hypotheses: `Chooser χ`, Round, `Pair`; for `_seesOut`: the robot is not loose, sees an end and a robot outside |
| a robot that sees one full semicircle rests or stays on the circle, or the ends have one colour and more than one colour is in sight | `sixGoalComeBack_fullFrame` | PROVED, hypotheses in the statement |
| a step from the circle over the ends of the view leaves the lines through its start and these ends | `sixGoalComeBack_offOwn`, `sixGoalComeBack_circFrame` | PROVED, hypotheses in the statements (somebody in sight is off that circle) |
| **the way into the disc: only from a rational place of the circle over the two level robots that are the ends of what `z` sees** | `sixGoalComeBack_in` | PROVED, hypotheses: `Chooser χ`, Round, Base, `z` is in the disc after the round |
| the same with the names of the Shape | `sixGoalComeBack_shape` | PROVED, hypotheses: `Chooser χ`, Round, Shape, `z` moves and is in the disc after the round |
| after a step outside `z` does not come in over the same `g`, `k` | `sixGoalComeBack_again` | PROVED, hypotheses: Shape in the state of the step and in the later state, with the same `g`, `k` at the same places, `z` where the step ended; for the later state `Chooser χ` and Round |
| **a robot of the disc that sees neither end can leave without a `FiveQuietReason`** | `sixGoalComeBackPlaces`, `sixGoalComeBack_blindOut` | PROVED for one state of six robots of one colour, hypotheses: `Chooser χ`, `s i = ±1`, the robot is active |
| the lowest robot of its view goes down onto the circle over the ends of its view, or rests | `sixGoalComeBack_down` | PROVED for every number of robots, hypotheses: `Chooser χ`, Round, `z` is active; `a`, `b` seen, level, the only robots of the outer columns of the view; all others in sight lower than these and higher than `z`; `z` not on their circle |
| such a step from outside the disc ends outside | `sixGoalComeBack_downOut` | PROVED, hypotheses: Shape, Down |
| the plane geometry of it | `sixGoalComeBack_chord`, `_away`, `_toward`, `_gapSwap` | PROVED, hypotheses in the statements |
| **who has left the disc stays at its place outside** | `sixGoalComeBack_once`, `sixGoalComeBack_gone`, `sixGoalComeBack_goneRun` | PROVED (CONDITIONAL: Settled at the start), hypotheses: Settled window (also somebody loose in the round `T`); `j` between the ends, in the disc in the round `t`, outside after it, `u ≤ t < T`; for `_goneRun` the state `SixGoalComeBackGone` in the round `u` instead of Settled and of the way out |
| **at most sixteen moves of one robot outside the disc in all**, whatever its stays inside | `sixGoalComeBack_outMoves` | PROVED (CONDITIONAL: Settled at the start), hypotheses: Settled window (`o = -1`; `Pair` only in the round `u`), four robots between the ends |
| Settled stays; in it nobody in the disc is blind, all steps are short, an outer robot moves only if it hides a robot outside from its end | `SixGoalComeBackSettled.next`, `sixGoalComeBack_settledRun`, `.seesEnd`, `.near`, `.kMove` | PROVED, hypotheses: Settled; `.seesEnd`: distinct positions, the robot in the disc; `.near`, `.kMove`: `Chooser χ`, Round, somebody loose; `.next`: the same, the ends rest and are a `Pair` after the round; `_settledRun`: Settled window |
| in the round in which `z` leaves, `k` rests and `z` ends off the line through `f` and `k`; from there it rests and this stays | `SixGoalComeBackSettled.exit`, `SixGoalComeBackGone`, `.rest`, `.next'` | PROVED, hypotheses: `.exit`: Settled, `Chooser χ`, Round, the ends rest, `z` in the disc before and not after, somebody loose after; `.rest`: Gone, `Chooser χ`, Round; `.next'`: the same, somebody loose, the ends rest and are a `Pair` after the round |
| small facts of Settled: the other side, Base, who is loose, `k` sees `z` | `SixGoalComeBackSettled.swap`, `.base`, `.inner`, `.kz`, `sixGoalComeBack_ne`, `sixGoalComeBack_looseSwap` | PROVED, hypotheses in the statements |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument for (2a)

A way in is a move of the Shape: `h` hides `e` from `z`, `k` hides `f`, and `g`, `k` are level.  In this round all steps are short, so the order `k`, `z`, `h`, `g` stays.  `z` leaves the line through `f` and `k`, because it starts on its
own circle.  `g` was not on the line through `e` and `h`, as `z` sees it; if `h` moves, it sees `e` and `g` and leaves their line.  So after the round Row holds, if `k` and `g` did not go inside from the circle (Firm).

From Row: a blind robot of the disc has a loose hider on each side.  On the side of `f`, for `z`, this can only be `k`; for `h`, on the side of `e`, only `g`.  Row says that they do not hide.  So nobody in the disc is blind, all steps are
short and the order stays.  An outer robot that moves ends on the circle, so if it is loose after the round it has rested; and its neighbour, if it moves, leaves the line.  So Row stays, and there are no long moves any more.

Let `z` leave the disc.  If `k` rests, `z` ends off the line through `f` and `k`; to move again it needs `k` on this line, but `k` sees `f` and `z` and avoids it.  If `k` moves, it is on an irrational place afterwards, and stays on such places.
If it was on one before, it hid a robot `u` outside from `f`, and `u` is lower than `k`; `z` had a reason to sink, so it was level with `k` and with the other one of `h`, `g`.  Then `k` and `g` are not level after the round, and this stays
as long as `k` rests, since `g` sees `k`: a hider would be strictly inside.  So in both cases `z` rests for good (Done).  Hence `z` returns at most once.

Where Plain is used: a robot on a rational place with a legal view goes inside (the dive of stage 5).  If `k` does this and `z` moves in the same round, `k` can end on the line through `f` and `z`, and Row is lost.  A legal view needs ends of
one colour and a second colour.

## The argument for (1)

Let a round be empty.  Nobody leaves the disc in it (`sixGoalReturns_noExit`).  With Plain a robot on the circle stays on it, also in a long move; so after the round somebody is loose only if a robot `z` came in.  Then all others saw `z`
outside, so they rested or went up along the circle: `k` and `g` are not loose, and they are not lower than before.  `z` ends below the old level of `g` and `k`.  So the state is Low.

Low stays while somebody is loose.  `k` and `g` stay on the circle or outside.  Low gives Row, so nobody in the disc is blind.  A loose robot leaves the disc only from between two robots of its level; for `z` the one on the side of `f`
can only be `k`, and `z` is not level with it.  So nobody leaves, and `z`, if it moves, goes to the circle.  If `z` rests and `k` moves, `k` sees `z` and avoids its level.  If `h` comes in later, the same argument holds from the other side.
When nobody is loose any more, the round is empty, and the argument starts again.

So after the first empty round nobody leaves the disc, and each robot comes in at most once more; before it `sixGoalComeBack_twoIns` allows two ways in.  The order of the columns may change in empty rounds; this does no harm.

## The argument for `sixGoalComeBack_noDive`

A line through `z` meets the circle in at most two places, and of two exactly one is near.  So a robot that does not see `z` is not near, and a near robot hides `z` from it.  Who sees `z` rests or goes along the circle to an irrational
place.  From an irrational place it goes only if it hides `z` from an end; then it is near, and it stays near, since the step is less than a third of the way to the columns of `z` and of this end.  So a near robot on an irrational place
is there for good, and as all see it (all on the circle see each other) nobody dives.  An irrational robot that is not near waits until a near robot `h` hides `z` from it, and only then it can come to a rational place; but then the line
through `h` and `z` meets the circle a second time in an irrational place, so `h` is spent in its place.  Two spent robots do not come to one line with `z` later: a step from a near place never ends behind another near place at rest (it is
shorter than a third of the way to the column of this one, so shorter along the circle, too).  A dive needs all three on rational places, and the diver and its hider on one line with `z`; so neither of these two is spent, and there is
only one robot left.

## The argument for Settled

A blind robot of the disc has a loose hider on each side.  The outer robots are on the circle, so the loose ones are among `z`, `h`, and none of the four can lie between both.  So all see an end or are outside, all steps are short, and the
order of the columns stays.  An outer robot at an irrational place moves only to stop hiding a robot outside from its end, and only along the circle.  Let `z` leave.  If `k` moved in this round it hid `h`, outside; as somebody must be
loose after the round, `h` came in; but then `z` hides `f` from `h`, so `f`, `k`, `z`, `h` are on one line and `h` does not see `k`, which its move needs.  So `k` rests, and `z`, which sees `f` and `k`, ends off their line.  To move
again `z` needs a robot that hides `f`; that can only be `k`, and `k` moves only if it hides `z`.  So both rest.  That a way out does occur from a Settled state is not proved here.

## The argument for the way in

`z` is lowest of all it sees, so on the circle over `g`, `k` it moves only from a rational place (`SixGoalCircleShort.rat`).  Strictly inside that circle it steps down onto it, shorter to the side than the way to the circle.  Let `T` be the
depth of `z` below the ends, `a`, `b` the distances of its column to theirs, `d` the step to the side and `D` the step down; outside means `a b < T ^ 2`.  If the step goes away from the column of `k`, it ends below the line from `k` through
`z`, which is the line from `f`; so `d T ≤ D b`, which is enough.  If it goes away from the column of `g`, then `3 d T ≤ a v` as `h` is on the line to `e` and lower than `g` (`v` is the depth of `z` below `g`); this is enough if
`v ≤ 6 D`, and else the line from `g` through `z` is steep enough.  Without `h` this case is false (seen in floating point, not proved).

## The search made first (evidence, no proof)

Exact rational arithmetic, a relaxation of the rule (colours and `Free5` dropped, long moves to any place that `SixGoalUnseenPass` allows, any activation), about ten minutes: 249083 rounds from planted states, 214 ways in, 608 ways out; no
robot came in twice or went out twice.  The search reaches only short runs, so this says little about long ones.

## What is open, and a plan (by hand, NOT proved)

Only ends of one colour with a second colour in the team, that is, only the dive of stage 5 (`dive`): a robot on a rational place of the circle, with a legal view, goes inside.  Without dives all arguments above hold for all colours.
* With somebody loose a dive can end Row, if an outer robot dives while its neighbour moves.
* In empty rounds with one robot `z` outside at rest there is no dive after two of the three others were on irrational places (`sixGoalComeBack_noDive`).  Not treated: `z` moves in between; two or more robots outside; the
  dives before, while at most one of the three is on an irrational place; and what follows when the diver is back on the circle.
* To do: a round in which `z` moves while the three others are on the circle, and a count of the dives over all these times.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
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
noncomputable section
open Classical

/-! ## Plane geometry -/

section Geometry

variable {A B D T a b d v w C : ℝ}

/-- A step down onto a circle, shorter to the side than the way to the circle, ends below the line through the start and the end of the diameter that it leaves behind.  `A`, `B` are the distances of the columns of the start to the
two ends, `v` its depth below them, `d` the step to the side and `D` the step down. -/
theorem sixGoalComeBack_chord (hA : 0 < A) (hv : 0 < v) (hD : 0 < D) (d0 : 0 ≤ d) (dB : d < B) (hy : (v + D) ^ 2 = (A + d) * (B - d)) (gp : ((A + B) / 2 - A) ^ 2 + v ^ 2 < ((A + B) / 2 - d) ^ 2) : d * v ≤ D * A := by
  by_contra h
  push Not at h
  have h1 : (v + D) * A < v * (A + d) := by nlinarith
  have h2 : ((v + D) * A) ^ 2 < (v * (A + d)) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have h3 : v ^ 2 < (A - d) * (B - d) := by nlinarith
  have h4 : (B - d) * A ^ 2 < v ^ 2 * (A + d) := by
    have e : (A + d) * ((B - d) * A ^ 2) < (A + d) * (v ^ 2 * (A + d)) := by
      calc (A + d) * ((B - d) * A ^ 2) = ((v + D) * A) ^ 2 := by rw [mul_pow, hy]; ring
        _ < _ := h2
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left e (by linarith)
  have h5 : v ^ 2 * (A + d) ≤ (A - d) * (B - d) * (A + d) := mul_le_mul_of_nonneg_right h3.le (by linarith)
  have h6 : 0 ≤ d ^ 2 * (B - d) := mul_nonneg (sq_nonneg d) (by linarith)
  nlinarith

/-- The step goes away from the hider `h`: the end of the step is outside the disc over the ends. -/
theorem sixGoalComeBack_away (hT : 0 < T) (hb : 0 < b) (hA : 0 < A) (hv : 0 < v) (hD : 0 < D) (d0 : 0 ≤ d) (out : a * b < T ^ 2) (kl : B * T = b * v)
    (hd : 3 * (d * T) ≤ a * v) (dA : 3 * d ≤ A) (AB : A ≤ B) (hy : (v + D) ^ 2 = (A + d) * (B - d)) (ch : d * v ≤ D * A) : (a + d) * (b - d) < (T + D) ^ 2 := by
  have key : d * b ≤ 2 * (T * D) := by
    rcases le_or_gt v (6 * D) with h | h
    · have h1 : 3 * T * (d * b) ≤ T * (T * v) := by
        have := mul_le_mul_of_nonneg_right hd hb.le
        have := mul_le_mul_of_nonneg_right out.le hv.le
        nlinarith
      have h2 : 3 * (d * b) ≤ T * v := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h hT.le]
    · have h1 : 32 * (A * B) ≤ 49 * v ^ 2 := by
        have : 36 * (v + D) ^ 2 ≤ 49 * v ^ 2 := by nlinarith
        have : 9 * d ^ 2 ≤ A * B := by nlinarith
        nlinarith [mul_nonneg d0 (sub_nonneg.2 AB)]
      have h2 : 32 * (A * b) ≤ 49 * (v * T) := by
        have e : v * (32 * (A * b)) = 32 * (A * B) * T := by linear_combination (-32 * A) * kl
        have : v * (32 * (A * b)) ≤ v * (49 * (v * T)) := by rw [e]; nlinarith
        exact le_of_mul_le_mul_left this hv
      have h3 : A * (d * b) ≤ A * (2 * (T * D)) := by
        have := mul_le_mul_of_nonneg_left h2 d0
        have := mul_le_mul_of_nonneg_left ch hT.le
        have : 0 ≤ d * (v * T) := by positivity
        nlinarith
      exact le_of_mul_le_mul_left h3 hA
  have h1 : 0 ≤ d * a ∨ a < 0 := by rcases le_or_gt 0 a with h | h; exacts [Or.inl (mul_nonneg d0 h), Or.inr h]
  rcases h1 with h1 | h1
  · nlinarith [sq_nonneg D, sq_nonneg d]
  · exfalso; nlinarith [mul_pos hT hv, mul_nonneg d0 hT.le, mul_pos (neg_pos.2 h1) hv]

/-- The step goes towards the hider `h`, away from the hider `k`: the end of the step is outside the disc over the ends. -/
theorem sixGoalComeBack_toward (hT : 0 < T) (hb : 0 < b) (hv : 0 < v) (hD : 0 < D) (d0 : 0 ≤ d) (out : a * b < T ^ 2) (kl : B * T = b * v) (ch : d * v ≤ D * B) :
    (a - d) * (b + d) < (T + D) ^ 2 := by
  have h1 : d * T ≤ D * b := by
    have : v * (d * T) ≤ v * (D * b) := by
      calc v * (d * T) = d * v * T := by ring
        _ ≤ D * B * T := mul_le_mul_of_nonneg_right ch hT.le
        _ = v * (D * b) := by linear_combination D * kl
    exact le_of_mul_le_mul_left this hv
  have h2 : d * a ≤ T * D := by
    have : b * (d * a) ≤ b * (T * D) := by
      have := mul_le_mul_of_nonneg_left h1 hT.le
      have := mul_le_mul_of_nonneg_left out.le d0
      nlinarith
    exact le_of_mul_le_mul_left this hb
  nlinarith [sq_nonneg D, sq_nonneg d, mul_nonneg d0 hb.le, mul_pos hT hD]

end Geometry

/-! ## The step down of a robot that sees neither end -/

section Down

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h j k r v z : Fin n} {y : P}

/-- **A step down**: from `z` to `y` on the circle over the level places of `a` and `b`, lower, to the side by less than the way to the circle and by less than a third of the way to every other column, and not away from the middle. -/
structure SixGoalComeBackDown (p : Config n) (z a b : Fin n) (y : P) : Prop where
  circ : OnCirc (p a) (p b) y
  low : y 1 < p z 1
  gp : |y 0 - p z 0| < gap (p a) (p b) (p z)
  short : ∀ i, p i 0 ≠ p z 0 → |y 0 - p z 0| < |p i 0 - p z 0| / 3
  inn : 0 ≤ (y 0 - p z 0) * (midX (p a) (p b) - p z 0)

/-- **The lowest robot of its view goes down**, for every choice: `a`, `b` are the ends of its view, level, all others that it sees are lower than these and higher than `z`, and `z` is not on their circle.  Then it goes down onto
their circle, or it rests: because it is outside their disc, or because its view is legal and has more than one colour. -/
theorem sixGoalComeBack_down (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : z ∈ τ) (sa : a ≠ z ∧ SeesOpaque p z a) (sb : b ≠ z ∧ SeesOpaque p z b)
    (ca : s z * p a 0 < s z * p z 0) (cb : s z * p z 0 < s z * p b 0) (lab : p a 1 = p b 1)
    (oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ y = a) (ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ y = b)
    (low : ∀ y, y ≠ z → SeesOpaque p z y → p z 1 < p y 1) (top : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ a → y ≠ b → p y 1 < p a 1) (nC : ¬ OnCirc (p a) (p b) (p z)) :
    SixGoalComeBackDown p z a b (step5 χ n m col τ s p z) ∨
      (step5 χ n m col τ s p z = p z ∧ (InDisc (p a) (p b) (p z) → 1 < (viewAt (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z)).k)) := by
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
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
  have g3 : fl (s z) p z 1 < fl (s z) p a 1 := by simp only [flip_one']; exact low a sa.1 sa.2
  have mf : midX (fl (s z) p a) (fl (s z) p b) = s z * midX (p a) (p b) := by unfold midX; simp only [flip_zero']; ring
  have rf' : radius (fl (s z) p a) (fl (s z) p b) = radius (p a) (p b) := by unfold radius; simp only [flip_zero']; rw [← mul_sub, abs_mul, sabs, one_mul]
  have sq : ((s z * p z 0 - s z * midX (p a) (p b)) ^ 2 + (p z 1 - p a 1) ^ 2) = (p z 0 - midX (p a) (p b)) ^ 2 + (p z 1 - p a 1) ^ 2 := by
    linear_combination ((p z 0 - midX (p a) (p b)) ^ 2) * ss
  have gf : gap (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) = gap (p a) (p b) (p z) := by
    unfold gap; rw [mf, rf']; simp only [flip_zero', flip_one']; rw [sq]
  have cf : ∀ y, OnCirc (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ OnCirc (p a) (p b) y := fun y => fiveEndlessRun_circ_flip (hs z) _ _ _
  have g5 : ¬ OnCirc (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) := fun h => nC ((cf _).1 h)
  have hc : ∃ y ∈ (globalView col (fl (s z) p) z).image Prod.fst, y 0 ≠ fl (s z) p z 0 := ⟨_, mem a sa.1 sa.2, by simp only [flip_zero']; exact ca.ne⟩
  have eX : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) =
      looseRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) := by
    unfold rule5By midRule5By
    rw [ite_eq_right hT, eL, eR, ite_eq_right (not_not.2 ⟨g1, g2⟩), ite_eq_right g3.ne, ite_eq_right, ite_eq_right g5]
    rintro (h | ⟨y, h1, h2, h3, h4⟩)
    · linarith
    · obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 h1
      have := top i i1 ((sv i).1 i2) (fun h => h2 (by rw [h])) fun h => h3 (by rw [h])
      simp only [flip_one'] at h4
      linarith
  by_cases D : InDisc (p a) (p b) (p z)
  swap
  · refine Or.inr ⟨?_, fun h => absurd h D⟩
    have g4 : ¬ InDisc (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) := by
      unfold InDisc; rw [mf, rf']; simp only [flip_zero', flip_one']; rw [sq]; exact D
    rw [e1, eX, looseRule5By, ite_eq_left g4]
    exact Program.flip_flip (hs z) _
  have g4 : InDisc (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) := by
    unfold InDisc; rw [mf, rf']; simp only [flip_zero', flip_one']; rw [sq]; exact D
  have nr : ¬ ((∃ y ∈ (globalView col (fl (s z) p) z).image Prod.fst, y 0 = fl (s z) p z 0 ∧ y 1 < fl (s z) p z 1) ∨ Flanked ((globalView col (fl (s z) p) z).image Prod.fst) (fl (s z) p z)) := by
    have L : ∀ y ∈ (globalView col (fl (s z) p) z).image Prod.fst, fl (s z) p z 1 < y 1 := fun y hy => by
      obtain ⟨i, i1, i2, rfl⟩ := mem_vis.1 hy
      simp only [flip_one']; exact low i i1 ((sv i).1 i2)
    rintro (⟨y, h1, -, h2⟩ | ⟨⟨y, h1, h2, -⟩, -⟩) <;> linarith [L y h1]
  unfold looseRule5By at eX
  rw [ite_eq_right (not_not.2 g4)] at eX
  split_ifs at eX with c1
  · right
    exact ⟨by rw [e1, eX]; exact Program.flip_flip (hs z) _, fun _ => c1.2.1⟩
  left
  obtain ⟨d1, d2⟩ := down_low hχ hc g2 g4 g5 g3
  have k1 := horiz_pos hc
  have k2 := gap_pos g2 g4 g5
  obtain ⟨w, hw, ew⟩ := aim5_param (S := (globalView col (fl (s z) p) z).image Prod.fst) (z := fl (s z) p z) hχ fun w => lower (fl (s z) p a) (fl (s z) p b)
    (fl (s z) p z 0 + w.1 * (inward (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) * min (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) / 3) (gap (fl (s z) p a) (fl (s z) p b) (fl (s z) p z))))
  have hd : downBy χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) 0 - fl (s z) p z 0 =
      w.1 * (inward (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) * min (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) / 3) (gap (fl (s z) p a) (fl (s z) p b) (fl (s z) p z))) := by
    unfold downBy; rw [ew]; simp [lower]
  rw [← eX] at d1 d2 hd
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by rw [e1]; exact Program.flip_flip (hs z) _
  rw [← hx] at d1 d2 hd
  have k3 := lt_min (by positivity : 0 < horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) / 3) k2
  set M := min (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) / 3) (gap (fl (s z) p a) (fl (s z) p b) (fl (s z) p z)) with hM
  have ia : |inward (fl (s z) p a) (fl (s z) p b) (fl (s z) p z)| = 1 := by unfold inward; split_ifs <;> norm_num
  simp only [flip_zero', ← mul_sub] at hd
  have hab : |step5 χ n m col τ s p z 0 - p z 0| = w.1 * M := by
    have := congrArg abs hd
    rwa [abs_mul, sabs, one_mul, abs_mul, abs_mul, ia, one_mul, abs_of_pos hw.1.1, abs_of_pos k3] at this
  have hlt : w.1 * M < M := by nlinarith [hw.1.2]
  refine ⟨(cf _).1 d1, by simpa only [flip_one'] using d2, ?_, fun i hi => ?_, ?_⟩
  · rw [hab, ← gf]; exact hlt.trans_le (min_le_right _ _)
  · have h1 := FiveDistinct.horiz_all (col := col) hq (i := z) (r := i) (by simp only [flip_zero']; exact fun h => hi (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at h1
    rw [hab]
    have := min_le_left (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) / 3) (gap (fl (s z) p a) (fl (s z) p b) (fl (s z) p z))
    linarith
  · have e : (step5 χ n m col τ s p z 0 - p z 0) * (midX (p a) (p b) - p z 0) =
        (s z * (step5 χ n m col τ s p z 0 - p z 0)) * (s z * midX (p a) (p b) - s z * p z 0) := by
      linear_combination (-(step5 χ n m col τ s p z 0 - p z 0) * (midX (p a) (p b) - p z 0)) * ss
    rw [e, hd]
    have wM : 0 < w.1 * M := mul_pos hw.1.1 k3
    unfold inward
    rw [mf]
    simp only [flip_zero']
    split_ifs with c
    · rw [show ∀ x : ℝ, w.1 * (-1 * M) * x = w.1 * M * -x from fun x => by ring]
      exact mul_nonneg wM.le (by linarith)
    · push Not at c
      rw [one_mul]
      exact mul_nonneg wM.le (by linarith)

end Down

/-! ## The way into the disc -/

section In

variable {n m : ℕ} {p q r : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h h' j k v z : Fin n} {y y' : P}

theorem sixGoalComeBack_gapSwap {A B X : P} (hl : A 1 = B 1) : gap A B X = gap B A X := by
  unfold gap midX radius; rw [abs_sub_comm, add_comm (A 0), hl]

/-- **A step down from outside the disc ends outside the disc.** -/
theorem sixGoalComeBack_downOut (Q : SixGoalSecondShape o p e f z g h k y) (W : SixGoalComeBackDown p z k g y) : ¬ InDisc (p e) (p f) y := by
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3; have lv := Q.lev; have hl := Q.hl; have zl := Q.zl
  obtain ⟨x1, x2⟩ := Q.pair.strict Q.zi.1 Q.zi.2
  have lo := Q.pair.low z Q.zi.1 Q.zi.2
  have le := Q.pair.lev
  have oo : o * o = 1 := by rcases Q.pair.ho with h | h <;> rw [h] <;> norm_num
  have oa : |o| = 1 := by rcases Q.pair.ho with h | h <;> rw [h] <;> norm_num
  have out := Q.out
  have te := Q.te; have tf := Q.tf
  rw [sixGoalInside_discIff le.symm] at out ⊢
  push Not at out
  have hC := (sixGoalInside_circIff lv.symm).1 W.circ
  have sk := W.short k fun h => by rw [h] at c1; exact lt_irrefl _ c1
  have sh := W.short h fun h => by rw [h] at c2; exact lt_irrefl _ c2
  have ab : ∀ x w : ℝ, |x - w| = |o * x - o * w| := fun x w => by rw [← mul_sub, abs_mul, oa, one_mul]
  have gp := W.gp
  have rr : radius (p k) (p g) = (o * p g 0 - o * p k 0) / 2 := by unfold radius; rw [ab, abs_of_pos (by linarith)]
  unfold gap at gp
  rw [rr, ab] at gp
  rw [ab, ab (p k 0), abs_of_neg (show o * p k 0 - o * p z 0 < 0 by linarith)] at sk
  rw [ab, ab (p h 0), abs_of_pos (show 0 < o * p h 0 - o * p z 0 by linarith)] at sh
  have dn := W.low
  have inn := W.inn
  obtain ⟨T, hT⟩ : ∃ T, T = p e 1 - p z 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = o * p e 0 - o * p z 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = o * p z 0 - o * p f 0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = o * p g 0 - o * p z 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = o * p z 0 - o * p k 0 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = o * p h 0 - o * p z 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = p k 1 - p z 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p h 1 - p z 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = p z 1 - y 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = o * y 0 - o * p z 0 := ⟨_, rfl⟩
  have kl : B * T = b * v := by
    unfold turn at tf; rw [hB, hT, hb, hv]; linear_combination o * tf - (o * p z 0 - o * p k 0) * le
  have hh : C * T = a * w := by
    unfold turn at te; rw [hC', hT, ha, hw]; linear_combination (-o) * te
  have O : a * b < T ^ 2 := by
    rw [ha, hb, hT]
    linarith [show (o * p e 0 - o * p z 0) * (o * p z 0 - o * p f 0) = -((p z 0 - p e 0) * (p z 0 - p f 0)) by linear_combination (-(p z 0 - p e 0) * (p z 0 - p f 0)) * oo,
      show (p e 1 - p z 1) ^ 2 = (p z 1 - p e 1) ^ 2 by ring]
  have Y : (v + D) ^ 2 = (A - t) * (B + t) := by
    rw [hv, hD, hA, hB, ht]; linear_combination hC + ((y 0 - p k 0) * (y 0 - p g 0)) * oo
  have G : ((A + B) / 2 - A) ^ 2 + v ^ 2 < ((A + B) / 2 - |t|) ^ 2 := by
    have h1 : √((p z 0 - midX (p k) (p g)) ^ 2 + (p z 1 - p k 1) ^ 2) < (A + B) / 2 - |t| := by rw [hA, hB, ht]; linarith
    rw [Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) h1)] at h1
    refine lt_of_eq_of_lt ?_ h1
    unfold midX; rw [hA, hB, hv]; linear_combination ((p z 0 - (p k 0 + p g 0) / 2) ^ 2) * oo
  have N : 0 ≤ t * (A - B) := by
    have : t * (A - B) = 2 * ((y 0 - p z 0) * (midX (p k) (p g) - p z 0)) := by
      unfold midX; rw [ht, hA, hB]; linear_combination ((y 0 - p z 0) * (p k 0 + p g 0 - 2 * p z 0)) * oo
    rw [this]; linarith
  rw [← ht] at sk sh
  have fin : (a - t) * (b + t) < (T + D) ^ 2 → 0 < (y 0 - p e 0) * (y 0 - p f 0) + (y 1 - p e 1) ^ 2 := fun h => by
    have e1 : (a - t) * (b + t) = -((y 0 - p e 0) * (y 0 - p f 0)) := by
      rw [ha, hb, ht]; linear_combination (-(y 0 - p e 0) * (y 0 - p f 0)) * oo
    have e2 : (T + D) ^ 2 = (y 1 - p e 1) ^ 2 := by rw [hT, hD]; ring
    rw [e1, e2] at h; linarith
  have T0 : 0 < T := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have v0 : 0 < v := by linarith
  have D0 : 0 < D := by linarith
  have wv : w < v := by linarith
  push Not
  refine fin ?_
  rcases le_or_gt 0 t with t0 | t0
  · rw [abs_of_nonneg t0] at G sk sh
    refine sixGoalComeBack_toward T0 b0 v0 D0 t0 O kl (sixGoalComeBack_chord (B := A) B0 v0 D0 t0 (by linarith) (by rw [Y]; ring) ?_)
    rwa [add_comm B A, show ((A + B) / 2 - B) ^ 2 = ((A + B) / 2 - A) ^ 2 by ring]
  · rw [abs_of_neg t0] at G sk sh
    have AB : A ≤ B := by by_contra h; exact absurd (mul_neg_of_neg_of_pos t0 (sub_pos.2 (not_le.1 h))) (not_lt.2 N)
    have hd : 3 * (-t * T) ≤ a * v := by
      have h1 := mul_lt_mul_of_pos_right (show 3 * -t < C by linarith) T0
      have h2 := mul_lt_mul_of_pos_left wv a0
      linarith
    have := sixGoalComeBack_away (d := -t) T0 b0 A0 v0 D0 (by linarith) O kl hd (by linarith) AB (by rw [Y]; ring) (sixGoalComeBack_chord A0 v0 D0 (by linarith) (by linarith) (by rw [Y]; ring) G)
    linarith [show (a + -t) * (b - -t) = (a - t) * (b + t) by ring]

/-- **A robot comes into the disc only from a rational place of its own circle**, for every choice, in the names of the shape: `g` and `k` are the ends of what `z` sees. -/
theorem sixGoalComeBack_shape (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z)
    (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) : OnCirc (p g) (p k) (p z) ∧ FiveSingleBlindRat (p g) (p k) (p z) := by
  by_cases C : OnCirc (p g) (p k) (p z)
  · exact ⟨C, (Q.go.rat C).resolve_right (by rintro ⟨v, vz, -, h⟩; exact absurd (Q.lowest vz) (not_lt.2 h))⟩
  exfalso
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨na, nb⟩ := Q.toSixGoalInsideBase.blind hχ hp hs hm
  have sk := StageInside.sees_symm (sixGoalReturns_seers Q hp Q.ci.1 Q.ci.2 Q.cz).1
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
  have W : SixGoalComeBackDown p z k g (step5 χ n m col τ s p z) := by
    have so : s z = o ∨ s z = -o := by rcases hs z with h | h <;> rcases Q.pair.ho with h' | h' <;> rw [h, h'] <;> norm_num
    rcases so with e1 | e1
    · exact (sixGoalComeBack_down hχ hp hs hσ ⟨Q.cz, sk⟩ ⟨Q.az, Q.sg⟩ (by rw [e1]; exact c1) (by rw [e1]; linarith) Q.lev.symm (fun v h1 h2 => by rw [e1]; exact lk v h1 h2) (fun v h1 h2 => by rw [e1]; exact lg v h1 h2)
        (fun v h1 _ => Q.lowest h1) (fun v h1 h2 h3 h4 => by rw [← Q.lev]; exact top v h1 h2 h4 h3) fun h => C ((fiveEndlessRun_circ_swap Q.lev).2 h)).resolve_right fun h => hm h.1
    · have W := (sixGoalComeBack_down hχ hp hs hσ ⟨Q.az, Q.sg⟩ ⟨Q.cz, sk⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) Q.lev (fun v h1 h2 => by rw [e1]; exact (lg v h1 h2).imp (fun h => by linarith) id)
        (fun v h1 h2 => by rw [e1]; exact (lk v h1 h2).imp (fun h => by linarith) id) (fun v h1 _ => Q.lowest h1) (fun v h1 h2 h3 h4 => top v h1 h2 h3 h4) C).resolve_right fun h => hm h.1
      exact ⟨(fiveEndlessRun_circ_swap Q.lev).1 W.circ, W.low, by rw [sixGoalComeBack_gapSwap Q.lev.symm]; exact W.gp, W.short, by
        have := W.inn; unfold midX at this ⊢; rw [add_comm (p k 0)]; exact this⟩
  exact sixGoalComeBack_downOut Q W into

/-- **The way into the disc**, for every choice, wherever the other three are and whatever they see: if `z`, one of four robots between the ends, is outside the disc before the round and in it after the round, then before the round it was
on the circle over two level robots `g`, `k` between the ends that it saw, one on each side, at a rational place of this circle. -/
theorem sixGoalComeBack_in (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) :
    ∃ g k, (g ≠ e ∧ g ≠ f) ∧ (k ≠ e ∧ k ≠ f) ∧ SeesOpaque p z g ∧ SeesOpaque p z k ∧ p g 1 = p k 1 ∧ p g 0 ≠ p k 0 ∧ OnCirc (p g) (p k) (p z) ∧ FiveSingleBlindRat (p g) (p k) (p z) := by
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => S.out (by rw [h] at into; exact into)
  have key : ∀ {o : ℝ} {e f g h k : Fin n}, SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) → InDisc (p e) (p f) (step5 χ n m col τ s p z) →
      ∃ g k, (g ≠ e ∧ g ≠ f) ∧ (k ≠ e ∧ k ≠ f) ∧ SeesOpaque p z g ∧ SeesOpaque p z k ∧ p g 1 = p k 1 ∧ p g 0 ≠ p k 0 ∧ OnCirc (p g) (p k) (p z) ∧ FiveSingleBlindRat (p g) (p k) (p z) := fun {o e f g h k} Q i => by
    obtain ⟨h1, h2⟩ := sixGoalComeBack_shape Q hχ hp hs hm i
    refine ⟨g, k, Q.ai, Q.ci, Q.sg, StageInside.sees_symm (sixGoalReturns_seers Q hp Q.ci.1 Q.ci.2 Q.cz).1, Q.lev, fun h => ?_, h1, h2⟩
    have := Q.c1; have := Q.c2; have := Q.c3
    have : o * p g 0 = o * p k 0 := by rw [h]
    linarith
  rcases sixGoalSecond_shape S hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact key Q into
  · obtain ⟨g, k, h1, h2, h3⟩ := key Q ((fiveQuiet_disc_swap S.pair.lev).2 into)
    exact ⟨g, k, h1.symm, h2.symm, h3⟩

/-- **From where a step outside took it, `z` does not come in over the same two robots**, for every choice: `z` made a step in the state `p` with `g`, `k` as the ends of its view.  In a later state `r` it is still where this step
ended, `g` and `k` are where they were, and they are the ends of its view again.  Then its next step ends outside the disc. -/
theorem sixGoalComeBack_again (Q0 : SixGoalSecondShape o p e f z g h k y) (Q : SixGoalSecondShape o r e f z g h' k (step5 χ n m col τ s r z)) (hχ : Chooser χ) (hr : Function.Injective r) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (zz : r z = y) (gg : r g = p g) (kk : r k = p k) : ¬ InDisc (r e) (r f) (step5 χ n m col τ s r z) := fun into => by
  have hm : step5 χ n m col τ s r z ≠ r z := fun h => Q.out (by rw [h] at into; exact into)
  obtain ⟨h1, h2⟩ := sixGoalComeBack_shape Q hχ hr hs hm into
  rw [gg, kk, zz] at h1 h2
  exact Q0.go.irr h1 h2

end In

/-! ## A robot that sees neither end can leave the disc without a reason to sink -/

section Blind

variable {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ}

/-- The ends are the robots 0 and 1.  Robot 2 is strictly inside; robot 3 hides end 1 and robot 4 end 0 from it; robot 5 is level with robot 3. -/
def sixGoalComeBackPlaces : Config 6 := ![!₂[-180, 0], !₂[180, 0], !₂[0, -162], !₂[20, -144], !₂[-10, -153], !₂[-99, -144]]

theorem sixGoalComeBack_inj : Function.Injective sixGoalComeBackPlaces := fun i j h => by
  have h0 := congrArg (fun x : P => x 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [sixGoalComeBackPlaces] at h0)

theorem sixGoalComeBack_pair : Pair (-1) sixGoalComeBackPlaces 0 1 := by
  refine ⟨Or.inr rfl, fun j hj => ?_, fun j hj => ?_, by norm_num [sixGoalComeBackPlaces], by norm_num [sixGoalComeBackPlaces], fun j h0 h1 => ?_⟩
  · fin_cases j <;> first | exact absurd rfl hj | (left; norm_num [sixGoalComeBackPlaces])
  · fin_cases j <;> first | exact absurd rfl hj | (left; norm_num [sixGoalComeBackPlaces])
  · fin_cases j <;> first | exact absurd rfl h0 | exact absurd rfl h1 | norm_num [sixGoalComeBackPlaces]

theorem sixGoalComeBack_blindTwo : ¬ SeesOpaque sixGoalComeBackPlaces 2 0 ∧ ¬ SeesOpaque sixGoalComeBackPlaces 2 1 := by
  constructor
  · exact sixGoalCircle_hides (l := 4) (by decide) (by decide) ⟨1 / 18, by norm_num, by norm_num, by norm_num [sixGoalComeBackPlaces], by norm_num [sixGoalComeBackPlaces]⟩
  · exact sixGoalCircle_hides (l := 3) (by decide) (by decide) ⟨1 / 9, by norm_num, by norm_num, by norm_num [sixGoalComeBackPlaces], by norm_num [sixGoalComeBackPlaces]⟩

theorem sixGoalComeBack_sees : SeesOpaque sixGoalComeBackPlaces 2 3 ∧ SeesOpaque sixGoalComeBackPlaces 2 5 := by
  constructor <;>
  · refine Distinct.sees_of fun l hl hl' b b0 b1 e0 e1 => ?_
    fin_cases l <;> first
      | exact hl rfl
      | exact hl' rfl
      | (exfalso; norm_num [sixGoalComeBackPlaces] at e0 e1; linarith)

/-- **A robot of the disc that sees neither end leaves the disc without a reason to sink**, for every choice, every activation of it and every side of its view (one colour): in `sixGoalComeBackPlaces` robot 2 is strictly inside, sees neither
end, has no `FiveQuietReason`, and is outside the disc after the round. -/
theorem sixGoalComeBack_blindOut (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (h2 : (2 : Fin 6) ∈ τ) :
    SixGoalReturnsLoose sixGoalComeBackPlaces 0 1 2 ∧ (¬ SeesOpaque sixGoalComeBackPlaces 2 0 ∧ ¬ SeesOpaque sixGoalComeBackPlaces 2 1) ∧ ¬ FiveQuietReason sixGoalComeBackPlaces 2 ∧
      ¬ InDisc (sixGoalComeBackPlaces 0) (sixGoalComeBackPlaces 1) (step5 χ 6 1 (fun _ => 0) τ s sixGoalComeBackPlaces 2) := by
  have low : ∀ y, y ≠ 2 → sixGoalComeBackPlaces 2 1 < sixGoalComeBackPlaces y 1 := fun y hy => by
    fin_cases y <;> first | exact absurd rfl hy | norm_num [sixGoalComeBackPlaces]
  have lv : sixGoalComeBackPlaces 0 1 = sixGoalComeBackPlaces 1 1 := by norm_num [sixGoalComeBackPlaces]
  have lg : sixGoalComeBackPlaces 5 1 = sixGoalComeBackPlaces 3 1 := by norm_num [sixGoalComeBackPlaces]
  refine ⟨⟨by decide, (sixGoalInside_discIff lv).2 (by norm_num [sixGoalComeBackPlaces]), fun h => by have := (sixGoalInside_circIff lv).1 h; norm_num [sixGoalComeBackPlaces] at this⟩, sixGoalComeBack_blindTwo, ?_, ?_⟩
  · rintro (⟨v, v2, -, -, h⟩ | ⟨v, w, -, -, h, -, hx, -⟩)
    · linarith [low v v2]
    · exact absurd h (low v fun h => by rw [h] at hx; exact lt_irrefl _ hx).ne'
  have who : ∀ y, y ≠ 2 → SeesOpaque sixGoalComeBackPlaces 2 y → y = 3 ∨ y = 4 ∨ y = 5 := fun y h1 h => by
    fin_cases y
    · exact absurd h sixGoalComeBack_blindTwo.1
    · exact absurd h sixGoalComeBack_blindTwo.2
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have r5 : ∀ y, y ≠ 2 → SeesOpaque sixGoalComeBackPlaces 2 y → sixGoalComeBackPlaces 5 0 < sixGoalComeBackPlaces y 0 ∨ y = 5 := fun y h1 h => by
    rcases who y h1 h with rfl | rfl | rfl
    exacts [Or.inl (by norm_num [sixGoalComeBackPlaces]), Or.inl (by norm_num [sixGoalComeBackPlaces]), Or.inr rfl]
  have r3 : ∀ y, y ≠ 2 → SeesOpaque sixGoalComeBackPlaces 2 y → sixGoalComeBackPlaces y 0 < sixGoalComeBackPlaces 3 0 ∨ y = 3 := fun y h1 h => by
    rcases who y h1 h with rfl | rfl | rfl
    exacts [Or.inr rfl, Or.inl (by norm_num [sixGoalComeBackPlaces]), Or.inl (by norm_num [sixGoalComeBackPlaces])]
  have top : ∀ y, y ≠ 2 → SeesOpaque sixGoalComeBackPlaces 2 y → y ≠ 5 → y ≠ 3 → sixGoalComeBackPlaces y 1 < sixGoalComeBackPlaces 5 1 := fun y h1 h h5 h3 => by
    rcases who y h1 h with rfl | rfl | rfl
    exacts [absurd rfl h3, by norm_num [sixGoalComeBackPlaces], absurd rfl h5]
  have a5 : sixGoalComeBackPlaces 5 0 < sixGoalComeBackPlaces 2 0 := by norm_num [sixGoalComeBackPlaces]
  have a3 : sixGoalComeBackPlaces 2 0 < sixGoalComeBackPlaces 3 0 := by norm_num [sixGoalComeBackPlaces]
  have D : InDisc (sixGoalComeBackPlaces 5) (sixGoalComeBackPlaces 3) (sixGoalComeBackPlaces 2) := (sixGoalInside_discIff lg).2 (by norm_num [sixGoalComeBackPlaces])
  have C : ¬ OnCirc (sixGoalComeBackPlaces 5) (sixGoalComeBackPlaces 3) (sixGoalComeBackPlaces 2) := fun h => by have := (sixGoalInside_circIff lg).1 h; norm_num [sixGoalComeBackPlaces] at this
  have one : ∀ V : View 1, ¬ 1 < V.k := fun V h => by
    have := Finset.card_le_univ (V.seen.image Prod.snd)
    rw [Fintype.card_fin] at this
    exact absurd h (not_lt.2 this)
  have W : SixGoalComeBackDown sixGoalComeBackPlaces 2 5 3 (step5 χ 6 1 (fun _ => 0) τ s sixGoalComeBackPlaces 2) := by
    obtain ⟨s3, s5⟩ := sixGoalComeBack_sees
    rcases hs 2 with e1 | e1
    · exact (sixGoalComeBack_down hχ sixGoalComeBack_inj hs h2 ⟨by decide, s5⟩ ⟨by decide, s3⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) lg (fun y h1 h => by rw [e1]; exact (r5 y h1 h).imp (fun h => by linarith) id)
        (fun y h1 h => by rw [e1]; exact (r3 y h1 h).imp (fun h => by linarith) id) (fun y h1 _ => low y h1) top C).resolve_right fun h => one _ (h.2 D)
    · have W := (sixGoalComeBack_down (col := fun _ => (0 : Fin 1)) hχ sixGoalComeBack_inj hs h2 ⟨by decide, s3⟩ ⟨by decide, s5⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) lg.symm
        (fun y h1 h => by rw [e1]; exact (r3 y h1 h).imp (fun h => by linarith) id) (fun y h1 h => by rw [e1]; exact (r5 y h1 h).imp (fun h => by linarith) id) (fun y h1 _ => low y h1)
        (fun y h1 h h3 h5 => by rw [← lg]; exact top y h1 h h5 h3) fun h => C ((fiveEndlessRun_circ_swap lg).2 h)).resolve_right fun h => one _ (h.2 (by
          exact (fiveQuiet_disc_swap lg.symm).2 D))
      exact ⟨(fiveEndlessRun_circ_swap lg).2 W.circ, W.low, by rw [sixGoalComeBack_gapSwap lg]; exact W.gp, W.short, by
        have := W.inn; unfold midX at this ⊢; rw [add_comm (sixGoalComeBackPlaces 5 0)]; exact this⟩
  generalize step5 χ 6 1 (fun _ => 0) τ s sixGoalComeBackPlaces 2 = y at W ⊢
  intro h
  have h1 := (sixGoalInside_discIff lv).1 h
  have h3 := (sixGoalInside_circIff lg).1 W.circ
  have h4 := W.short 4 (by norm_num [sixGoalComeBackPlaces])
  have h5 := W.inn
  have h6 := W.low
  norm_num [sixGoalComeBackPlaces, midX] at h1 h3 h4 h5 h6
  rw [abs_lt] at h4
  have h7 : y 0 ≤ 0 := by linarith
  have h8 : 1296 < (y 1 + 144) ^ 2 := by nlinarith [h4.1]
  have h9 : y 1 < -180 := by nlinarith
  nlinarith [sq_nonneg (y 0)]

end Blind

/-! ## When the two outer robots stand on irrational places of the circle -/

section Settled

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k v z : Fin n}

/-- **Settled**: four robots between the ends in different columns, in the order `k`, `z`, `h`, `g` from the end `f` to the end `e`; the two outer ones, `k` and `g`, stand on irrational places of the circle over the ends. -/
structure SixGoalComeBackSettled (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop where
  pair : Pair o p e f
  ki : k ≠ e ∧ k ≠ f
  zi : z ≠ e ∧ z ≠ f
  hi : h ≠ e ∧ h ≠ f
  gi : g ≠ e ∧ g ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = k ∨ j = z ∨ j = h ∨ j = g
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  kc : SixGoalCircleIrr p e f k
  gc : SixGoalCircleIrr p e f g

theorem sixGoalComeBack_ne (h : o * p i 0 < o * p j 0) : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h

theorem sixGoalComeBack_looseSwap (H : Pair o p e f) (hv : SixGoalReturnsLoose p e f v) : SixGoalReturnsLoose p f e v :=
  ⟨hv.1.symm, (fiveQuiet_disc_swap H.lev.symm).1 hv.2.1, fun h => hv.2.2 ((fiveEndlessRun_circ_swap H.lev.symm).2 h)⟩

namespace SixGoalComeBackSettled

/-- The same state seen from the other side. -/
theorem swap (S : SixGoalComeBackSettled o p e f k z h g) : SixGoalComeBackSettled (-o) p f e g h z k := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have irr : ∀ {j}, SixGoalCircleIrr p e f j → SixGoalCircleIrr p f e j := fun H =>
    ⟨(fiveEndlessRun_circ_swap S.pair.lev.symm).1 H.1, fun h => H.2 ((fiveQuiet_rat_swap S.pair.lev.symm).2 h)⟩
  exact ⟨Pair.swap S.pair, S.gi.symm, S.hi.symm, S.zi.symm, S.ki.symm, fun j h h' => by have := S.all j h' h; clear * - this; tauto, by linarith, by linarith, by linarith, irr S.gc, irr S.kc⟩

variable (S : SixGoalComeBackSettled o p e f k z h g)
include S

theorem base (out : ¬ InDisc (p e) (p f) (p z)) : SixGoalInsideBase o p e f z g h k := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  exact ⟨S.pair, S.zi, S.gi, S.hi, S.ki, fun j h h' => by have := S.all j h h'; clear * - this; tauto, out, (sixGoalComeBack_ne (c2.trans c3)).symm, (sixGoalComeBack_ne c2).symm, sixGoalComeBack_ne c1,
    (sixGoalComeBack_ne c3).symm, (sixGoalComeBack_ne (c1.trans (c2.trans c3))).symm, (sixGoalComeBack_ne (c1.trans c2)).symm⟩

/-- Only the two inner robots can be strictly inside. -/
theorem inner (hv : SixGoalReturnsLoose p e f v) : v = z ∨ v = h := by
  rcases S.all v hv.1.1 hv.1.2 with e1 | e1 | e1 | e1
  · exact absurd S.kc.1 (e1 ▸ hv.2.2)
  · exact Or.inl e1
  · exact Or.inr e1
  · exact absurd S.gc.1 (e1 ▸ hv.2.2)

theorem kz (hp : Function.Injective p) : SeesOpaque p k z := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hn
  obtain ⟨l, le, lf, -, -, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low k S.ki.1 S.ki.2) hn
  obtain ⟨x1, x2⟩ := sixGoalCircle_betweenCol B c1
  rcases S.all l le lf with e1 | e1 | e1 | e1 <;> rw [e1] at x1 x2 <;> linarith

/-- **Nobody in the disc is blind**: the two hiders of a blind robot are strictly inside, one on each side, so they are the two inner robots. -/
theorem seesEnd (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : SeesOpaque p j e ∨ SeesOpaque p j f := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  obtain ⟨a, b, ha, hb, -, -, ab, -, -, B, B'⟩ := sixGoalReturns_blind hp S.pair je jf na nb D
  obtain ⟨x1, x2⟩ := S.pair.strict je jf
  have y1 := (sixGoalCircle_betweenCol B x2).1
  have y2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
  rcases S.inner ha with e1 | e1 <;> rcases S.inner hb with e2 | e2
  · exact ab (e1.trans e2.symm)
  · rw [e1] at y1; rw [e2] at y2; linarith
  · rw [e1] at y1; rw [e2] at y2
    rcases S.all j je jf with e3 | e3 | e3 | e3 <;> rw [e3] at y1 y2 <;> linarith
  · exact ab (e1.trans e2.symm)

/-- **All steps are short**, for every choice, while somebody is strictly inside. -/
theorem near (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) :
    SixGoalInsideNear p j (step5 χ n m col τ s p j) := by
  by_cases D : InDisc (p e) (p f) (p j)
  · exact (sixGoalReturns_quiet hχ hp S.pair hs je jf (S.seesEnd hp je jf D) hv).imp id fun h => h.2.2.short
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  rcases S.all j je jf with e1 | e1 | e1 | e1
  · exact absurd (le_of_eq S.kc.1) (e1 ▸ D)
  · subst e1
    rcases sixGoalSecond_shape (S.base D) hχ hp hs hm with ⟨_, _, _, Q⟩ | ⟨_, _, _, Q⟩ <;> exact Or.inr Q.go.short
  · subst e1
    rcases sixGoalSecond_shape (S.swap.base fun h => D ((fiveQuiet_disc_swap S.pair.lev).1 h)) hχ hp hs hm with ⟨_, _, _, Q⟩ | ⟨_, _, _, Q⟩ <;> exact Or.inr Q.go.short
  · exact absurd (le_of_eq S.gc.1) (e1 ▸ D)

/-- **The outer robot `k` rests, or it hides a robot outside the disc from the end `f`** and goes to an irrational place of the circle, for every choice, while somebody is strictly inside. -/
theorem kMove (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p k = p k ∨ ((OnCirc (p e) (p f) (step5 χ n m col τ s p k) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p k)) ∧
      ((h ≠ k ∧ ¬ InDisc (p e) (p f) (p h) ∧ turn (p f) (p k) (p h) = 0) ∨ (¬ InDisc (p e) (p f) (p z) ∧ turn (p f) (p k) (p z) = 0))) := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rcases sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs S.ki.1 S.ki.2 (S.seesEnd hp S.ki.1 S.ki.2 (le_of_eq S.kc.1)) hv with r | ⟨se, -, M⟩
  · exact Or.inl r
  right
  rcases M.kind with ⟨no, -⟩ | ⟨-, -, K2, K3⟩
  · exact absurd S.kc.1 no
  rcases K3 with r | ⟨u, uk, su, ou, tu⟩
  · exact absurd r S.kc.2
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have ue : u ≠ e := fun h => ou (by rw [h]; exact le_of_eq ce)
  have uf : u ≠ f := fun h => ou (by rw [h]; exact le_of_eq cf)
  have C := K2.resolve_right fun h => ou (h u uk su ue uf)
  have ku : o * p k 0 < o * p u 0 := by
    rcases S.all u ue uf with e1 | e1 | e1 | e1
    · exact absurd e1 uk
    all_goals rw [e1]; linarith
  have tk : turn (p f) (p k) (p u) = 0 := by
    rcases tu with tu | tu
    · exact absurd se (sixGoalCircle_hides uk ue (sixGoalCircle_betweenOf (o := o) (by unfold turn at tu ⊢; linarith) ku (S.pair.strict ue uf).2))
    · unfold turn at tu ⊢; linarith
  refine ⟨⟨C, M.rat C⟩, ?_⟩
  rcases S.all u ue uf with e1 | e1 | e1 | e1
  · exact absurd e1 uk
  · exact Or.inr ⟨e1 ▸ ou, e1 ▸ tk⟩
  · exact Or.inl ⟨e1 ▸ uk, e1 ▸ ou, e1 ▸ tk⟩
  · exact absurd (le_of_eq S.gc.1) (e1 ▸ ou)

/-- **Settled stays**, for every choice, in a round in which the ends rest and somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackSettled o q e f k z h g := by
  have N : ∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (q j) := fun j je jf => by rw [es]; exact S.near hχ hp hs hv je jf
  have K : SixGoalCircleIrr q e f k := by
    unfold SixGoalCircleIrr
    rw [ee, ef, es]
    rcases S.kMove (col := col) (τ := τ) hχ hp hs hv with r | r
    · rw [r]; exact S.kc
    · exact r.1
  have G : SixGoalCircleIrr q e f g := by
    unfold SixGoalCircleIrr
    rw [ee, ef, es]
    rcases S.swap.kMove (col := col) (τ := τ) hχ hp hs (sixGoalComeBack_looseSwap S.pair hv) with r | r
    · rw [r]; exact S.gc
    · exact ⟨(fiveEndlessRun_circ_swap S.pair.lev).1 r.1.1, fun h => r.1.2 ((fiveQuiet_rat_swap S.pair.lev).2 h)⟩
  have Nk := N k S.ki.1 S.ki.2; have Nz := N z S.zi.1 S.zi.2; have Nh := N h S.hi.1 S.hi.2; have Ng := N g S.gi.1 S.gi.2
  exact ⟨H, S.ki, S.zi, S.hi, S.gi, S.all, sixGoalInside_order S.pair.ho Nk Nz S.c1, sixGoalInside_order S.pair.ho Nz Nh S.c2, sixGoalInside_order S.pair.ho Nh Ng S.c3, K, G⟩

/-- **The way out**, for every choice: if `z` leaves the disc and somebody is strictly inside after the round, then `k` rests in this round and `z` ends off the line through `f` and `k`. -/
theorem exit (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) (D : InDisc (p e) (p f) (p z))
    (out : ¬ InDisc (p e) (p f) (q z)) (hv : SixGoalReturnsLoose q e f v) : q k = p k ∧ turn (p f) (p k) (q z) ≠ 0 := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rw [es] at out
  obtain ⟨⟨-, sf⟩, L, -, -⟩ := sixGoalReturns_exitSees hχ hp S.pair hs S.zi.1 S.zi.2 (S.seesEnd hp S.zi.1 S.zi.2 D) D out
  have K : q k = p k := by
    rw [es]
    rcases S.kMove (col := col) (τ := τ) hχ hp hs L with r | ⟨C, ⟨-, oh, th⟩ | ⟨oz, -⟩⟩
    · exact r
    · exfalso
      obtain ⟨vi, v1, v2⟩ := hv
      rw [ee, ef] at v1 v2
      rw [es] at v1 v2
      have vh : v = h := by
        rcases S.all v vi.1 vi.2 with e1 | e1 | e1 | e1
        · exact absurd C.1 (e1 ▸ v2)
        · exact absurd v1 (e1 ▸ out)
        · exact e1
        · refine absurd ?_ (e1 ▸ v2)
          rcases S.swap.kMove (col := col) (τ := τ) hχ hp hs (sixGoalComeBack_looseSwap S.pair L) with r | r
          · rw [r]; exact S.gc.1
          · exact (fiveEndlessRun_circ_swap S.pair.lev).1 r.1.1
      rw [vh] at v1
      have hm : step5 χ n m col τ s p h ≠ p h := fun h => oh (by rw [h] at v1; exact v1)
      rcases sixGoalSecond_shape (S.swap.base fun h => oh ((fiveQuiet_disc_swap S.pair.lev).1 h)) hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
      · have d2 := Q.c2; have d3 := Q.c3
        have eh : h' = k ∨ h' = z := by
          rcases S.all h' Q.bi.2 Q.bi.1 with e1 | e1 | e1 | e1
          · exact Or.inl e1
          · exact Or.inr e1
          all_goals exfalso; rw [e1] at d2; linarith
        have eg : g' = k := by
          rcases S.all g' Q.ai.2 Q.ai.1 with e1 | e1 | e1 | e1
          · exact e1
          all_goals exfalso; rcases eh with e2 | e2 <;> rw [e1, e2] at d3 <;> linarith
        have eh' : h' = z := eh.resolve_left fun e2 => by rw [eg, e2] at d3; exact lt_irrefl _ d3
        have te := Q.te
        have sg := Q.sg
        rw [eh'] at te
        rw [eg] at sg
        have fh : p f 0 ≠ p h 0 := sixGoalInside_col (S.pair.strict S.hi.1 S.hi.2).1
        have ln := (sixGoalInside_line2 (A := p f) (B := p h) (C := p z) (D := p k) (by unfold turn at te ⊢; linarith) (by unfold turn at th ⊢; linarith) fh).2
        exact sixGoalCircle_hides (sixGoalComeBack_ne c2) (sixGoalComeBack_ne c1).symm (sixGoalCircle_betweenOf (o := -o) ln (by linarith) (by linarith)) sg
      · have d2 := Q.c2; have d3 := Q.c3
        have eh : h' = g := by
          rcases S.all h' Q.bi.1 Q.bi.2 with e1 | e1 | e1 | e1
          · exfalso; rw [e1] at d2; linarith
          · exfalso; rw [e1] at d2; linarith
          · exfalso; rw [e1] at d2; linarith
          · exact e1
        rw [eh] at d3
        rcases S.all g' Q.ai.1 Q.ai.2 with e1 | e1 | e1 | e1 <;> rw [e1] at d3 <;> linarith
    · exact absurd D oz
  refine ⟨K, ?_⟩
  rw [es]
  rcases sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs S.zi.1 S.zi.2 (Or.inr sf) L with r | ⟨-, -, M⟩
  · exact absurd D (by rw [r] at out; exact out)
  · exact M.off f k S.zi.2.symm (sixGoalComeBack_ne c1) S.ki.2.symm sf (StageInside.sees_symm (S.kz hp))

end SixGoalComeBackSettled

/-- **Gone**: Settled, `z` is outside the disc and not on the line through the end `f` and its neighbour `k`. -/
structure SixGoalComeBackGone (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop extends SixGoalComeBackSettled o p e f k z h g where
  out : ¬ InDisc (p e) (p f) (p z)
  off : turn (p f) (p k) (p z) ≠ 0

/-- **A robot that is Gone rests**, for every choice: only `k` could hide `f` from it. -/
theorem SixGoalComeBackGone.rest (S : SixGoalComeBackGone o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p z = p z := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hm
  rcases sixGoalSecond_shape (S.base S.out) hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
  · have d1 := Q.c1
    have tf := Q.tf
    rcases S.all k' Q.ci.1 Q.ci.2 with e1 | e1 | e1 | e1
    · rw [e1] at tf; exact S.off tf
    all_goals rw [e1] at d1; linarith
  · have d2 := Q.c2; have d3 := Q.c3
    have eh : h' = k := by
      rcases S.all h' Q.bi.2 Q.bi.1 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at d2; linarith
    rw [eh] at d3
    rcases S.all g' Q.ai.2 Q.ai.1 with e1 | e1 | e1 | e1 <;> rw [e1] at d3 <;> linarith

/-- **Gone stays**, for every choice, in a round in which the ends rest and somebody is strictly inside. -/
theorem SixGoalComeBackGone.next' (S : SixGoalComeBackGone o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p)
    (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) : SixGoalComeBackGone o q e f k z h g ∧ q z = p z := by
  have Z : q z = p z := by rw [es]; exact S.rest hχ hp hs
  have K : q k = p k := by
    rw [es]
    rcases S.kMove (col := col) (τ := τ) hχ hp hs hv with r | ⟨-, ⟨-, oh, -⟩ | ⟨-, tz⟩⟩
    · exact r
    · exfalso
      rcases S.inner hv with e1 | e1
      · exact S.out (e1 ▸ hv.2.1)
      · exact oh (e1 ▸ hv.2.1)
    · exact absurd tz S.off
  exact ⟨⟨S.toSixGoalComeBackSettled.next hχ hp hs hv es H ee ef, by rw [ee, ef, Z]; exact S.out, by rw [ef, K, Z]; exact S.off⟩, Z⟩

end Settled

/-! ## Who has left the disc does not come back -/

section Once

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b e f g h j k z : Fin n} {t u T : ℕ}

theorem sixGoalComeBack_settledRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackSettled o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (uT : u ≤ T) : SixGoalComeBackSettled o (c T) e f k z h g := by
  induction T, uT using Nat.le_induction with
  | base => exact S
  | succ T h1 ih =>
    have S' := ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) fun r a1 a2 => ins r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨v, hv⟩ := ins T h1 (by omega)
    obtain ⟨ee, ef⟩ := rest T h1 (by omega)
    exact S'.next hχ (hr.inj T) hs hv es (pr (T + 1) (by omega) le_rfl) ee ef

theorem sixGoalComeBack_goneRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackGone o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (uT : u ≤ T) :
    SixGoalComeBackGone o (c T) e f k z h g ∧ c T z = c u z := by
  induction T, uT using Nat.le_induction with
  | base => exact ⟨S, rfl⟩
  | succ T h1 ih =>
    obtain ⟨S', Z⟩ := ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) fun r a1 a2 => ins r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨v, hv⟩ := ins T h1 (by omega)
    obtain ⟨ee, ef⟩ := rest T h1 (by omega)
    obtain ⟨S'', Z'⟩ := S'.next' hχ (hr.inj T) hs hv es (pr (T + 1) (by omega) le_rfl) ee ef
    exact ⟨S'', Z'.trans Z⟩

/-- **After a way out the robot is Gone**, for every choice, seen from the side on which it is next to the outer robot. -/
theorem sixGoalComeBack_gone (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackSettled o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r ≤ T → ∃ v, SixGoalReturnsLoose (c r) e f v) (ut : u ≤ t) (tT : t < T) (je : j ≠ e) (jf : j ≠ f)
    (D : InDisc (c t e) (c t f) (c t j)) (out : ¬ InDisc (c (t + 1) e) (c (t + 1) f) (c (t + 1) j)) :
    (SixGoalComeBackGone o (c T) e f k j h g ∨ SixGoalComeBackGone (-o) (c T) f e g j z k) ∧ c T j = c (t + 1) j := by
  have S0 := sixGoalComeBack_settledRun (T := t) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) ut
  have S1 := sixGoalComeBack_settledRun (T := t + 1) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) (by omega)
  obtain ⟨s, hs, es⟩ := hr.step t
  obtain ⟨ee, ef⟩ := rest t ut tT
  obtain ⟨v, hv⟩ := ins (t + 1) (by omega) (by omega)
  have out' := out
  rw [ee, ef] at out'
  rcases S0.all j je jf with e1 | e1 | e1 | e1
  · exact absurd (le_of_eq S1.kc.1) (e1 ▸ out)
  · subst e1
    obtain ⟨K, L⟩ := S0.exit hχ (hr.inj t) hs es ee ef D out' hv
    have G : SixGoalComeBackGone o (c (t + 1)) e f k j h g := ⟨S1, out, by rw [ef, K]; exact L⟩
    obtain ⟨G', Z⟩ := sixGoalComeBack_goneRun (T := T) hχ hr G (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => rest r (by omega) a2) (fun r a1 a2 => ins r (by omega) a2.le) (by omega)
    exact ⟨Or.inl G', Z⟩
  · subst e1
    have sw := S0.pair.lev.symm
    obtain ⟨K, L⟩ := S0.swap.exit hχ (hr.inj t) hs es ef ee ((fiveQuiet_disc_swap sw).1 D) (fun h => out' ((fiveQuiet_disc_swap sw).2 h)) (sixGoalComeBack_looseSwap S1.pair hv)
    have G : SixGoalComeBackGone (-o) (c (t + 1)) f e g j z k := ⟨S1.swap, fun h => out ((fiveQuiet_disc_swap S1.pair.lev.symm).2 h), by rw [ee, K]; exact L⟩
    obtain ⟨G', Z⟩ := sixGoalComeBack_goneRun (T := T) hχ hr G (fun r a1 a2 => Pair.swap (pr r (by omega) a2)) (fun r a1 a2 => (rest r (by omega) a2).symm)
      (fun r a1 a2 => by obtain ⟨w, hw⟩ := ins r (by omega) a2.le; exact ⟨w, sixGoalComeBack_looseSwap (pr r (by omega) a2.le) hw⟩) (by omega)
    exact ⟨Or.inr G', Z⟩
  · exact absurd (le_of_eq S1.gc.1) (e1 ▸ out)

/-- **Who has left the disc never moves again and does not come back**, for every choice: four robots between the ends, Settled in the round `u`; up to the round `T` the ends are a `Pair` and rest, and somebody is strictly inside
the disc.  If `j` is in the disc in the round `t` and outside after it, then it is at the same place, outside, up to `T`. -/
theorem sixGoalComeBack_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackSettled o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r ≤ T → ∃ v, SixGoalReturnsLoose (c r) e f v) (ut : u ≤ t) (tT : t < T) (je : j ≠ e) (jf : j ≠ f)
    (D : InDisc (c t e) (c t f) (c t j)) (out : ¬ InDisc (c (t + 1) e) (c (t + 1) f) (c (t + 1) j)) : c T j = c (t + 1) j ∧ ¬ InDisc (c T e) (c T f) (c T j) := by
  obtain ⟨G, Z⟩ := sixGoalComeBack_gone hχ hr S pr rest ins ut tT je jf D out
  refine ⟨Z, ?_⟩
  rcases G with G | G
  · exact G.out
  · exact fun h => G.out ((fiveQuiet_disc_swap (pr T (by omega) le_rfl).lev.symm).1 h)

/-- **At most sixteen moves outside the disc in all**, for every choice, stays inside included: four robots between the ends, Settled in the round `u`; in the rounds from `u` to before `T` the ends rest and somebody is strictly inside
the disc.  Then a robot `j` between the ends moves in at most sixteen of these rounds while it is outside. -/
theorem sixGoalComeBack_outMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalComeBackSettled (-1) (c u) a b k z h g)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) :
    ((sixGoalCircleSteps c j u T).filter fun r => ¬ InDisc (c r a) (c r b) (c r j)).card ≤ 16 := by
  obtain ⟨ja, jb⟩ := (Finset.mem_filter.1 hj).2
  have pr := sixGoalUnseen_pairs hχ hr S.pair rest
  rcases ((sixGoalCircleSteps c j u T).filter fun r => ¬ InDisc (c r a) (c r b) (c r j)).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ (fun r => r) h0
  obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
  obtain ⟨w3, w4⟩ := Finset.mem_filter.1 w1
  obtain ⟨w5, w6⟩ := Finset.mem_Ico.1 w3
  have still : ∀ r, u ≤ r → r < w → c (r + 1) a = c r a ∧ c (r + 1) b = c r b := fun r a1 a2 => by
    have h1 := rest (r + 1) (by omega) (by omega)
    have h2 := rest r a1 (by omega)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have key : ∀ r, u ≤ r → r < w → InDisc (c r a) (c r b) (c r j) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j) := fun r a1 a2 D => by
    by_contra out
    obtain ⟨G, -⟩ := sixGoalComeBack_gone (T := w) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) still (fun r a1 a2 => ins r a1 (by omega)) a1 a2 ja jb D out
    obtain ⟨s, hs, es⟩ := hr.step w
    refine w4 ?_
    rw [es]
    rcases G with G | G
    · exact G.rest hχ (hr.inj w) hs
    · exact G.rest hχ (hr.inj w) hs
  have out : ∀ r, u ≤ r → r < w + 1 → ¬ InDisc (c r a) (c r b) (c r j) := fun r a1 a2 D => by
    have go : ∀ d, r + d ≤ w → InDisc (c (r + d) a) (c (r + d) b) (c (r + d) j) := fun d => by
      induction d with
      | zero => exact fun _ => D
      | succ d ih => exact fun h => key (r + d) (by omega) (by omega) (ih (by omega))
    have := go (w - r) (by omega)
    rw [show r + (w - r) = w by omega] at this
    exact w2 this
  refine (Finset.card_le_card (t := sixGoalCircleSteps c j u (w + 1)) fun r hr' => ?_).trans (sixGoalSecond_fewMoves hχ hr four hj S.pair (fun r a1 a2 => rest r a1 (by omega)) out)
  have h1 := hmax r hr'
  obtain ⟨r1, r2⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hr').1
  exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 r1).1, by omega⟩, r2⟩

end Once

/-! ## A step that starts on the circle -/

section Stay

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f i j v w z : Fin n}

/-- Two level ends in sight that have one colour in the chart have one colour in the view. -/
theorem sixGoalComeBack_sameEnds {a b z : P} {V : Finset (P × Fin m)} (hm : 0 < m) (hl : a 1 = b 1) (hab : a 0 < b 0) (h : (chart (viewAt a b z V)).SameEnds) :
    ∃ c, (a, c) ∈ V ∧ (b, c) ∈ V := by
  obtain ⟨c, h1, h2⟩ := ThreeInside.chart_sameEnds hm h
  have R : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have d : b 0 - a 0 ≠ 0 := by intro h; linarith
  have ua : Program.unit a b a = (-1, 0) := by
    unfold Program.unit midX; rw [R]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp
  have ub : Program.unit a b b = (1, 0) := by
    unfold Program.unit midX; rw [R, hl]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp
  obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 h1
  obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 h2
  obtain ⟨x1, x2⟩ := Prod.ext_iff.1 ex
  obtain ⟨y1, y2⟩ := Prod.ext_iff.1 ey
  have xa : x.1 = a := ThreeDistinct.unit_inj hab (x1.trans ua.symm)
  have yb : y.1 = b := ThreeDistinct.unit_inj hab (y1.trans ub.symm)
  simp only at x2 y2
  exact ⟨c, by rw [← xa, ← x2]; exact hx, by rw [← yb, ← y2]; exact hy⟩

/-- **A step that starts on the circle over the ends of the view**, with somebody in sight off it, for every choice: it goes up along this circle; or the two ends have one colour, more than one colour is in sight, and the step does not
end on a line through its start and an end. -/
theorem sixGoalComeBack_circFrame {a b z : P} {V : Finset (P × Fin m)} (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hC : OnCirc a b z) (hw : ∃ w, Loose a b (V.image Prod.fst) w)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : (OnCirc a b (midRule5By χ a b z V (V.image Prod.fst)) ∧ z 1 < midRule5By χ a b z V (V.image Prod.fst) 1) ∨
      (((∃ c, (a, c) ∈ V ∧ (b, c) ∈ V) ∧ 1 < (viewAt a b z V).k) ∧ turn z a (midRule5By χ a b z V (V.image Prod.fst)) ≠ 0 ∧ turn z b (midRule5By χ a b z V (V.image Prod.fst)) ≠ 0) := by
  obtain ⟨w, hw⟩ := hw
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_left hC] at hne ⊢
  have slide := And.intro (fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1 (slide5_up hχ hab ha hz hC hlt)
  unfold circleRule5By at hne ⊢
  by_cases d1 : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)
  · rw [ite_eq_left d1] at hne ⊢
    obtain ⟨hK, hL⟩ := d1.resolve_left fun h => h w hw
    have key : ∀ A, act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = A → perform3 (viewAt a b z V) a b z (V.image Prod.fst) A ≠ z →
        ((∃ c, (a, c) ∈ V ∧ (b, c) ∈ V) ∧ 1 < (viewAt a b z V).k) ∧ turn z a (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A) ≠ 0 ∧
          turn z b (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A) ≠ 0 := by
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
        rw [← hr] at r0 r1 r2
        have hG := good5_of_good (dive_good hm hab ha hb hC hlt r0 r1 r2).1
        have ins : ∀ {v}, v ∈ V.image Prod.fst → v ∈ insert z (V.image Prod.fst) := fun h => Finset.mem_insert_of_mem h
        have hk : 1 < (viewAt a b z V).k := by
          by_contra hk
          rw [← chart_k] at hk
          unfold act3 at h
          rw [ite_eq_left (not_lt.1 hk)] at h
          exact absurd h (by simp)
        exact ⟨⟨sixGoalComeBack_sameEnds hm hl hab hL.1.2.1, hk⟩, hG.2.2 z (Finset.mem_insert_self _ _) a (ins ha) fun h => hz (by rw [h]; exact ha),
          hG.2.2 z (Finset.mem_insert_self _ _) b (ins hb) fun h => hz (by rw [h]; exact hb)⟩
    exact Or.inr (key _ rfl hne)
  rw [ite_eq_right d1] at hne ⊢
  split_ifs at hne ⊢
  · exact Or.inl slide
  · exact absurd rfl hne
  · exact Or.inl slide
  · exact absurd rfl hne

/-- **Plain**: the ends have different colours, or all robots have one colour. -/
def SixGoalComeBackPlain (col : Fin n → Fin m) (e f : Fin n) : Prop := col e ≠ col f ∨ ∀ i j, col i = col j

theorem SixGoalComeBackPlain.swap (h : SixGoalComeBackPlain col e f) : SixGoalComeBackPlain col f e := h.imp (fun h => h.symm) id

/-- The view of a robot: who has the place `p i` in it has the colour of `i`. -/
theorem sixGoalComeBack_colour (hp : Function.Injective p) {c : Fin m} (h : (p i, c) ∈ globalView col p j) : c = col i := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
  simp only at h1 h2
  rw [← h2, hp h1]

theorem sixGoalComeBack_oneColour (h : ∀ i j, col i = col j) (a b z : P) : (viewAt a b z (globalView col p j)).k ≤ 1 := by
  unfold View.k
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨u'', -, rfl⟩ := Finset.mem_image.1 hu'
  obtain ⟨v'', -, rfl⟩ := Finset.mem_image.1 hv'
  exact h _ _

/-- **With Plain nobody goes from the circle to the inside**, for every choice: a robot on the circle that sees both ends and somebody off the circle rests or goes up along the circle. -/
theorem sixGoalComeBack_stayCirc (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j)) (we : w ≠ e) (wf : w ≠ f) (wj : w ≠ j) (sw : SeesOpaque p j w) (nw : ¬ OnCirc (p e) (p f) (p w)) :
    step5 χ n m col τ s p j = p j ∨ (OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ p j 1 < step5 χ n m col τ s p j 1) := by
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
  have wa : w ≠ a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have wb : w ≠ b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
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
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have M := sixGoalComeBack_circFrame (V := globalView col (fl (s j) p) j) (Fin.pos (col j)) hχ B.level B.lt (mem a ja.symm sa) (mem b jb.symm sb) (own_not hq) (low j ja jb) ((cv _).2 hC)
    ⟨_, mem w wj sw, hq.ne wa, hq.ne wb, low w wa wb, fun h => nw ((cv _).1 h)⟩ (by
      rw [← hr]; intro h; refine hj ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  refine (fun N => ⟨(cv _).1 N.1, by simpa only [flip_one'] using N.2⟩) (M.resolve_right ?_)
  rintro ⟨⟨⟨c, c1, c2⟩, hk⟩, -⟩
  rcases P0 with h | h
  · have h1 := (sixGoalComeBack_colour hq c1).symm.trans (sixGoalComeBack_colour hq c2)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at h1
    · exact h h1.symm
    · exact h h1
  · exact absurd hk (not_lt.2 (sixGoalComeBack_oneColour h _ _ _))

/-- **From a place of its own circle a robot leaves the lines to the ends of its view, and stays below them**, for every choice: `a`, `b` are the ends of its view, level, all others in sight are lower than these and higher than `z`, one of them is off
the circle, and `z` is on it. -/
theorem sixGoalComeBack_offOwn {a b : Fin n} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (sa : a ≠ z ∧ SeesOpaque p z a) (sb : b ≠ z ∧ SeesOpaque p z b)
    (ca : s z * p a 0 < s z * p z 0) (cb : s z * p z 0 < s z * p b 0) (lab : p a 1 = p b 1)
    (oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ y = a) (ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ y = b)
    (low : p z 1 < p a 1) (top : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ a → y ≠ b → p y 1 < p a 1) (C : OnCirc (p a) (p b) (p z))
    (wz : w ≠ z) (sw : SeesOpaque p z w) (wa : w ≠ a) (wb : w ≠ b) (nw : ¬ OnCirc (p a) (p b) (p w)) (hm : step5 χ n m col τ s p z ≠ p z) :
    (turn (p z) (p a) (step5 χ n m col τ s p z) ≠ 0 ∧ turn (p z) (p b) (step5 χ n m col τ s p z) ≠ 0) ∧ step5 χ n m col τ s p z 1 < p a 1 := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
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
  have cf : ∀ y, OnCirc (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ OnCirc (p a) (p b) y := fun y => fiveEndlessRun_circ_flip (hs z) _ _ _
  have hr : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) =
      midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) := by
    unfold rule5By; rw [ite_eq_right hT, eL, eR]
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by rw [e1]; exact Program.flip_flip (hs z) _
  have hw : ∃ w, Loose (fl (s z) p a) (fl (s z) p b) ((globalView col (fl (s z) p) z).image Prod.fst) w :=
    ⟨_, mem w wz sw, hq.ne wa, hq.ne wb, by simp only [flip_one']; exact top w wz sw wa wb, fun h => nw ((cf _).1 h)⟩
  have ne : midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) ≠ fl (s z) p z := by
    rw [← hr]; intro h; refine hm ?_
    rw [e1, h]; exact Program.flip_flip (hs z) _
  have M := sixGoalComeBack_circFrame (Fin.pos (col z)) hχ g1 g2 (mem a sa.1 sa.2) (mem b sb.1 sb.2) (own_not hq) g3 ((cf _).2 C) hw ne
  have L := (fiveQuiet_frame (Fin.pos (col z)) hχ g1 g2 (mem a sa.1 sa.2) (mem b sb.1 sb.2) (own_not hq) g3 (fun _ => hw) ne).low
  rw [← hr, ← hx] at M L
  simp only [flip_one'] at L
  refine ⟨?_, L⟩
  have tr : ∀ i, turn (p z) (p i) (step5 χ n m col τ s p z) = 0 → turn (fl (s z) p z) (fl (s z) p i) (Program.flip (s z) (step5 χ n m col τ s p z)) = 0 := fun i h => by
    rw [k0, k0, fiveQuiet_turn_flip, h, mul_zero]
  rcases M with M | ⟨-, M1, M2⟩
  · have M := (cf _).1 M.1
    exact ⟨fun h => hm (sixGoalInside_second (A := p b) (B := p a) (V := p z) lab.symm low.ne ((fiveEndlessRun_circ_swap lab).1 C) ((fiveEndlessRun_circ_swap lab).1 M) (by linarith) (by linarith) (by unfold turn; ring) h).symm,
      fun h => hm (sixGoalInside_second (A := p a) (B := p b) (V := p z) lab (by rw [← lab]; exact low.ne) C M low L (by unfold turn; ring) h).symm⟩
  · exact ⟨fun h => M1 (tr a h), fun h => M2 (tr b h)⟩

end Stay

/-! ## The order of the columns after a way in -/

section Row

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k v z : Fin n}

/-- **Firm**: `Plain`, or the robot `j` is not on a rational place of the circle over the ends. -/
def SixGoalComeBackFirm (col : Fin n → Fin m) (p : Config n) (e f j : Fin n) : Prop := SixGoalComeBackPlain col e f ∨ ¬ (OnCirc (p e) (p f) (p j) ∧ FiveSingleBlindRat (p e) (p f) (p j))

/-- **Four robots between the ends in different columns**, in the order `k`, `z`, `h`, `g` from the end `f` to the end `e`; the two outer ones, `k` and `g`, are Firm. -/
structure SixGoalComeBackLine (col : Fin n → Fin m) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop where
  pair : Pair o p e f
  ki : k ≠ e ∧ k ≠ f
  zi : z ≠ e ∧ z ≠ f
  hi : h ≠ e ∧ h ≠ f
  gi : g ≠ e ∧ g ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = k ∨ j = z ∨ j = h ∨ j = g
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  kr : SixGoalComeBackFirm col p e f k
  gr : SixGoalComeBackFirm col p e f g

theorem SixGoalComeBackFirm.swap (H : Pair o p e f) (h : SixGoalComeBackFirm col p e f j) : SixGoalComeBackFirm col p f e j :=
  h.imp SixGoalComeBackPlain.swap fun h h' => h ⟨(fiveEndlessRun_circ_swap H.lev.symm).2 h'.1, (fiveQuiet_rat_swap H.lev.symm).2 h'.2⟩

/-- **The shape of a move of an outside robot has the order of the columns**, for every number of colours and all colours: the hypotheses do not speak of colours. -/
theorem sixGoalComeBack_shape_of (B : SixGoalInsideBase o p e f z g h k) (c1 : o * p k 0 < o * p z 0) (c2 : o * p z 0 < o * p h 0) (c3 : o * p h 0 < o * p g 0)
    (all : ∀ j, j ≠ e → j ≠ f → j = k ∨ j = z ∨ j = h ∨ j = g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) := by
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
  · have d1 := Q.c1; have d2 := Q.c2; have d3 := Q.c3
    have e1 : k' = k := by
      rcases all k' Q.ci.1 Q.ci.2 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at d1; linarith
    have e2 : h' = h := by
      rcases all h' Q.bi.1 Q.bi.2 with e2 | e2 | e2 | e2
      · exfalso; rw [e2] at d2; linarith
      · exfalso; rw [e2] at d2; linarith
      · exact e2
      · exfalso; rw [e2] at d3
        rcases all g' Q.ai.1 Q.ai.2 with e3 | e3 | e3 | e3 <;> rw [e3] at d3 <;> linarith
    have e3 : g' = g := by
      rw [e2] at d3
      rcases all g' Q.ai.1 Q.ai.2 with e3 | e3 | e3 | e3
      · exfalso; rw [e3] at d3; linarith
      · exfalso; rw [e3] at d3; linarith
      · exfalso; rw [e3] at d3; linarith
      · exact e3
    rw [e1, e2, e3] at Q; exact Q
  · exfalso
    have d2 := Q.c2; have d3 := Q.c3
    have eh : h' = k := by
      rcases all h' Q.bi.2 Q.bi.1 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at d2; linarith
    rw [eh] at d3
    rcases all g' Q.ai.2 Q.ai.1 with e1 | e1 | e1 | e1 <;> rw [e1] at d3 <;> linarith

namespace SixGoalComeBackLine

theorem swap (S : SixGoalComeBackLine col o p e f k z h g) : SixGoalComeBackLine col (-o) p f e g h z k := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  exact ⟨Pair.swap S.pair, S.gi.symm, S.hi.symm, S.zi.symm, S.ki.symm, fun j h h' => by have := S.all j h' h; clear * - this; tauto, by linarith, by linarith, by linarith, S.gr.swap S.pair, S.kr.swap S.pair⟩

variable (S : SixGoalComeBackLine col o p e f k z h g)
include S

theorem base (out : ¬ InDisc (p e) (p f) (p z)) : SixGoalInsideBase o p e f z g h k := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  exact ⟨S.pair, S.zi, S.gi, S.hi, S.ki, fun j h h' => by have := S.all j h h'; clear * - this; tauto, out, (sixGoalComeBack_ne (c2.trans c3)).symm, (sixGoalComeBack_ne c2).symm, sixGoalComeBack_ne c1,
    (sixGoalComeBack_ne c3).symm, (sixGoalComeBack_ne (c1.trans (c2.trans c3))).symm, (sixGoalComeBack_ne (c1.trans c2)).symm⟩

theorem least (je : j ≠ e) (jf : j ≠ f) : o * p k 0 ≤ o * p j 0 := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rcases S.all j je jf with e1 | e1 | e1 | e1 <;> rw [e1] <;> linarith

theorem kz (hp : Function.Injective p) : SeesOpaque p k z := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hn
  obtain ⟨l, le, lf, -, -, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low k S.ki.1 S.ki.2) hn
  obtain ⟨x1, x2⟩ := sixGoalCircle_betweenCol B c1
  rcases S.all l le lf with e1 | e1 | e1 | e1 <;> rw [e1] at x1 x2 <;> linarith

theorem zh (hp : Function.Injective p) : SeesOpaque p z h := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hn
  obtain ⟨l, le, lf, -, -, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low z S.zi.1 S.zi.2) hn
  obtain ⟨x1, x2⟩ := sixGoalCircle_betweenCol B c2
  rcases S.all l le lf with e1 | e1 | e1 | e1 <;> rw [e1] at x1 x2 <;> linarith

/-- The outer robot sees the end of its side. -/
theorem kf (hp : Function.Injective p) : SeesOpaque p k f := by
  by_contra hn
  obtain ⟨l, le, lf, -, -, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low k S.ki.1 S.ki.2) hn
  have := (sixGoalCircle_betweenCol (o := -o) B (by linarith [(S.pair.strict S.ki.1 S.ki.2).1])).1
  linarith [S.least le lf]

theorem apart : SixGoalReturnsApart p e f := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  intro i j ie jf' je jf ij hc
  have hc' : o * p i 0 = o * p j 0 := by rw [hc]
  rcases S.all i ie jf' with e1 | e1 | e1 | e1 <;> rcases S.all j je jf with e2 | e2 | e2 | e2 <;> rw [e1, e2] at hc' <;>
    first
    | exact ij (e1.trans e2.symm)
    | linarith

/-- **An outer robot that moves goes to an irrational place of the circle**, for every choice, while somebody is strictly inside. -/
theorem kLand (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p k = p k ∨ ((SeesOpaque p k e ∧ SeesOpaque p k f ∧ FiveQuietMove p e f k (step5 χ n m col τ s p k)) ∧
      OnCirc (p e) (p f) (step5 χ n m col τ s p k) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p k)) := by
  by_cases hm : step5 χ n m col τ s p k = p k
  · exact Or.inl hm
  obtain ⟨se, sf, M⟩ := (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs S.ki.1 S.ki.2 (Or.inr (S.kf hp)) hv).resolve_left hm
  have C : OnCirc (p e) (p f) (step5 χ n m col τ s p k) := by
    rcases M.kind with ⟨-, -, C | ⟨R, -⟩⟩ | ⟨C0, -, K2, K3⟩
    · exact C
    · exfalso
      obtain ⟨a, b, ai, bi, -, -, -, -, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.ki.1 S.ki.2 R
      have h1 := S.least ai.1 ai.2
      have h2 := S.least bi.1 bi.2
      rcases S.pair.ho with ho | ho <;> rw [ho] at h1 h2 <;> linarith
    · rcases S.kr with P0 | nr
      · obtain ⟨w, hw, wk, sw⟩ := sixGoalReturns_seesLoose hp S.pair (le_of_eq C0) hv fun h => hv.2.2 (by rw [h]; exact C0)
        exact ((sixGoalComeBack_stayCirc hχ hp S.pair hs P0 S.ki.1 S.ki.2 se sf C0 hw.1.1 hw.1.2 wk sw hw.2.2).resolve_left hm).1
      · obtain ⟨u, uk, su, ou, -⟩ := K3.resolve_left fun r => nr ⟨C0, r⟩
        obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
        exact K2.resolve_right fun h => ou (h u uk su (fun h => ou (by rw [h]; exact le_of_eq ce)) fun h => ou (by rw [h]; exact le_of_eq cf))
  exact Or.inr ⟨⟨se, sf, M⟩, C, M.rat C⟩

theorem firm (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackFirm col q e f k := by
  unfold SixGoalComeBackFirm
  rw [ee, ef, es]
  rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | r
  · rw [r]; exact S.kr
  · exact Or.inr fun h => r.2.2 h.2

/-- **The shape of a move of `z` outside the disc** has the order of the columns. -/
theorem shape (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (out : ¬ InDisc (p e) (p f) (p z)) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) := 
  sixGoalComeBack_shape_of (S.base out) S.c1 S.c2 S.c3 S.all hχ hp hs hm

end SixGoalComeBackLine

/-- **Row**: Line, and an outer robot that is strictly inside does not hide the end of its side from its neighbour. -/
structure SixGoalComeBackRow (col : Fin n → Fin m) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop extends SixGoalComeBackLine col o p e f k z h g where
  ka : SixGoalReturnsLoose p e f k → turn (p f) (p k) (p z) ≠ 0
  ga : SixGoalReturnsLoose p e f g → turn (p e) (p g) (p h) ≠ 0

namespace SixGoalComeBackRow

theorem swap (S : SixGoalComeBackRow col o p e f k z h g) : SixGoalComeBackRow col (-o) p f e g h z k :=
  ⟨S.toSixGoalComeBackLine.swap, fun h => S.ga (sixGoalComeBack_looseSwap (Pair.swap S.pair) h), fun h => S.ka (sixGoalComeBack_looseSwap (Pair.swap S.pair) h)⟩

variable (S : SixGoalComeBackRow col o p e f k z h g)
include S

/-- **Nobody in the disc is blind.** -/
theorem seesEnd (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) : SeesOpaque p j e ∨ SeesOpaque p j f := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  obtain ⟨a, b, ha, hb, -, -, -, -, -, B, B'⟩ := sixGoalReturns_blind hp S.pair je jf na nb D
  obtain ⟨x1, x2⟩ := S.pair.strict je jf
  have y1 := (sixGoalCircle_betweenCol B x2).1
  have y2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
  have t1 := fiveQuiet_between_turn B
  have t2 := fiveQuiet_between_turn B'
  rcases S.all j je jf with e1 | e1 | e1 | e1 <;> rw [e1] at y1 y2 t1 t2
  · linarith [S.least hb.1.1 hb.1.2]
  · have eb : b = k := by
      rcases S.all b hb.1.1 hb.1.2 with e2 | e2 | e2 | e2
      · exact e2
      all_goals exfalso; rw [e2] at y2; linarith
    rw [eb] at t2 hb
    exact S.ka hb (by unfold turn at t2 ⊢; linarith)
  · have ea : a = g := by
      rcases S.all a ha.1.1 ha.1.2 with e2 | e2 | e2 | e2
      · exfalso; rw [e2] at y1; linarith
      · exfalso; rw [e2] at y1; linarith
      · exfalso; rw [e2] at y1; linarith
      · exact e2
    rw [ea] at t1 ha
    exact S.ga ha (by unfold turn at t1 ⊢; linarith)
  · linarith [S.swap.least ha.1.2 ha.1.1]

/-- The moves of `z`. -/
theorem zMove (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p z = p z ∨ (SeesOpaque p z e ∧ SeesOpaque p z f ∧ FiveQuietMove p e f z (step5 χ n m col τ s p z)) ∨
      (¬ InDisc (p e) (p f) (p z) ∧ SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) := by
  by_cases D : InDisc (p e) (p f) (p z)
  · exact (sixGoalReturns_quiet hχ hp S.pair hs S.zi.1 S.zi.2 (S.seesEnd hp S.zi.1 S.zi.2 D) hv).imp id Or.inl
  · by_cases hm : step5 χ n m col τ s p z = p z
    · exact Or.inl hm
    · exact Or.inr (Or.inr ⟨D, S.shape hχ hp hs D hm⟩)

theorem near2 (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    SixGoalInsideNear p k (step5 χ n m col τ s p k) ∧ SixGoalInsideNear p z (step5 χ n m col τ s p z) := by
  refine ⟨(S.kLand hχ hp hs hv).imp id fun h => h.1.2.2.short, ?_⟩
  rcases S.zMove (col := col) (τ := τ) hχ hp hs hv with r | ⟨-, -, M⟩ | ⟨-, Q⟩
  exacts [Or.inl r, Or.inr M.short, Or.inr Q.go.short]

theorem kaNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f)
    (L : SixGoalReturnsLoose q e f k) : turn (q f) (q k) (q z) ≠ 0 := by
  obtain ⟨-, L1, L2⟩ := L
  rw [ee, ef, es] at L1 L2
  rw [ef, es]
  rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | r
  swap
  · exact absurd r.2.1 L2
  rw [r] at L1 L2 ⊢
  have a := S.ka ⟨S.ki, L1, L2⟩
  rcases S.zMove (col := col) (τ := τ) hχ hp hs hv with r | ⟨-, sf, M⟩ | ⟨-, Q⟩
  · rw [r]; exact a
  · exact M.off f k S.zi.2.symm (sixGoalComeBack_ne S.c1) S.ki.2.symm sf (StageInside.sees_symm (S.kz hp))
  · exact absurd Q.tf a

/-- **Row stays**, for every choice, in a round in which the ends rest and somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackRow col o q e f k z h g := by
  have hv' := sixGoalComeBack_looseSwap S.pair hv
  have ho := S.pair.ho
  obtain ⟨Nk, Nz⟩ := S.near2 (col := col) (τ := τ) hχ hp hs hv
  obtain ⟨Ng, Nh⟩ := S.swap.near2 (col := col) (τ := τ) hχ hp hs hv'
  rw [← es] at Nk Nz Ng Nh
  exact ⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, sixGoalInside_order ho Nk Nz S.c1, sixGoalInside_order ho Nz Nh S.c2, sixGoalInside_order ho Nh Ng S.c3, S.firm hχ hp hs hv es ee ef,
    (S.swap.firm hχ hp hs hv' es ef ee).swap (Pair.swap H)⟩, S.kaNext hχ hp hs hv es ee ef, fun L => S.swap.kaNext hχ hp hs hv' es ef ee (sixGoalComeBack_looseSwap H L)⟩

end SixGoalComeBackRow

/-- **Where `z` comes in**, for every choice: off the line through its old place and `k`, and lower than the level of `g` and `k`. -/
theorem SixGoalComeBackLine.offOwn (S : SixGoalComeBackLine col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) : turn (p z) (p k) (step5 χ n m col τ s p z) ≠ 0 ∧ step5 χ n m col τ s p z 1 < p g 1 := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
  have Q := S.shape hχ hp hs out hm
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into
  have sk := StageInside.sees_symm (S.kz hp)
  have lo := S.pair.low z S.zi.1 S.zi.2
  have lev := S.pair.lev
  obtain ⟨x1, x2⟩ := S.pair.strict S.zi.1 S.zi.2
  have nh : ¬ OnCirc (p k) (p g) (p h) := by
    obtain ⟨t, t0, -, a0, a1⟩ := sixGoalCircle_betweenOf (p := p) (o := -o) (i := z) (l := k) (j := f) (by have := Q.tf; unfold turn at this ⊢; linarith) (by linarith) (by linarith [(S.pair.strict S.ki.1 S.ki.2).1])
    obtain ⟨t', t0', -, b0, b1⟩ := sixGoalCircle_betweenOf (p := p) (o := o) (i := z) (l := h) (j := e) (by have := Q.te; unfold turn at this ⊢; linarith) (by linarith) (S.pair.strict S.hi.1 S.hi.2).2
    exact sixGoalInside_loose lev (by rw [lev]; exact lo) (by rw [mul_comm]; exact sixGoalInside_opp S.pair S.zi.1 S.zi.2) t0 a0 a1 t0' b0 b1 Q.lev.symm (by rw [← Q.lev]; exact Q.hl)
      (fun h => out ((fiveQuiet_disc_swap lev).1 h)) ((fiveEndlessRun_circ_swap Q.lev).1 C)
  have nh' : ¬ OnCirc (p g) (p k) (p h) := fun h => nh ((fiveEndlessRun_circ_swap Q.lev).1 h)
  obtain ⟨na, nb⟩ := Q.toSixGoalInsideBase.blind hχ hp hs hm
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
  have low : p z 1 < p g 1 := Q.zl.trans Q.hl
  have hz := (sixGoalComeBack_ne c2).symm
  have hk := (sixGoalComeBack_ne (c1.trans c2)).symm
  have hg := sixGoalComeBack_ne c3
  have so : s z = o ∨ s z = -o := by rcases hs z with h | h <;> rcases S.pair.ho with h' | h' <;> rw [h, h'] <;> norm_num
  rcases so with e1 | e1
  · have W := (sixGoalComeBack_offOwn hχ hp hs ⟨Q.cz, sk⟩ ⟨Q.az, Q.sg⟩ (by rw [e1]; exact c1) (by rw [e1]; linarith) Q.lev.symm (fun v h1 h2 => by rw [e1]; exact lk v h1 h2)
        (fun v h1 h2 => by rw [e1]; exact lg v h1 h2) (by rw [← Q.lev]; exact low) (fun v h1 h2 h3 h4 => by rw [← Q.lev]; exact top v h1 h2 h4 h3) ((fiveEndlessRun_circ_swap Q.lev).1 C) hz (S.zh hp) hk hg nh hm)
    exact ⟨W.1.1, by rw [Q.lev]; exact W.2⟩
  · have W := (sixGoalComeBack_offOwn hχ hp hs ⟨Q.az, Q.sg⟩ ⟨Q.cz, sk⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) Q.lev (fun v h1 h2 => by rw [e1]; exact (lg v h1 h2).imp (fun h => by linarith) id)
        (fun v h1 h2 => by rw [e1]; exact (lk v h1 h2).imp (fun h => by linarith) id) low top C hz (S.zh hp) hg hk nh' hm)
    exact ⟨W.1.2, W.2⟩

/-- **After a way in the state is Row**, for every choice: `z` comes into the disc over `g`, `k`, somebody is strictly inside before the round, and the ends rest. -/
theorem SixGoalComeBackLine.wayIn (S : SixGoalComeBackLine col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v)
    (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (q z)) : SixGoalComeBackRow col o q e f k z h g := by
  have hv' := sixGoalComeBack_looseSwap S.pair hv
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rw [es] at into
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
  have Q := S.shape hχ hp hs out hm
  obtain ⟨o1, o2, o3⟩ := sixGoalReturns_order Q hχ hp hs es
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into
  have sk := StageInside.sees_symm (S.kz hp)
  refine ⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, o1, o2, o3, S.firm hχ hp hs hv es ee ef, (S.swap.firm hχ hp hs hv' es ef ee).swap (Pair.swap H)⟩, fun L => ?_, fun L => ?_⟩
  · have L2 := L.2.2
    rw [ee, ef, es] at L2
    rw [ef, es]
    rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | r
    swap
    · exact absurd r.2.1 L2
    rw [r]
    have W := (S.offOwn hχ hp hs out into).1
    intro h0
    have := (sixGoalInside_line2 Q.tf h0 (sixGoalInside_col (S.pair.strict S.ki.1 S.ki.2).1)).2
    exact W (by unfold turn at this ⊢; linarith)
  · have L2 := L.2.2
    rw [ee, ef, es] at L2
    rw [ee, es]
    rcases S.swap.kLand (col := col) (τ := τ) hχ hp hs hv' with r | r
    swap
    · exact absurd ((fiveEndlessRun_circ_swap S.pair.lev).1 r.2.1) L2
    rw [r]
    have he := sixGoalReturns_he Q hp
    rcases sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs S.hi.1 S.hi.2 (Or.inl he) hv with r | ⟨-, -, M⟩
    · rw [r]
      intro h0
      have te := Q.te
      have h1 : turn (p e) (p h) (p g) = 0 := by unfold turn at h0 ⊢; linarith
      have ec : p e 0 ≠ p h 0 := (sixGoalInside_col (S.pair.strict S.hi.1 S.hi.2).2).symm
      have h2 := (sixGoalInside_line2 te h1 ec).2
      exact sixGoalCircle_hides (sixGoalComeBack_ne c2).symm (sixGoalComeBack_ne c3) (sixGoalCircle_betweenOf (p := p) (o := o) (by unfold turn at h2 ⊢; linarith) c2 c3) Q.sg
    · exact M.off e g S.hi.1.symm (sixGoalComeBack_ne c3).symm S.gi.1.symm he (StageInside.sees_symm (S.swap.kz hp))

/-! ## After a way out -/

/-- **Done**: Row, `z` is outside; and `k` does not hide `f` from it, or `g` and `k` are not level, `k` is in the disc and `h` or `g` is outside. -/
def SixGoalComeBackDone (col : Fin n → Fin m) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop :=
  SixGoalComeBackRow col o p e f k z h g ∧ ¬ InDisc (p e) (p f) (p z) ∧
    (turn (p f) (p k) (p z) ≠ 0 ∨ (p g 1 ≠ p k 1 ∧ InDisc (p e) (p f) (p k) ∧ (¬ InDisc (p e) (p f) (p h) ∨ ¬ InDisc (p e) (p f) (p g))))

/-- **Done stays, and `z` rests**, for every choice, in a round in which the ends rest and somebody is strictly inside. -/
theorem SixGoalComeBackDone.next (D : SixGoalComeBackDone col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v)
    (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) : SixGoalComeBackDone col o q e f k z h g ∧ q z = p z := by
  obtain ⟨S, out, K⟩ := D
  have hv' := sixGoalComeBack_looseSwap S.pair hv
  have Z : q z = p z := by
    rw [es]
    by_contra hm
    have Q := S.shape hχ hp hs out hm
    rcases K with K | ⟨K, -⟩
    · exact K Q.tf
    · exact K Q.lev
  refine ⟨⟨S.next hχ hp hs hv es H ee ef, by rw [ee, ef, Z]; exact out, ?_⟩, Z⟩
  rw [ee, ef, Z]
  rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | ⟨⟨-, sf, M⟩, -⟩
  swap
  · left
    rw [es]
    have := M.off f z S.ki.2.symm (sixGoalComeBack_ne S.c1).symm S.zi.2.symm sf (S.kz hp)
    intro h0; exact this (by unfold turn at h0 ⊢; linarith)
  rw [← es] at r
  rw [r]
  refine K.imp id fun ⟨lv, Dk, ou⟩ => ?_
  have gm : q g = p g ∨ (SeesOpaque p g e ∧ SeesOpaque p g f ∧ FiveQuietMove p e f g (q g)) := by
    rw [es]; exact sixGoalReturns_quiet hχ hp S.pair hs S.gi.1 S.gi.2 (Or.inl (S.swap.kf hp)) hv
  rcases ou with oh | og
  · have R : q h = p h := by
      rw [es]
      by_contra hm
      exact lv (S.swap.shape hχ hp hs (fun h => oh ((fiveQuiet_disc_swap S.pair.lev).1 h)) hm).lev.symm
    refine ⟨?_, Dk, Or.inl (by rw [R]; exact oh)⟩
    rcases gm with r | ⟨-, -, M⟩
    · rw [r]; exact lv
    · by_cases sg : SeesOpaque p g k
      · exact (M.lev k (sixGoalComeBack_ne (S.c1.trans (S.c2.trans S.c3))) sg).symm
      · exfalso
        obtain ⟨l, le, lf, lg, lk, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low g S.gi.1 S.gi.2) sg
        have L := sixGoalReturns_between hp S.pair M.disc Dk (sixGoalComeBack_ne (S.c1.trans (S.c2.trans S.c3))).symm B
        rcases S.all l le lf with e1 | e1 | e1 | e1
        · exact lk e1
        · exact out (e1 ▸ L.2.1)
        · exact oh (e1 ▸ L.2.1)
        · exact lg e1
  · have R : q g = p g := gm.resolve_right fun h => og h.2.2.disc
    exact ⟨by rw [R]; exact lv, Dk, Or.inr (by rw [R]; exact og)⟩

/-- **The way out**, for every choice: if `z` leaves the disc and somebody is strictly inside after the round, the state is Done; or `k` comes in this round to an irrational place of the circle and was not on one before. -/
theorem SixGoalComeBackRow.exit (S : SixGoalComeBackRow col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) (H : Pair o q e f)
    (ee : q e = p e) (ef : q f = p f) (D : InDisc (p e) (p f) (p z)) (out : ¬ InDisc (p e) (p f) (q z)) (hv : SixGoalReturnsLoose q e f v) :
    SixGoalComeBackDone col o q e f k z h g ∨ (¬ SixGoalCircleIrr p e f k ∧ SixGoalCircleIrr q e f k) := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have out0 := out
  rw [es] at out
  obtain ⟨⟨-, sf⟩, L, -, R⟩ := sixGoalReturns_exitSees hχ hp S.pair hs S.zi.1 S.zi.2 (S.seesEnd hp S.zi.1 S.zi.2 D) D out
  have L' := sixGoalComeBack_looseSwap S.pair L
  have S' := S.next hχ hp hs L es H ee ef
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h]; exact D)
  obtain ⟨-, -, M⟩ := (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs S.zi.1 S.zi.2 (Or.inr sf) L).resolve_left hm
  rcases S.kLand (col := col) (τ := τ) hχ hp hs L with r | ⟨⟨se, sf', N⟩, C, nR⟩
  · refine Or.inl ⟨S', by rw [ee, ef]; exact out0, Or.inl ?_⟩
    rw [ef, es, r]
    exact M.off f k S.zi.2.symm (sixGoalComeBack_ne c1) S.ki.2.symm sf (StageInside.sees_symm (S.kz hp))
  have I' : SixGoalCircleIrr q e f k := by unfold SixGoalCircleIrr; rw [ee, ef, es]; exact ⟨C, nR⟩
  by_cases I : SixGoalCircleIrr p e f k
  swap
  · exact Or.inr ⟨I, I'⟩
  refine Or.inl ⟨S', by rw [ee, ef]; exact out0, Or.inr ?_⟩
  -- `k` hides a robot outside from `f`
  obtain ⟨-, -, -, K3⟩ := N.kind.resolve_left fun h => h.1 I.1
  obtain ⟨u, uk, su, ou, tu⟩ := K3.resolve_left I.2
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have ue : u ≠ e := fun h => ou (by rw [h]; exact le_of_eq ce)
  have uf : u ≠ f := fun h => ou (by rw [h]; exact le_of_eq cf)
  have uz : u ≠ z := fun h => ou (by rw [h]; exact D)
  have ku : o * p k 0 < o * p u 0 := by
    rcases S.all u ue uf with e1 | e1 | e1 | e1
    · exact absurd e1 uk
    all_goals rw [e1]; linarith
  have tk : turn (p f) (p k) (p u) = 0 := by
    rcases tu with tu | tu
    · exact absurd se (sixGoalCircle_hides uk ue (sixGoalCircle_betweenOf (p := p) (o := o) (by unfold turn at tu ⊢; linarith) ku (S.pair.strict ue uf).2))
    · unfold turn at tu ⊢; linarith
  have klow := S.pair.low k S.ki.1 S.ki.2
  have kfc := (S.pair.strict S.ki.1 S.ki.2).1
  have lev := S.pair.lev
  have ul : p u 1 < p k 1 := by
    obtain ⟨t, t0, t1, a0, a1⟩ := sixGoalCircle_betweenOf (p := p) (o := -o) (i := u) (l := k) (j := f) (by unfold turn at tk ⊢; linarith) (by linarith) (by linarith)
    have ulow := S.pair.low u ue uf
    rw [lev] at a1
    nlinarith
  -- the reason of `z`
  have lv : p k 1 = p z 1 ∧ (p h 1 = p z 1 ∨ p g 1 = p z 1) := by
    obtain ⟨a, b, ai, bi, -, -, a1, b1, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.zi.1 S.zi.2 R
    have left : ∀ i, i ≠ e → i ≠ f → o * p i 0 < o * p z 0 → i = k := fun i h1 h2 h3 => by
      rcases S.all i h1 h2 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at h3; linarith
    have right : ∀ i, i ≠ e → i ≠ f → o * p z 0 < o * p i 0 → i = h ∨ i = g := fun i h1 h2 h3 => by
      rcases S.all i h1 h2 with e1 | e1 | e1 | e1
      · exfalso; rw [e1] at h3; linarith
      · exfalso; rw [e1] at h3; linarith
      · exact Or.inl e1
      · exact Or.inr e1
    rcases S.pair.ho with ho | ho
    · rw [← left a ai.1 ai.2 (by rw [ho]; linarith)]
      refine ⟨a1, ?_⟩
      rcases right b bi.1 bi.2 (by rw [ho]; linarith) with e1 | e1 <;> rw [← e1]
      exacts [Or.inl b1, Or.inr b1]
    · rw [← left b bi.1 bi.2 (by rw [ho]; linarith)]
      refine ⟨b1, ?_⟩
      rcases right a ai.1 ai.2 (by rw [ho]; linarith) with e1 | e1 <;> rw [← e1]
      exacts [Or.inl a1, Or.inr a1]
  obtain ⟨kl, rl⟩ := lv
  have Dk : InDisc (q e) (q f) (q k) := le_of_eq I'.1
  have offz := N.lev z (sixGoalComeBack_ne c1).symm (S.kz hp)
  rw [← es] at offz
  rcases S.all u ue uf with e1 | e1 | e1 | e1
  · exact absurd e1 uk
  · exact absurd e1 uz
  · rw [e1] at ul ou tk
    have gl : p g 1 = p z 1 := rl.resolve_left fun h => by linarith
    have Rh : q h = p h := by
      rw [es]
      by_contra hh
      have Q := S.swap.shape hχ hp hs (fun h => ou ((fiveQuiet_disc_swap S.pair.lev).1 h)) hh
      have te := Q.te
      have h1 : turn (p f) (p h) (p k) = 0 := by unfold turn at tk ⊢; linarith
      have h2 : turn (p f) (p h) (p z) = 0 := by unfold turn at te ⊢; linarith
      have h3 := (sixGoalInside_line2 h1 h2 (sixGoalInside_col (S.pair.strict S.hi.1 S.hi.2).1)).1
      unfold turn at h3
      rw [← kl] at h3
      have h4 : (p k 1 - p f 1) * (p k 0 - p z 0) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rw [lev] at h5; linarith
      · exact sixGoalInside_col c1 (by linarith)
    have oh : ¬ InDisc (q e) (q f) (q h) := by rw [ee, ef, Rh]; exact ou
    refine ⟨?_, Dk, Or.inl oh⟩
    rcases S.swap.kLand (col := col) (τ := τ) hχ hp hs L' with r | ⟨-, C', -⟩
    · rw [es, r, ← es, gl]; exact offz
    · exfalso
      rcases S.all v hv.1.1 hv.1.2 with e2 | e2 | e2 | e2
      · exact hv.2.2 (e2 ▸ I'.1)
      · exact out0 (by have := hv.2.1; rw [e2, ee, ef] at this; exact this)
      · exact oh (e2 ▸ hv.2.1)
      · refine hv.2.2 ?_
        rw [e2, ee, ef, es]; exact (fiveEndlessRun_circ_swap lev).1 C'
  · rw [e1] at ul ou su
    have Rg : q g = p g := by
      rw [es]
      exact (sixGoalReturns_quiet hχ hp S.pair hs S.gi.1 S.gi.2 (Or.inl (S.swap.kf hp)) L).resolve_right fun h => ou h.2.2.disc
    refine ⟨?_, Dk, Or.inr (by rw [ee, ef, Rg]; exact ou)⟩
    rw [Rg, es]
    exact N.lev g (sixGoalComeBack_ne (c1.trans (c2.trans c3))).symm su

end Row

/-! ## At most two ways in -/

section TwoIns

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b e f g h j k z : Fin n} {t t' u v T : ℕ}

theorem sixGoalComeBack_rowRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackRow col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (uT : u ≤ T) :
    SixGoalComeBackRow col o (c T) e f k z h g ∧ (SixGoalCircleIrr (c u) e f k → SixGoalCircleIrr (c T) e f k) := by
  induction T, uT using Nat.le_induction with
  | base => exact ⟨S, id⟩
  | succ T h1 ih =>
    obtain ⟨S', I⟩ := ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) fun r a1 a2 => ins r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨v, hv⟩ := ins T h1 (by omega)
    obtain ⟨ee, ef⟩ := rest T h1 (by omega)
    refine ⟨S'.next hχ (hr.inj T) hs hv es (pr (T + 1) (by omega) le_rfl) ee ef, fun h => ?_⟩
    have I' := I h
    unfold SixGoalCircleIrr
    rw [ee, ef, es]
    rcases S'.kLand hχ (hr.inj T) hs hv with r | r
    · rw [r]; exact I'
    · exact r.2

theorem sixGoalComeBack_doneRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackDone col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (uT : u ≤ T) :
    SixGoalComeBackDone col o (c T) e f k z h g := by
  induction T, uT using Nat.le_induction with
  | base => exact S
  | succ T h1 ih =>
    have S' := ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) fun r a1 a2 => ins r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨v, hv⟩ := ins T h1 (by omega)
    obtain ⟨ee, ef⟩ := rest T h1 (by omega)
    exact (S'.next hχ (hr.inj T) hs hv es (pr (T + 1) (by omega) le_rfl) ee ef).1

/-- Between a time inside and a later time outside there is a way out. -/
theorem sixGoalComeBack_wayOut {A : ℕ → Prop} (hu : A u) (hT : ¬ A T) (uT : u ≤ T) : ∃ t, u ≤ t ∧ t < T ∧ A t ∧ ¬ A (t + 1) := by
  induction T, uT using Nat.le_induction with
  | base => exact absurd hu hT
  | succ T h1 ih =>
    by_cases h : A T
    · exact ⟨T, h1, by omega, h, hT⟩
    · obtain ⟨t, a1, a2, a3⟩ := ih h
      exact ⟨t, a1, by omega, a3⟩

/-- **Each return costs a move of the outer robot `k` onto an irrational place**, for every choice: from Row, if `z` leaves the disc in the round `t` and is in it again at the later time `t'`. -/
theorem sixGoalComeBack_return (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackRow col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (ut : u ≤ t) (tt : t < t') (tT : t' ≤ T)
    (D : InDisc (c t e) (c t f) (c t z)) (out : ¬ InDisc (c (t + 1) e) (c (t + 1) f) (c (t + 1) z)) (D' : InDisc (c t' e) (c t' f) (c t' z)) :
    ¬ SixGoalCircleIrr (c t) e f k ∧ SixGoalCircleIrr (c (t + 1)) e f k := by
  have h1 : t + 1 < t' := by
    rcases Nat.lt_or_ge (t + 1) t' with h | h
    · exact h
    · exact absurd (by rwa [show t' = t + 1 by omega] at D') out
  obtain ⟨S', -⟩ := sixGoalComeBack_rowRun (T := t) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) ut
  obtain ⟨s, hs, es⟩ := hr.step t
  obtain ⟨v, hv⟩ := ins (t + 1) (by omega) (by omega)
  obtain ⟨ee, ef⟩ := rest t ut (by omega)
  refine (S'.exit hχ (hr.inj t) hs es (pr (t + 1) (by omega) (by omega)) ee ef D (by rw [ee, ef] at out; exact out) hv).resolve_left fun h => ?_
  exact (sixGoalComeBack_doneRun (T := t') hχ hr h (fun r a1 a2 => pr r (by omega) (by omega)) (fun r a1 a2 => rest r (by omega) (by omega)) (fun r a1 a2 => ins r (by omega) (by omega)) (by omega)).2.1 D'

/-- **No two returns from Row**, for every choice: `z` is in the disc at the times `t1`, `t2`, `t3` and outside at times between them. -/
theorem sixGoalComeBack_noTwo {t1 t2 t3 w1 w2 : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackRow col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (h1 : u ≤ t1) (h2 : t1 ≤ w1) (h3 : w1 ≤ t2) (h4 : t2 ≤ w2) (h5 : w2 ≤ t3)
    (h6 : t3 ≤ T) (D1 : InDisc (c t1 e) (c t1 f) (c t1 z)) (O1 : ¬ InDisc (c w1 e) (c w1 f) (c w1 z)) (D2 : InDisc (c t2 e) (c t2 f) (c t2 z)) (O2 : ¬ InDisc (c w2 e) (c w2 f) (c w2 z))
    (D3 : InDisc (c t3 e) (c t3 f) (c t3 z)) : False := by
  obtain ⟨x, x1, x2, x3, x4⟩ := sixGoalComeBack_wayOut (A := fun r => InDisc (c r e) (c r f) (c r z)) D1 O1 h2
  obtain ⟨y, y1, y2, y3, y4⟩ := sixGoalComeBack_wayOut (A := fun r => InDisc (c r e) (c r f) (c r z)) D2 O2 h4
  obtain ⟨-, I⟩ := sixGoalComeBack_return (t := x) (t' := t2) hχ hr S pr rest ins (by omega) (by omega) (by omega) x3 x4 D2
  obtain ⟨N, -⟩ := sixGoalComeBack_return (t := y) (t' := t3) hχ hr S pr rest ins (by omega) (by omega) h6 y3 y4 D3
  obtain ⟨S', -⟩ := sixGoalComeBack_rowRun (T := x + 1) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) (by omega)
  exact N ((sixGoalComeBack_rowRun (T := y) hχ hr S' (fun r a1 a2 => pr r (by omega) (by omega)) (fun r a1 a2 => rest r (by omega) (by omega)) (fun r a1 a2 => ins r (by omega) (by omega)) (by omega)).2 I)

/-- The rounds of `u, ..., T - 1` in which `j` comes into the disc over `e`, `f`. -/
def sixGoalComeBackIns (c : ℕ → Config n) (e f j : Fin n) (u T : ℕ) : Finset ℕ := (Finset.Ico u T).filter fun r => ¬ InDisc (c r e) (c r f) (c r j) ∧ InDisc (c (r + 1) e) (c (r + 1) f) (c (r + 1) j)

/-- Three rounds of a set of more than two, in their order. -/
theorem sixGoalComeBack_three {A : Finset ℕ} (h : 2 < A.card) : ∃ x ∈ A, ∃ y ∈ A, ∃ w ∈ A, x < y ∧ y < w := by
  have h0 : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y, hy, hn⟩ : ∃ y ∈ A, y ∉ ({A.min' h0, A.max' h0} : Finset ℕ) := by
    by_contra hn
    push Not at hn
    have := Finset.card_le_card (show A ⊆ {A.min' h0, A.max' h0} from hn)
    have := Finset.card_le_two (a := A.min' h0) (b := A.max' h0)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨_, A.min'_mem h0, y, hy, _, A.max'_mem h0, lt_of_le_of_ne (A.min'_le y hy) (Ne.symm hn.1), lt_of_le_of_ne (A.le_max' y hy) hn.2⟩

/-- The window: up to `T` the ends rest and are a `Pair`. -/
theorem sixGoalComeBack_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) :
    (∀ r, u ≤ r → r ≤ T → Pair (-1) (c r) a b) ∧ ∀ r, u ≤ r → r < T → c (r + 1) a = c r a ∧ c (r + 1) b = c r b :=
  ⟨fun r a1 a2 => sixGoalUnseen_pairs (T := T + 1) hχ hr H (fun r a1 a2 => rest r a1 (by omega)) r a1 (by omega), fun r a1 a2 =>
    ⟨(rest (r + 1) (by omega) (by omega)).1.trans (rest r a1 (by omega)).1.symm, (rest (r + 1) (by omega) (by omega)).2.trans (rest r a1 (by omega)).2.symm⟩⟩

/-- **At most two ways in, from any start**, for every choice: four robots between the ends; from `u` to `T` the ends rest, and in every round before `T` somebody is strictly inside the disc, whoever is blind.  The ends have different
colours, or all robots have one colour.  Then a robot between the ends comes into the disc at most twice. -/
theorem sixGoalComeBack_twoIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) :
    (sixGoalComeBackIns c a b j u T).card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, w, hw, xy, yw⟩ := sixGoalComeBack_three (not_le.1 hc)
  obtain ⟨x0, x1, x2⟩ := Finset.mem_filter.1 hx
  obtain ⟨y0, y1, y2⟩ := Finset.mem_filter.1 hy
  obtain ⟨w0, w1, w2⟩ := Finset.mem_filter.1 hw
  have x0 := Finset.mem_Ico.1 x0
  have w0 := Finset.mem_Ico.1 w0
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  obtain ⟨s, hs, es⟩ := hr.step x
  obtain ⟨v, hv⟩ := ins x x0.1 x0.2
  obtain ⟨ee, ef⟩ := still x x0.1 x0.2
  have into := x2
  rw [ee, ef] at into
  have hm : step5 χ n m col (σ x) s (c x) j ≠ c x j := fun h => x1 (by rw [es, h] at into; exact into)
  obtain ⟨g', h', k', B⟩ := sixGoalInside_base four hj (pr x x0.1 x0.2.le) x1
  rcases sixGoalSecond_shape B hχ (hr.inj x) hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · have L : SixGoalComeBackLine col (-1) (c x) a b k j h g := ⟨Q.pair, Q.ci, Q.zi, Q.bi, Q.ai, fun i h1 h2 => by have := Q.all i h1 h2; clear * - this; tauto, Q.c1, Q.c2, Q.c3, Or.inl P0, Or.inl P0⟩
    have S := L.wayIn hχ (hr.inj x) hs hv es (pr (x + 1) (by omega) (by omega)) ee ef x1 into
    exact sixGoalComeBack_noTwo (T := T) (t1 := x + 1) (w1 := y) (t2 := y + 1) (w2 := w) (t3 := w + 1) hχ hr S (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => still r (by omega) a2) (fun r a1 a2 => ins r (by omega) a2)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) x2 y1 y2 w1 w2
  · have sw : ∀ r, u ≤ r → r ≤ T → ∀ X, InDisc (c r a) (c r b) X ↔ InDisc (c r b) (c r a) X := fun r a1 a2 X => fiveQuiet_disc_swap (pr r a1 a2).lev.symm
    have L : SixGoalComeBackLine col (- -1) (c x) b a k j h g := ⟨Q.pair, Q.ci, Q.zi, Q.bi, Q.ai, fun i h1 h2 => by have := Q.all i h1 h2; clear * - this; tauto, Q.c1, Q.c2, Q.c3, Or.inl P0.swap, Or.inl P0.swap⟩
    have S := L.wayIn hχ (hr.inj x) hs (sixGoalComeBack_looseSwap (pr x x0.1 x0.2.le) hv) es (Pair.swap (pr (x + 1) (by omega) (by omega))) ef ee (fun h => x1 ((sw x x0.1 x0.2.le _).2 h))
      ((fiveQuiet_disc_swap (pr x x0.1 x0.2.le).lev.symm).1 into)
    exact sixGoalComeBack_noTwo (T := T) (t1 := x + 1) (w1 := y) (t2 := y + 1) (w2 := w) (t3 := w + 1) hχ hr S (fun r a1 a2 => Pair.swap (pr r (by omega) a2)) (fun r a1 a2 => (still r (by omega) a2).symm)
      (fun r a1 a2 => by obtain ⟨v, hv⟩ := ins r (by omega) a2; exact ⟨v, sixGoalComeBack_looseSwap (pr r (by omega) a2.le) hv⟩)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) ((sw _ (by omega) (by omega) _).1 x2) (fun h => y1 ((sw _ (by omega) (by omega) _).2 h)) ((sw _ (by omega) (by omega) _).1 y2)
      (fun h => w1 ((sw _ (by omega) (by omega) _).2 h)) ((sw _ (by omega) (by omega) _).1 w2)

/-- An outer robot does not come in. -/
theorem sixGoalComeBack_outerIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackRow col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (ut : u ≤ t) (tT : t < T)
    (out : ¬ InDisc (c t e) (c t f) (c t k)) (D : InDisc (c (t + 1) e) (c (t + 1) f) (c (t + 1) k)) : False := by
  obtain ⟨S', -⟩ := sixGoalComeBack_rowRun (T := t) hχ hr S (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) ut
  obtain ⟨s, hs, es⟩ := hr.step t
  obtain ⟨v, hv⟩ := ins t ut tT
  obtain ⟨ee, ef⟩ := rest t ut tT
  rw [ee, ef, es] at D
  rcases S'.kLand hχ (hr.inj t) hs hv with r | r
  · exact out (by rw [r] at D; exact D)
  · exact out r.1.2.2.disc

/-- **At most two ways in from Row**, for every choice and all colours: in the round `u` the state is Row; from `u` to `T` the ends rest and are a `Pair`, and in every round before `T` somebody is strictly inside. -/
theorem sixGoalComeBack_twoInsRow (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalComeBackRow col o (c u) e f k z h g) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) (je : j ≠ e) (jf : j ≠ f) :
    (sixGoalComeBackIns c e f j u T).card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, w, hw, xy, yw⟩ := sixGoalComeBack_three (not_le.1 hc)
  obtain ⟨x0, x1, x2⟩ := Finset.mem_filter.1 hx
  obtain ⟨y0, y1, y2⟩ := Finset.mem_filter.1 hy
  obtain ⟨w0, w1, w2⟩ := Finset.mem_filter.1 hw
  have x0 := Finset.mem_Ico.1 x0
  have w0 := Finset.mem_Ico.1 w0
  have sw : ∀ r, u ≤ r → r ≤ T → ∀ X, InDisc (c r e) (c r f) X ↔ InDisc (c r f) (c r e) X := fun r a1 a2 X => fiveQuiet_disc_swap (pr r a1 a2).lev.symm
  have pr' : ∀ r, u ≤ r → r ≤ T → Pair (-o) (c r) f e := fun r a1 a2 => Pair.swap (pr r a1 a2)
  have rest' : ∀ r, u ≤ r → r < T → c (r + 1) f = c r f ∧ c (r + 1) e = c r e := fun r a1 a2 => (rest r a1 a2).symm
  have ins' : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) f e v := fun r a1 a2 => by obtain ⟨v, hv⟩ := ins r a1 a2; exact ⟨v, sixGoalComeBack_looseSwap (pr r a1 a2.le) hv⟩
  rcases S.all j je jf with e1 | e1 | e1 | e1 <;> subst e1
  · exact sixGoalComeBack_outerIns hχ hr S pr rest ins x0.1 x0.2 x1 x2
  · exact sixGoalComeBack_noTwo (T := T) (t1 := x + 1) (w1 := y) (t2 := y + 1) (w2 := w) (t3 := w + 1) hχ hr S pr rest ins (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) x2 y1 y2 w1 w2
  · exact sixGoalComeBack_noTwo (T := T) (t1 := x + 1) (w1 := y) (t2 := y + 1) (w2 := w) (t3 := w + 1) hχ hr S.swap pr' rest' ins' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((sw _ (by omega) (by omega) _).1 x2) (fun h => y1 ((sw _ (by omega) (by omega) _).2 h)) ((sw _ (by omega) (by omega) _).1 y2)
      (fun h => w1 ((sw _ (by omega) (by omega) _).2 h)) ((sw _ (by omega) (by omega) _).1 w2)
  · exact sixGoalComeBack_outerIns hχ hr S.swap pr' rest' ins' x0.1 x0.2 (fun h => x1 ((sw _ x0.1 x0.2.le _).2 h)) ((sw _ (by omega) (by omega) _).1 x2)

/-! ## The moves outside in all -/

/-- The rounds of `u, ..., T - 1` in which `j` moves while it is outside the disc over `e`, `f`. -/
def sixGoalComeBackOut (c : ℕ → Config n) (e f j : Fin n) (u T : ℕ) : Finset ℕ := (sixGoalCircleSteps c j u T).filter fun r => ¬ InDisc (c r e) (c r f) (c r j)

theorem sixGoalComeBack_outAdd (_ : u ≤ t) (_ : t ≤ T) : (sixGoalComeBackOut c e f j u T).card ≤ (sixGoalComeBackOut c e f j u t).card + (sixGoalComeBackOut c e f j t T).card := by
  refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
  obtain ⟨r3, r4⟩ := Finset.mem_filter.1 r1
  have r5 := Finset.mem_Ico.1 r3
  rcases Nat.lt_or_ge r t with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r5.1, h⟩, r4⟩, r2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, r5.2⟩, r4⟩, r2⟩)

/-- **At most sixteen moves outside for each stay outside**, for every choice and every start: four robots between the ends, which rest from `u` to `T`. -/
theorem sixGoalComeBack_outByIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) :
    (sixGoalComeBackOut c a b j u T).card ≤ 16 * (sixGoalComeBackIns c a b j u T).card + 16 := by
  have few : ∀ v t, u ≤ v → v ≤ t → t ≤ T → (∀ r, v ≤ r → r < t → ¬ InDisc (c r a) (c r b) (c r j)) → (sixGoalComeBackOut c a b j v t).card ≤ 16 := fun v t h1 h2 h3 out => by
    have rv := rest v h1 (by omega)
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (sixGoalSecond_fewMoves hχ hr four hj ((sixGoalComeBack_window hχ hr H rest).1 v h1 (by omega))
      (fun r a1 a2 => ⟨(rest r (by omega) (by omega)).1.trans rv.1.symm, (rest r (by omega) (by omega)).2.trans rv.2.symm⟩) out)
  have mono : ∀ v t, v ≤ t → (sixGoalComeBackIns c a b j u v).card ≤ (sixGoalComeBackIns c a b j u t).card := fun v t h =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h))
  have key : ∀ t, u ≤ t → t ≤ T → (InDisc (c t a) (c t b) (c t j) ∧ (sixGoalComeBackOut c a b j u t).card ≤ 16 * (sixGoalComeBackIns c a b j u t).card) ∨
      ∃ v, u ≤ v ∧ v ≤ t ∧ (∀ r, v ≤ r → r ≤ t → ¬ InDisc (c r a) (c r b) (c r j)) ∧ (sixGoalComeBackOut c a b j u v).card ≤ 16 * (sixGoalComeBackIns c a b j u v).card := by
    intro t ut
    induction t, ut using Nat.le_induction with
    | base =>
      intro _
      have e0 : (sixGoalComeBackOut c a b j u u).card ≤ 16 * (sixGoalComeBackIns c a b j u u).card := by simp [sixGoalComeBackOut, sixGoalCircleSteps]
      by_cases h : InDisc (c u a) (c u b) (c u j)
      · exact Or.inl ⟨h, e0⟩
      · exact Or.inr ⟨u, le_rfl, le_rfl, fun r a1 a2 => by rw [le_antisymm a2 a1]; exact h, e0⟩
    | succ t ut ih =>
      intro tT
      have m1 := mono t (t + 1) (by omega)
      by_cases h : InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j)
      · left
        refine ⟨h, ?_⟩
        rcases ih (by omega) with ⟨D, h1⟩ | ⟨v, uv, vt, out, h1⟩
        · have h2 := sixGoalComeBack_outAdd (c := c) (e := a) (f := b) (j := j) ut (Nat.le_succ t)
          have h3 : (sixGoalComeBackOut c a b j t (t + 1)).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun r hr => ?_)
            obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
            have r3 := Finset.mem_Ico.1 (Finset.mem_filter.1 r1).1
            exact r2 (by rw [show r = t by omega]; exact D)
          have h2 : (sixGoalComeBackOut c a b j u (t + 1)).card ≤ (sixGoalComeBackOut c a b j u t).card + (sixGoalComeBackOut c a b j t (t + 1)).card := h2
          omega
        · have h2 := sixGoalComeBack_outAdd (c := c) (e := a) (f := b) (j := j) uv (show v ≤ t + 1 by omega)
          have h3 := few v (t + 1) uv (by omega) tT fun r a1 a2 => out r a1 (by omega)
          have h4 : (sixGoalComeBackIns c a b j u v).card < (sixGoalComeBackIns c a b j u (t + 1)).card := by
            refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)), fun hs => ?_⟩
            have := hs (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨ut, Nat.lt_succ_self t⟩, out t vt le_rfl, h⟩)
            have := (Finset.mem_Ico.1 (Finset.mem_filter.1 this).1).2
            omega
          omega
      · right
        rcases ih (by omega) with ⟨D, h1⟩ | ⟨v, uv, vt, out, h1⟩
        · refine ⟨t + 1, by omega, le_rfl, fun r a1 a2 => by rw [le_antisymm a2 a1]; exact h, ?_⟩
          have h2 : (sixGoalComeBackOut c a b j u (t + 1)).card ≤ (sixGoalComeBackOut c a b j u t).card + (sixGoalComeBackOut c a b j t (t + 1)).card := sixGoalComeBack_outAdd ut (Nat.le_succ t)
          have h3 : (sixGoalComeBackOut c a b j t (t + 1)).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun r hr => ?_)
            obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
            have r3 := Finset.mem_Ico.1 (Finset.mem_filter.1 r1).1
            exact r2 (by rw [show r = t by omega]; exact D)
          omega
        · exact ⟨v, uv, by omega, fun r a1 a2 => by
            rcases Nat.lt_or_ge t r with h' | h'
            · rw [show r = t + 1 by omega]; exact h
            · exact out r a1 h', h1⟩
  rcases key T uT le_rfl with ⟨-, h⟩ | ⟨v, uv, vT, out, h⟩
  · omega
  · have h2 := sixGoalComeBack_outAdd (c := c) (e := a) (f := b) (j := j) uv vT
    have h3 := few v T uv vT le_rfl fun r a1 a2 => out r a1 a2.le
    have h4 := mono v T vT
    omega

/-- **At most forty-eight moves of one robot outside the disc in all, from any start**, for every choice, with the hypotheses of `sixGoalComeBack_twoIns`. -/
theorem sixGoalComeBack_allOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) :
    (sixGoalComeBackOut c a b j u T).card ≤ 48 := by
  have h1 := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  have h2 := sixGoalComeBack_twoIns hχ hr four P0 H rest ins hj
  omega

/-- The same from Row, for all colours. -/
theorem sixGoalComeBack_allOutRow (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalComeBackRow col (-1) (c u) a b k z h g)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) :
    (sixGoalComeBackOut c a b j u T).card ≤ 48 := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr S.pair rest
  have h1 := sixGoalComeBack_outByIns hχ hr four S.pair rest hj uT
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have h2 := sixGoalComeBack_twoInsRow hχ hr S pr still ins ja jb
  omega

end TwoIns

/-! ## Rounds with nobody strictly inside -/

section None

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k v w z : Fin n}

/-- **A robot that sees one full semicircle**, for every choice: it rests or goes to a place of the circle; or the two ends have one colour and more than one colour is in sight. -/
theorem sixGoalComeBack_fullFrame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨
      OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) ∨
        ((∃ c, (q a, c) ∈ globalView col q i ∧ (q b, c) ∈ globalView col q i) ∧ 1 < (viewAt (q a) (q b) (q i) (globalView col q i)).k) := by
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
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC]
  unfold circleRule5By
  rw [ite_eq_left (Or.inl hL)]
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fiveQuiet_slide _ _ _ _
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
    refine Or.inr (Or.inl ?_)
    show OnCirc _ _ (slide _ _ _ _)
    rw [e]; exact h1
  | jump r =>
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    refine Or.inr (Or.inr ⟨sixGoalComeBack_sameEnds hm hl hab hL'.1.2.1, ?_⟩)
    by_contra hk
    rw [← chart_k] at hk
    unfold act3 at h
    rw [ite_eq_left (not_lt.1 hk)] at h
    exact absurd h (by simp)
  | go u =>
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
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      exact Or.inr (Or.inl h1)

/-- **With Plain nobody goes from the circle to the inside**, for every choice, whatever it sees: a robot on the circle that sees both ends rests or goes to a place of the circle. -/
theorem sixGoalComeBack_stayOn (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j)) : step5 χ n m col τ s p j = p j ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_cases hw : ∃ w, w ≠ e ∧ w ≠ f ∧ w ≠ j ∧ SeesOpaque p j w ∧ ¬ OnCirc (p e) (p f) (p w)
  · obtain ⟨w, we, wf, wj, sw, nw⟩ := hw
    exact (sixGoalComeBack_stayCirc hχ hp H hs P0 je jf se sf hC we wf wj sw nw).imp id And.left
  by_cases hj : step5 χ n m col τ s p j = p j
  · exact Or.inl hj
  right
  have hall : ∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → OnCirc (p e) (p f) (p w) := fun w h1 h2 h3 h4 => by
    by_contra h5; exact hw ⟨w, h1, h2, h3, h4, h5⟩
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨a, b, hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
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
  have M := (sixGoalComeBack_fullFrame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 ?_, low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2)
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2))).resolve_left (by
      rw [← hr]; intro h; refine hj ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  refine (cv _).1 (M.resolve_right ?_)
  rintro ⟨⟨c, c1, c2⟩, hk⟩
  rcases P0 with h | h
  · have h1 := (sixGoalComeBack_colour hq c1).symm.trans (sixGoalComeBack_colour hq c2)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] at h1
    · exact h h1.symm
    · exact h h1
  · exact absurd hk (not_lt.2 (sixGoalComeBack_oneColour h _ _ _))

/-- **A robot that is not strictly inside and sees the outside robot `z` and an end** rests, or goes up along the circle, for every choice with Plain. -/
theorem sixGoalComeBack_seesOut (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f) (je : j ≠ e) (jf : j ≠ f)
    (nl : ¬ SixGoalReturnsLoose p e f j) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (zj : z ≠ j) (zi : z ≠ e ∧ z ≠ f) (sz : SeesOpaque p j z) (oz : ¬ InDisc (p e) (p f) (p z)) :
    step5 χ n m col τ s p j = p j ∨ (OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ p j 1 < step5 χ n m col τ s p j 1) := by
  by_cases D : InDisc (p e) (p f) (p j)
  swap
  · exact Or.inl (sixGoalSecond_rests hχ hp H hs je jf so D)
  have C : OnCirc (p e) (p f) (p j) := by by_contra h; exact nl ⟨⟨je, jf⟩, D, h⟩
  rcases sixGoalSecond_quiet (m := m) (col := col) (τ := τ) hχ hp H hs je jf so zj zi sz oz with r | ⟨se, sf, -⟩
  · exact Or.inl r
  · exact sixGoalComeBack_stayCirc hχ hp H hs P0 je jf se sf C zi.1 zi.2 zj sz fun h => oz (le_of_eq h)

/-- **Low**: Line, the outer robots `k`, `g` are not strictly inside, and an inner robot that is strictly inside is not level with the outer robot next to it. -/
structure SixGoalComeBackLow (col : Fin n → Fin m) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop extends SixGoalComeBackLine col o p e f k z h g where
  nk : ¬ SixGoalReturnsLoose p e f k
  ng : ¬ SixGoalReturnsLoose p e f g
  lz : SixGoalReturnsLoose p e f z → p z 1 ≠ p k 1
  lh : SixGoalReturnsLoose p e f h → p h 1 ≠ p g 1

namespace SixGoalComeBackLow

theorem swap (S : SixGoalComeBackLow col o p e f k z h g) : SixGoalComeBackLow col (-o) p f e g h z k := by
  have t : ∀ {j}, SixGoalReturnsLoose p f e j → SixGoalReturnsLoose p e f j := fun h => sixGoalComeBack_looseSwap (Pair.swap S.pair) h
  exact ⟨S.toSixGoalComeBackLine.swap, fun h => S.ng (t h), fun h => S.nk (t h), fun h => S.lh (t h), fun h => S.lz (t h)⟩

variable (S : SixGoalComeBackLow col o p e f k z h g)
include S

theorem row : SixGoalComeBackRow col o p e f k z h g := ⟨S.toSixGoalComeBackLine, fun h => absurd h S.nk, fun h => absurd h S.ng⟩

/-- **`z` strictly inside has no reason to sink**: only `k` is on its side of `f`, and it is not level with it. -/
theorem noReason (L : SixGoalReturnsLoose p e f z) : ¬ FiveQuietReason p z := fun R => by
  have c2 := S.c2; have c3 := S.c3
  obtain ⟨a, b, ai, bi, -, -, a1, b1, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.zi.1 S.zi.2 R
  have left : ∀ i, i ≠ e → i ≠ f → o * p i 0 < o * p z 0 → i = k := fun i h1 h2 h3 => by
    rcases S.all i h1 h2 with e1 | e1 | e1 | e1
    · exact e1
    all_goals exfalso; rw [e1] at h3; linarith
  rcases S.pair.ho with ho | ho
  · exact S.lz L (by rw [← left a ai.1 ai.2 (by rw [ho]; linarith)]; exact a1.symm)
  · exact S.lz L (by rw [← left b bi.1 bi.2 (by rw [ho]; linarith)]; exact b1.symm)

/-- **From Low nobody leaves the disc**, for every choice. -/
theorem noExit (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (D : InDisc (p e) (p f) (p j)) :
    InDisc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_contra out
  obtain ⟨-, L, -, R⟩ := sixGoalReturns_exitSees hχ hp S.pair hs je jf (S.row.seesEnd hp je jf D) D out
  rcases S.all j je jf with e1 | e1 | e1 | e1 <;> rw [e1] at L R
  · exact S.nk L
  · exact S.noReason L R
  · exact S.swap.noReason (sixGoalComeBack_looseSwap S.pair L) R
  · exact S.ng L

theorem nkNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) :
    ¬ SixGoalReturnsLoose q e f k := fun L => by
  obtain ⟨L0, L1, L2⟩ := L
  rw [ee, ef, es] at L1 L2
  rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | r
  · rw [r] at L1 L2; exact S.nk ⟨L0, L1, L2⟩
  · exact L2 r.2.1

end SixGoalComeBackLow

/-- **Where `z` comes in it is lower than `k`**, for every choice with Plain, if `k` is not strictly inside before the round. -/
theorem SixGoalComeBackLine.inLow (S : SixGoalComeBackLine col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f)
    (nk : ¬ SixGoalReturnsLoose p e f k) (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) : step5 χ n m col τ s p z 1 < step5 χ n m col τ s p k 1 := by
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
  have Q := S.shape hχ hp hs out hm
  have h1 := (S.offOwn hχ hp hs out into).2
  rw [Q.lev] at h1
  rcases sixGoalComeBack_seesOut (m := m) (col := col) (τ := τ) hχ hp S.pair hs P0 S.ki.1 S.ki.2 nk (Or.inr (S.kf hp)) (sixGoalComeBack_ne S.c1).symm S.zi (S.kz hp) out with r | r
  · rw [r]; exact h1
  · exact h1.trans r.2

namespace SixGoalComeBackLow

variable (S : SixGoalComeBackLow col o p e f k z h g)
include S

theorem lzNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p)
    (ee : q e = p e) (ef : q f = p f) (L : SixGoalReturnsLoose q e f z) : q z 1 ≠ q k 1 := by
  obtain ⟨-, L1, L2⟩ := L
  rw [ee, ef, es] at L1 L2
  rw [es]
  rcases S.row.zMove (col := col) (τ := τ) hχ hp hs hv with r | ⟨se, sf, M⟩ | ⟨out, -⟩
  · rw [r] at L1 L2 ⊢
    rcases S.kLand (col := col) (τ := τ) hχ hp hs hv with r | r
    · rw [r]; exact S.lz ⟨S.zi, L1, L2⟩
    · exact r.1.2.2.lev z (sixGoalComeBack_ne S.c1).symm (S.kz hp)
  · exfalso
    rcases M.kind with ⟨nC, -, C | ⟨R, -⟩⟩ | ⟨C0, -⟩
    · exact L2 C
    · exact S.noReason ⟨S.zi, M.disc, nC⟩ R
    · rcases sixGoalComeBack_stayOn (τ := τ) hχ hp S.pair hs P0 S.zi.1 S.zi.2 se sf C0 with r | r
      · exact M.ne (by rw [r])
      · exact L2 r
  · exact (S.inLow hχ hp hs P0 S.nk out L1).ne

/-- **Low stays**, for every choice with Plain, in a round in which the ends rest and somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f)
    (ee : q e = p e) (ef : q f = p f) : SixGoalComeBackLow col o q e f k z h g := by
  have hv' := sixGoalComeBack_looseSwap S.pair hv
  have t : ∀ {j}, SixGoalReturnsLoose q e f j → SixGoalReturnsLoose q f e j := fun h => sixGoalComeBack_looseSwap H h
  exact ⟨(S.row.next hχ hp hs hv es H ee ef).toSixGoalComeBackLine, S.nkNext hχ hp hs hv es ee ef, fun L => S.swap.nkNext hχ hp hs hv' es ef ee (t L), S.lzNext hχ hp hs P0 hv es ee ef,
    fun L => S.swap.lzNext hχ hp hs P0.swap hv' es ef ee (t L)⟩

end SixGoalComeBackLow

/-- **After a way in from a round with nobody strictly inside the state is Low**, for every choice with Plain. -/
theorem SixGoalComeBackLine.wayInNone (S : SixGoalComeBackLine col o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (P0 : SixGoalComeBackPlain col e f)
    (no : ∀ v, ¬ SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (q z)) :
    SixGoalComeBackLow col o q e f k z h g := by
  rw [es] at into
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
  have Q := S.shape hχ hp hs out hm
  obtain ⟨o1, o2, o3⟩ := sixGoalReturns_order Q hχ hp hs es
  have stay : ∀ j, j ≠ e → j ≠ f → j ≠ z → ¬ SixGoalReturnsLoose q e f j := fun j je jf jz L => by
    obtain ⟨L0, L1, L2⟩ := L
    rw [ee, ef, es] at L1 L2
    obtain ⟨sz, so⟩ := sixGoalReturns_seers Q hp je jf jz
    rcases sixGoalComeBack_seesOut (m := m) (col := col) (τ := τ) hχ hp S.pair hs P0 je jf (no j) so jz.symm S.zi sz out with r | r
    · rw [r] at L1 L2; exact no j ⟨L0, L1, L2⟩
    · exact L2 r.1
  exact ⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, o1, o2, o3, Or.inl P0, Or.inl P0⟩, stay k S.ki.1 S.ki.2 (sixGoalComeBack_ne S.c1), stay g S.gi.1 S.gi.2 (sixGoalComeBack_ne (S.c2.trans S.c3)).symm,
    fun _ => by rw [es]; exact (S.inLow hχ hp hs P0 (no k) out into).ne, fun L => absurd L (stay h S.hi.1 S.hi.2 (sixGoalComeBack_ne S.c2).symm)⟩

/-- **From a round with nobody strictly inside**, for every choice with Plain: nobody is strictly inside after it, or the state is Low. -/
theorem sixGoalComeBack_noneNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H0 : Pair (-1) p a b)
    (no : ∀ v, ¬ SixGoalReturnsLoose p a b v) (es : q = step5 χ n m col τ s p) (H : Pair (-1) q a b) (ee : q a = p a) (ef : q b = p b) :
    (∀ v, ¬ SixGoalReturnsLoose q a b v) ∨ ∃ k z h g, SixGoalComeBackLow col (-1) q a b k z h g := by
  by_cases hv : ∃ v, SixGoalReturnsLoose q a b v
  swap
  · exact Or.inl (not_exists.1 hv)
  right
  obtain ⟨v, vi, L1, L2⟩ := hv
  rw [ee, ef] at L1 L2
  obtain ⟨ce, cf⟩ := circ_ends H0.lev.symm
  by_cases D : InDisc (p a) (p b) (p v)
  · exfalso
    have C : OnCirc (p a) (p b) (p v) := by by_contra h; exact no v ⟨vi, D, h⟩
    have sees : ∀ w, w ≠ v → InDisc (p a) (p b) (p w) → SeesOpaque p v w := fun w wv Dw => by
      by_contra hn
      obtain ⟨l, -, -, -, -, B⟩ := sixGoalCircle_hider hp H0 (H0.low v vi.1 vi.2) hn
      exact no l (sixGoalReturns_between hp H0 D Dw wv.symm B)
    rcases sixGoalComeBack_stayOn (τ := τ) hχ hp H0 hs P0 vi.1 vi.2 (sees a vi.1.symm (le_of_eq ce)) (sees b vi.2.symm (le_of_eq cf)) C with r | r
    · exact L2 (by rw [es, r]; exact C)
    · exact L2 (by rw [es]; exact r)
  have hm : step5 χ n m col τ s p v ≠ p v := fun h => D (by rw [es, h] at L1; exact L1)
  obtain ⟨g', h', k', B⟩ := sixGoalInside_base four (fiveQuiet_inner.2 vi) H0 D
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · have L : SixGoalComeBackLine col (-1) p a b k v h g := ⟨Q.pair, Q.ci, Q.zi, Q.bi, Q.ai, fun i h1 h2 => by have := Q.all i h1 h2; clear * - this; tauto, Q.c1, Q.c2, Q.c3, Or.inl P0, Or.inl P0⟩
    exact ⟨k, v, h, g, L.wayInNone hχ hp hs P0 no es H ee ef D L1⟩
  · have L : SixGoalComeBackLine col (- -1) p b a k v h g :=
      ⟨Q.pair, Q.ci, Q.zi, Q.bi, Q.ai, fun i h1 h2 => by have := Q.all i h1 h2; clear * - this; tauto, Q.c1, Q.c2, Q.c3, Or.inl P0.swap, Or.inl P0.swap⟩
    have X := (L.wayInNone hχ hp hs P0.swap (fun v h => no v (sixGoalComeBack_looseSwap Q.pair h)) es (Pair.swap H) ef ee (fun h => D ((fiveQuiet_disc_swap H0.lev.symm).2 h)) ((fiveQuiet_disc_swap H0.lev.symm).1 L1)).swap
    rw [neg_neg] at X
    exact ⟨g, h, v, k, X⟩

end None

section NoneRun

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b j : Fin n} {t u T : ℕ}

/-- **From a round with nobody strictly inside on**, for every choice with Plain: in every later round nobody is strictly inside, or the state is Low. -/
theorem sixGoalComeBack_noneRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (no : ∀ v, ¬ SixGoalReturnsLoose (c u) a b v) (ut : u ≤ t) (tT : t ≤ T) :
    (∀ v, ¬ SixGoalReturnsLoose (c t) a b v) ∨ ∃ k z h g, SixGoalComeBackLow col (-1) (c t) a b k z h g := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  induction t, ut using Nat.le_induction with
  | base => exact Or.inl no
  | succ t ut ih =>
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t ut (by omega)
    have H' := pr (t + 1) (by omega) tT
    by_cases hv : ∃ v, SixGoalReturnsLoose (c t) a b v
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨k, z, h, g, S⟩ := (ih (by omega)).resolve_left fun h => h v hv
      exact Or.inr ⟨k, z, h, g, S.next hχ (hr.inj t) hs P0 hv es H' ee ef⟩
    · exact sixGoalComeBack_noneNext hχ (hr.inj t) hs four P0 (pr t ut (by omega)) (not_exists.1 hv) es H' ee ef

/-- **After a round with nobody strictly inside nobody leaves the disc any more**, for every choice with Plain, while the ends rest: whoever is in the disc in a later round `t` is in it up to `T`. -/
theorem sixGoalComeBack_noneStay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (no : ∀ v, ¬ SixGoalReturnsLoose (c u) a b v) (hj : j ∈ fiveQuietInner a b) (ut : u ≤ t) (tT : t ≤ T)
    (D : InDisc (c t a) (c t b) (c t j)) : InDisc (c T a) (c T b) (c T j) := by
  by_contra hT
  obtain ⟨x, x1, x2, x3, x4⟩ := sixGoalComeBack_wayOut (A := fun r => InDisc (c r a) (c r b) (c r j)) D hT tT
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  obtain ⟨s, hs, es⟩ := hr.step x
  obtain ⟨ee, ef⟩ := still x (by omega) x2
  refine x4 ?_
  show InDisc (c (x + 1) a) (c (x + 1) b) (c (x + 1) j)
  rw [ee, ef, es]
  rcases sixGoalComeBack_noneRun hχ hr four P0 H rest no (show u ≤ x by omega) x2.le with h | ⟨k, z, h, g, S⟩
  · exact sixGoalReturns_noExit hχ (hr.inj x) (pr x (by omega) x2.le) hs ja jb x3 h
  · exact S.noExit hχ (hr.inj x) hs ja jb x3

/-- **In and out again: at most three ways in, from any start and with nothing asked of who is inside or what anybody sees**, for every choice: four robots between the ends, which rest from `u` to `T`; the ends have different colours, or
all robots have one colour.  Then a robot between the ends comes into the disc at most three times. -/
theorem sixGoalComeBack_threeIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 3 := by
  by_cases hN : ∃ r, (u ≤ r ∧ r < T) ∧ ∀ v, ¬ SixGoalReturnsLoose (c r) a b v
  swap
  · refine (sixGoalComeBack_twoIns hχ hr four P0 H rest (fun r a1 a2 => ?_) hj).trans (by omega)
    by_contra h
    exact hN ⟨r, ⟨a1, a2⟩, not_exists.1 h⟩
  obtain ⟨⟨n1, n2⟩, no⟩ := Nat.find_spec hN
  have before : ∀ r, u ≤ r → r < Nat.find hN → ∃ v, SixGoalReturnsLoose (c r) a b v := fun r a1 a2 => by
    by_contra h
    exact Nat.find_min hN a2 ⟨⟨a1, by omega⟩, not_exists.1 h⟩
  generalize Nat.find hN = N at n1 n2 no before
  have A := sixGoalComeBack_twoIns (T := N) hχ hr four P0 H (fun r a1 a2 => rest r a1 (by omega)) before hj
  obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
  have rN := rest N n1 n2.le
  have B : (sixGoalComeBackIns c a b j N T).card ≤ 1 := by
    by_contra hc
    obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    have key : ∀ x y, x ∈ sixGoalComeBackIns c a b j N T → y ∈ sixGoalComeBackIns c a b j N T → x < y → False := fun x y hx hy xy => by
      obtain ⟨x0, -, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y0, y1, -⟩ := Finset.mem_filter.1 hy
      have x0 := Finset.mem_Ico.1 x0
      have y0 := Finset.mem_Ico.1 y0
      exact y1 (sixGoalComeBack_noneStay (T := y) (t := x + 1) hχ hr four P0 (pr N n1 n2.le) (fun r a1 a2 => ⟨(rest r (by omega) (by omega)).1.trans rN.1.symm, (rest r (by omega) (by omega)).2.trans rN.2.symm⟩) no hj
        (by omega) (by omega) x2)
    rcases Nat.lt_or_gt_of_ne xy with h | h
    · exact key x y hx hy h
    · exact key y x hy hx h
  have C : (sixGoalComeBackIns c a b j u T).card ≤ (sixGoalComeBackIns c a b j u N).card + (sixGoalComeBackIns c a b j N T).card := by
    refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
    have r3 := Finset.mem_Ico.1 r1
    rcases Nat.lt_or_ge r N with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r3.1, h⟩, r2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, r3.2⟩, r2⟩)
  omega

/-- **At most sixty-four rounds in which one robot moves while it is outside the disc**, from any start, for every choice, with the hypotheses of `sixGoalComeBack_threeIns`. -/
theorem sixGoalComeBack_outAll (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (P0 : SixGoalComeBackPlain col a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) : (sixGoalComeBackOut c a b j u T).card ≤ 64 := by
  have h1 := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  have h2 := sixGoalComeBack_threeIns hχ hr four P0 H rest hj
  omega

/-- **Only rounds with nobody strictly inside**, for every choice, all colours and every number of robots: while the ends rest and nobody is strictly inside in every round before `T`, a robot between the ends comes into the disc at
most once. -/
theorem sixGoalComeBack_noneOnly (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (no : ∀ r, u ≤ r → r < T → ∀ v, ¬ SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 1 := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have key : ∀ x y, x ∈ sixGoalComeBackIns c a b j u T → y ∈ sixGoalComeBackIns c a b j u T → x < y → False := fun x y hx hy xy => by
    obtain ⟨x0, -, x2⟩ := Finset.mem_filter.1 hx
    obtain ⟨y0, y1, -⟩ := Finset.mem_filter.1 hy
    have x0 := Finset.mem_Ico.1 x0
    have y0 := Finset.mem_Ico.1 y0
    obtain ⟨t, t1, t2, t3, t4⟩ := sixGoalComeBack_wayOut (A := fun r => InDisc (c r a) (c r b) (c r j)) x2 y1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t (by omega) (by omega)
    refine t4 ?_
    show InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j)
    rw [ee, ef, es]
    exact sixGoalReturns_noExit hχ (hr.inj t) (pr t (by omega) (by omega)) hs ja jb t3 (no t (by omega) (by omega))
  by_contra hc
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  rcases Nat.lt_or_gt_of_ne xy with h | h
  · exact key x y hx hy h
  · exact key y x hy hx h

/-- The rounds in which one robot moves outside the disc in such a window: at most thirty-two, for all colours. -/
theorem sixGoalComeBack_noneOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (no : ∀ r, u ≤ r → r < T → ∀ v, ¬ SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) : (sixGoalComeBackOut c a b j u T).card ≤ 32 := by
  have h1 := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  have h2 := sixGoalComeBack_noneOnly hχ hr H rest no hj
  omega

end NoneRun

/-! ## The robots of the circle and one robot at rest outside: places on the unit circle -/

section Unit

variable {x y x' y' u v zx zy t ε : ℝ}

/-- Two places of the upper unit semicircle in the order of their columns. -/
theorem sixGoalComeBack_unitCross (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 ≤ y) (y0' : 0 ≤ y') (le : x ≤ x') : x * y' ≤ y * x' := by
  by_contra hn
  push Not at hn
  rcases le_or_gt x 0 with x0 | x0
  · have h1 : x' < 0 := by
      by_contra h2
      have := mul_nonneg y0 (not_lt.1 h2)
      have := mul_nonneg (neg_nonneg.2 x0) y0'
      linarith
    have h2 : (-x * y') ^ 2 < (-x' * y) ^ 2 := pow_lt_pow_left₀ (by linarith) (mul_nonneg (by linarith) y0') two_ne_zero
    have h3 : (-x') ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · have h2 : (y * x') ^ 2 < (x * y') ^ 2 := pow_lt_pow_left₀ hn (mul_nonneg y0 (by linarith)) two_ne_zero
    have h3 : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ x0.le le 2
    nlinarith

theorem sixGoalComeBack_unitOne (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) : x * x' + y * y' ≤ 1 := by
  nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]

/-- The way along the circle is short if the way to the side is. -/
theorem sixGoalComeBack_unitDot (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 ≤ y) (y0' : 0 ≤ y') (le : x ≤ x') : 1 - (x * x' + y * y') ≤ x' - x := by
  have a1 : x' ≤ 1 := by nlinarith [sq_nonneg y']
  have a2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have h1 : ((1 - x') * (1 + x)) ^ 2 ≤ (y * y') ^ 2 := by
    have e : (y * y') ^ 2 = ((1 - x') * (1 + x)) * ((1 - x) * (1 + x')) := by
      rw [mul_pow, show y ^ 2 = 1 - x ^ 2 by linarith, show y' ^ 2 = 1 - x' ^ 2 by linarith]; ring
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by linarith) (by linarith))
  have h2 := abs_le_of_sq_le_sq' h1 (mul_nonneg y0 y0')
  nlinarith [h2.2]

/-- `(u, v)` further to the side than `(x', y')`, on the same side of `(x, y)`. -/
theorem sixGoalComeBack_unitPass (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1) (y0 : 0 ≤ y) (y0' : 0 < y') (v0 : 0 ≤ v) (l1 : x ≤ x') (l2 : x' ≤ u) :
    x * u + y * v ≤ x * x' + y * y' := by
  have h1 := sixGoalComeBack_unitCross h hu y0 v0 (l1.trans l2)
  have h2 := sixGoalComeBack_unitCross h h' y0 y0'.le l1
  have h3 : 0 ≤ (u - x') * (y * (u + x') - x * (y' + v)) := mul_nonneg (by linarith) (by nlinarith)
  have h4 : (y' - v) * (y' + v) = (u - x') * (u + x') := by linear_combination h' - hu
  have h5 : (y' + v) * (x * u + y * v) ≤ (y' + v) * (x * x' + y * y') := by nlinarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- A step to the right of less than a third of the way to `(u, v)` on the left is the shorter one along the circle, too. -/
theorem sixGoalComeBack_unitRight (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (v0 : 0 < v) (l1 : u < x) (l2 : x ≤ x')
    (sh : 3 * (x' - x) < x - u) : x * u + y * v ≤ x * x' + y * y' := by
  by_contra hn
  push Not at hn
  have s1 := sixGoalComeBack_unitCross h h' y0.le y0'.le l2
  have s2 := sixGoalComeBack_unitCross hu h v0.le y0.le l1.le
  obtain ⟨C, hC⟩ : ∃ C, C = x * x' + y * y' := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = y * x' - x * y' := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = x * u + y * v := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = x * v - y * u := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by linarith
  have S20 : 0 ≤ S2 := by linarith
  have e1 : C ^ 2 + S ^ 2 = 1 := by rw [hC, hS]; linear_combination (x' ^ 2 + y' ^ 2) * h + h'
  have e2 : C2 ^ 2 + S2 ^ 2 = 1 := by rw [hC2, hS2]; linear_combination (u ^ 2 + v ^ 2) * h + hu
  have f1 : x' = x * C + y * S := by rw [hC, hS]; linear_combination (-x') * h
  have f2 : y' = y * C - x * S := by rw [hC, hS]; linear_combination (-y') * h
  have f3 : u = x * C2 - y * S2 := by rw [hC2, hS2]; linear_combination (-u) * h
  rw [← hC, ← hC2] at hn
  have C1 : C ≤ 1 := by nlinarith
  have C21 : C2 ≤ 1 := by nlinarith
  rw [f1, f3] at sh
  rw [f2] at y0'
  have big : 0 ≤ C → S2 ≤ S := fun c => by
    refine (abs_le_of_sq_le_sq' (?_ : S2 ^ 2 ≤ S ^ 2) S0).2
    nlinarith
  clear hC hS hC2 hS2 f1 f2 f3 h h' hu s1 s2 l1 l2 v0
  rcases le_or_gt x 0 with x0 | x0
  · have g1 : 0 ≤ -x * (1 - C) := mul_nonneg (by linarith) (by linarith)
    have g2 : 0 ≤ -x * (1 - C2) := mul_nonneg (by linarith) (by linarith)
    have g0 : 0 ≤ y * S := mul_nonneg y0.le S0
    rcases le_or_gt 0 C with c | c
    · have := mul_le_mul_of_nonneg_left (big c) y0.le
      linarith
    · have S21 : S2 ≤ 1 := by nlinarith only [e2, sq_nonneg C2, S20]
      have g3 : y * S2 ≤ y := mul_le_of_le_one_right y0.le S21
      have g4 : 0 ≤ -x * -C := mul_nonneg (by linarith) (by linarith)
      have k1 : 3 * -x ≤ y * (1 - 3 * S) := by linarith
      have k2 : 0 ≤ 1 - 3 * S := nonneg_of_mul_nonneg_right (le_trans (by linarith) k1) y0
      have k3 : 3 * (y * -C) < y * S := by
        have a1 := mul_le_mul_of_nonneg_right k1 S0
        have a2 : 0 ≤ y * S * S := mul_nonneg g0 S0
        linarith
      have k4 : 3 * -C < S := by
        have : y * (3 * -C) < y * S := by linarith
        exact lt_of_mul_lt_mul_left this y0.le
      have k5 : S ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ S0 (by linarith) 2
      have k6 : (-C) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  · have g0 : 0 ≤ x * S := mul_nonneg x0.le S0
    have c : 0 < C := by
      by_contra c
      have := mul_nonneg y0.le (neg_nonneg.2 (not_lt.1 c))
      linarith
    have k1 := mul_le_mul_of_nonneg_left (big c.le) y0.le
    have k2 : x * (1 - C2) ≤ x * (1 - C) := mul_le_mul_of_nonneg_left (by linarith) x0.le
    have k3 : 2 * (x * (1 - C)) ≤ y * S := by
      have a1 : x * S * S ≤ y * C * S := mul_le_mul_of_nonneg_right (by linarith) S0
      have a2 : x * S * S = x * (1 - C) * (1 + C) := by linear_combination x * e1
      have a3 : 0 ≤ x * (1 - C) * (1 - C) := mul_nonneg (mul_nonneg x0.le (by linarith)) (by linarith)
      have a4 : C * (2 * (x * (1 - C))) ≤ C * (y * S) := by linarith
      exact le_of_mul_le_mul_left a4 c
    linarith

/-- **A step of less than a third of the way to the column of `(u, v)` ends nearer than `(u, v)`, measured along the circle, too.** -/
theorem sixGoalComeBack_unitNearer (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (v0 : 0 < v)
    (sh : 3 * |x' - x| < |u - x|) : x * u + y * v ≤ x * x' + y * y' := by
  rcases lt_trichotomy u x with l | l | l
  · rw [abs_of_neg (sub_neg.2 l)] at sh
    rcases le_total x x' with k | k
    · rw [abs_of_nonneg (sub_nonneg.2 k)] at sh
      exact sixGoalComeBack_unitRight h h' hu y0 y0' v0 l k (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.2 k)] at sh
      have := sixGoalComeBack_unitPass (x := -x) (x' := -x') (u := -u) (by rw [neg_sq]; exact h) (by rw [neg_sq]; exact h') (by rw [neg_sq]; exact hu) y0.le y0' v0.le (by linarith) (by linarith)
      linarith
  · rw [l, sub_self, abs_zero] at sh
    exact absurd sh (not_lt.2 (by positivity))
  · rw [abs_of_pos (sub_pos.2 l)] at sh
    rcases le_total x x' with k | k
    · rw [abs_of_nonneg (sub_nonneg.2 k)] at sh
      exact sixGoalComeBack_unitPass h h' hu y0.le y0' v0.le k (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.2 k)] at sh
      have := sixGoalComeBack_unitRight (x := -x) (x' := -x') (u := -u) (by rw [neg_sq]; exact h) (by rw [neg_sq]; exact h') (by rw [neg_sq]; exact hu) y0 y0' v0 (by linarith) (by linarith) (by linarith)
      linarith

/-- `(x, y)` is on the segment from the end `(1, 0)` to the place `(x + t (x - 1), y + t y)` outside.  A step along the circle of less than a third of the way to the columns of both ends on the side of the outside place. -/
theorem sixGoalComeBack_unitHide (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (y0 : 0 < y) (y0' : 0 < y') (s1 : 3 * |x' - x| < 1 - x) (s2 : 3 * |x' - x| < t * (1 - x)) :
    1 < x' * (x + t * (x - 1)) + y' * (y + t * y) := by
  have u0 : 0 < 1 - x := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (x * x' + y * y') := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by have := sixGoalComeBack_unitOne h h'; linarith
  have e : x' * (x + t * (x - 1)) + y' * (y + t * y) = 1 - q + t * (1 - q - x') := by rw [hq]; ring
  rw [e]
  suffices H : (1 - x) * q < (1 - x) * (t * (1 - q - x')) by have := lt_of_mul_lt_mul_left H u0.le; linarith
  rcases le_total x x' with k | k
  · rw [abs_of_nonneg (sub_nonneg.2 k)] at s1 s2
    have q1 : q ≤ x' - x := by rw [hq]; exact sixGoalComeBack_unitDot h h' y0.le y0'.le k
    have a1 : 0 < 1 - q - x' := by linarith
    have a2 := mul_lt_mul_of_pos_right s2 a1
    have a3 : q * (1 - x + 3 * (x' - x)) ≤ (x' - x) * (1 - x + 3 * (x' - x)) := mul_le_mul_of_nonneg_right q1 (by linarith)
    have a4 : 0 ≤ (x' - x) * (1 - x - 3 * (x' - x)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.2 k)] at s1 s2
    have q1 : q ≤ x - x' := by
      have := sixGoalComeBack_unitDot h' h y0'.le y0.le k
      rw [hq]; linarith
    have a1 : 0 < 1 - q - x' := by linarith
    have a2 := mul_lt_mul_of_pos_right s2 a1
    have a3 : (1 - x) * q ≤ (1 - x) * (x - x') := mul_le_mul_of_nonneg_left q1 u0.le
    have a4 : (x - x') * (1 - x) ≤ (x - x') * (1 - q - x') := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a5 : 0 ≤ (x - x') * (1 - x) := mul_nonneg (by linarith) u0.le
    linarith

/-- The place `(zx, zy)` on the line through two places of the circle. -/
theorem sixGoalComeBack_unitLine (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (ne : ¬ (x = x' ∧ y = y')) (l : (x - zx) * (y' - zy) - (y - zy) * (x' - zx) = 0) :
    0 < 1 - (x * x' + y * y') ∧ ∃ t, zx = x + t * (x - x') ∧ zy = y + t * (y - y') := by
  have d : 0 < (x - x') ^ 2 + (y - y') ^ 2 := by
    by_contra hd
    have a1 : (x - x') ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (y - y')]) (sq_nonneg _)
    have a2 : (y - y') ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (x - x')]) (sq_nonneg _)
    exact ne ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a1), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a2)⟩
  refine ⟨by nlinarith, ((zx - x) * (x - x') + (zy - y) * (y - y')) / ((x - x') ^ 2 + (y - y') ^ 2), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff d.ne']; linear_combination (y - y') * l
  · rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff d.ne']; linear_combination (-(x - x')) * l

/-- **Of two places of the circle on one line with a place outside exactly one is on its side.** -/
theorem sixGoalComeBack_unitOnce (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (out : 1 < zx ^ 2 + zy ^ 2) (ne : ¬ (x = x' ∧ y = y')) (l : (x - zx) * (y' - zy) - (y - zy) * (x' - zx) = 0) :
    (1 < x * zx + y * zy ∧ x' * zx + y' * zy < 1) ∨ (x * zx + y * zy < 1 ∧ 1 < x' * zx + y' * zy) := by
  obtain ⟨d, t, e1, e2⟩ := sixGoalComeBack_unitLine h h' ne l
  have k1 : x * zx + y * zy = 1 + t * (1 - (x * x' + y * y')) := by rw [e1, e2]; linear_combination (1 + t) * h
  have k2 : x' * zx + y' * zy = 1 - (1 + t) * (1 - (x * x' + y * y')) := by rw [e1, e2]; linear_combination (-t) * h'
  have k3 : zx ^ 2 + zy ^ 2 = 1 + 2 * (t * (1 + t)) * (1 - (x * x' + y * y')) := by rw [e1, e2]; linear_combination (1 + t) ^ 2 * h + t ^ 2 * h'
  have k4 : 0 < t * (1 + t) := by
    by_contra k
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 k)) d.le]
  rw [k1, k2]
  rcases lt_or_ge 0 t with t0 | t0
  · left; constructor <;> nlinarith [mul_pos t0 d]
  · have t1 : 1 + t < 0 := by by_contra k; nlinarith
    right; constructor <;> nlinarith [mul_pos (neg_pos.2 t1) d]

/-- A line through a place outside has at most two places of the circle. -/
theorem sixGoalComeBack_unitTwo (h : x ^ 2 + y ^ 2 = 1) (h' : x' ^ 2 + y' ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1) (out : 1 < zx ^ 2 + zy ^ 2) (ne : ¬ (x = x' ∧ y = y')) (ne' : ¬ (x = u ∧ y = v))
    (l : (x - zx) * (y' - zy) - (y - zy) * (x' - zx) = 0) (l' : (x - zx) * (v - zy) - (y - zy) * (u - zx) = 0) : x' = u ∧ y' = v := by
  obtain ⟨d, t, e1, e2⟩ := sixGoalComeBack_unitLine h h' ne l
  obtain ⟨d', t', e1', e2'⟩ := sixGoalComeBack_unitLine h hu ne' l'
  have k1 : t * (1 - (x * x' + y * y')) = t' * (1 - (x * u + y * v)) := by
    have a1 : x * zx + y * zy = 1 + t * (1 - (x * x' + y * y')) := by rw [e1, e2]; linear_combination (1 + t) * h
    have a2 : x * zx + y * zy = 1 + t' * (1 - (x * u + y * v)) := by rw [e1', e2']; linear_combination (1 + t') * h
    linarith
  have k2 : t ^ 2 * (1 - (x * x' + y * y')) = t' ^ 2 * (1 - (x * u + y * v)) := by
    have a1 : (zx - x) ^ 2 + (zy - y) ^ 2 = 2 * (t ^ 2 * (1 - (x * x' + y * y'))) := by rw [e1, e2]; linear_combination t ^ 2 * h + t ^ 2 * h'
    have a2 : (zx - x) ^ 2 + (zy - y) ^ 2 = 2 * (t' ^ 2 * (1 - (x * u + y * v))) := by rw [e1', e2']; linear_combination t' ^ 2 * h + t' ^ 2 * hu
    linarith
  have t0 : t ≠ 0 := by rintro rfl; rw [zero_mul, add_zero] at e1 e2; rw [e1, e2] at out; linarith
  have tt : t = t' := by
    have a : (t - t') * (t * (1 - (x * x' + y * y'))) = 0 := by linear_combination k2 - t' * k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 a).resolve_right (mul_ne_zero t0 d.ne'))
  rw [← tt] at e1' e2'
  constructor
  · have : t * (x' - u) = 0 := by linear_combination e1 - e1'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left t0)
  · have : t * (y' - v) = 0 := by linear_combination e2 - e2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left t0)

end Unit

/-! ## The same in the plane -/

section Places

variable {A B Z X Y C x : P}

/-- The column of a place, with the disc over `A`, `B` as unit disc. -/
def sixGoalComeBackU (A B X : P) : ℝ := (X 0 - midX A B) / radius A B
/-- The depth of a place below the ends, with the disc over `A`, `B` as unit disc. -/
def sixGoalComeBackV (A B X : P) : ℝ := (A 1 - X 1) / radius A B

/-- **Near**: the place `X` of the circle over `A`, `B` is on the side of the outside place `Z`: `Z` is beyond the tangent in `X`. -/
def SixGoalComeBackNear (A B Z X : P) : Prop := radius A B ^ 2 < (X 0 - midX A B) * (Z 0 - midX A B) + (X 1 - A 1) * (Z 1 - A 1)

theorem sixGoalComeBack_nearIff (hR : 0 < radius A B) : SixGoalComeBackNear A B Z X ↔
    1 < sixGoalComeBackU A B X * sixGoalComeBackU A B Z + sixGoalComeBackV A B X * sixGoalComeBackV A B Z := by
  have e : sixGoalComeBackU A B X * sixGoalComeBackU A B Z + sixGoalComeBackV A B X * sixGoalComeBackV A B Z =
      ((X 0 - midX A B) * (Z 0 - midX A B) + (X 1 - A 1) * (Z 1 - A 1)) / radius A B ^ 2 := by
    unfold sixGoalComeBackU sixGoalComeBackV; field_simp; ring
  rw [e, one_lt_div (by positivity)]; rfl

theorem sixGoalComeBack_uvSq (hR : 0 < radius A B) : sixGoalComeBackU A B X ^ 2 + sixGoalComeBackV A B X ^ 2 = ((X 0 - midX A B) ^ 2 + (X 1 - A 1) ^ 2) / radius A B ^ 2 := by
  unfold sixGoalComeBackU sixGoalComeBackV; field_simp; ring

theorem sixGoalComeBack_uvCirc (hR : 0 < radius A B) (h : OnCirc A B X) : sixGoalComeBackU A B X ^ 2 + sixGoalComeBackV A B X ^ 2 = 1 := by
  rw [sixGoalComeBack_uvSq hR, h, div_self (by positivity)]

theorem sixGoalComeBack_uvOut (hR : 0 < radius A B) (h : ¬ InDisc A B X) : 1 < sixGoalComeBackU A B X ^ 2 + sixGoalComeBackV A B X ^ 2 := by
  rw [sixGoalComeBack_uvSq hR, one_lt_div (by positivity)]; exact not_le.1 h

theorem sixGoalComeBack_uvLow (hR : 0 < radius A B) (h : X 1 < A 1) : 0 < sixGoalComeBackV A B X := div_pos (by linarith) hR

theorem sixGoalComeBack_uvTurn (hR : 0 < radius A B) (h : turn Z X Y = 0) :
    (sixGoalComeBackU A B X - sixGoalComeBackU A B Z) * (sixGoalComeBackV A B Y - sixGoalComeBackV A B Z) -
      (sixGoalComeBackV A B X - sixGoalComeBackV A B Z) * (sixGoalComeBackU A B Y - sixGoalComeBackU A B Z) = 0 := by
  have e : (sixGoalComeBackU A B X - sixGoalComeBackU A B Z) * (sixGoalComeBackV A B Y - sixGoalComeBackV A B Z) -
      (sixGoalComeBackV A B X - sixGoalComeBackV A B Z) * (sixGoalComeBackU A B Y - sixGoalComeBackU A B Z) = -turn Z X Y / radius A B ^ 2 := by
    unfold sixGoalComeBackU sixGoalComeBackV turn; field_simp; ring
  rw [e, h]; simp

theorem sixGoalComeBack_uvNe (hR : 0 < radius A B) (h : X ≠ Y) : ¬ (sixGoalComeBackU A B X = sixGoalComeBackU A B Y ∧ sixGoalComeBackV A B X = sixGoalComeBackV A B Y) := by
  rintro ⟨h1, h2⟩
  unfold sixGoalComeBackU at h1
  unfold sixGoalComeBackV at h2
  rw [div_left_inj' hR.ne'] at h1 h2
  exact h (P_ext (by linarith) (by linarith))

theorem sixGoalComeBack_uvShort (hR : 0 < radius A B) (h : |x 0 - X 0| < |Y 0 - X 0| / 3) :
    3 * |sixGoalComeBackU A B x - sixGoalComeBackU A B X| < |sixGoalComeBackU A B Y - sixGoalComeBackU A B X| := by
  have e : ∀ y : P, |sixGoalComeBackU A B y - sixGoalComeBackU A B X| = |y 0 - X 0| / radius A B := fun y => by
    unfold sixGoalComeBackU
    rw [← sub_div, abs_div, abs_of_pos hR, sub_sub_sub_cancel_right]
  rw [e, e, ← mul_div_assoc, div_lt_div_iff_of_pos_right hR]; linarith

/-- Of two places of the circle on a line with `Z` outside exactly one is near. -/
theorem sixGoalComeBack_oneNear (hR : 0 < radius A B) (hX : OnCirc A B X) (hY : OnCirc A B Y) (out : ¬ InDisc A B Z) (ne : X ≠ Y) (l : turn Z X Y = 0) :
    (SixGoalComeBackNear A B Z X ∧ ¬ SixGoalComeBackNear A B Z Y) ∨ (¬ SixGoalComeBackNear A B Z X ∧ SixGoalComeBackNear A B Z Y) := by
  rw [sixGoalComeBack_nearIff hR, sixGoalComeBack_nearIff hR]
  exact (sixGoalComeBack_unitOnce (sixGoalComeBack_uvCirc hR hX) (sixGoalComeBack_uvCirc hR hY) (sixGoalComeBack_uvOut hR out) (sixGoalComeBack_uvNe hR ne) (sixGoalComeBack_uvTurn hR l)).imp
    (fun h => ⟨h.1, not_lt.2 h.2.le⟩) fun h => ⟨not_lt.2 h.1.le, h.2⟩

/-- A line through `Z` outside has at most two places of the circle. -/
theorem sixGoalComeBack_twoPlaces (hR : 0 < radius A B) (hC : OnCirc A B C) (hX : OnCirc A B X) (hY : OnCirc A B Y) (out : ¬ InDisc A B Z) (n1 : C ≠ X) (n2 : C ≠ Y) (l1 : turn Z C X = 0)
    (l2 : turn Z C Y = 0) : X = Y := by
  by_contra n
  exact sixGoalComeBack_uvNe hR n (sixGoalComeBack_unitTwo (sixGoalComeBack_uvCirc hR hC) (sixGoalComeBack_uvCirc hR hX) (sixGoalComeBack_uvCirc hR hY) (sixGoalComeBack_uvOut hR out)
    (sixGoalComeBack_uvNe hR n1) (sixGoalComeBack_uvNe hR n2) (sixGoalComeBack_uvTurn hR l1) (sixGoalComeBack_uvTurn hR l2))

/-- **A short step from a near place does not end behind another near place**: `X`, `C` are near, the step from `X` to `x` is shorter than a third of the way to the column of `C`.  Then `x` is not the second place of the circle on the line
through `Z` and `C`. -/
theorem sixGoalComeBack_notBehind (hR : 0 < radius A B) (hC : OnCirc A B C) (hX : OnCirc A B X) (hx : OnCirc A B x) (lC : C 1 < A 1) (lX : X 1 < A 1) (lx : x 1 < A 1)
    (nC : SixGoalComeBackNear A B Z C) (nX : SixGoalComeBackNear A B Z X) (ne : C ≠ x) (l : turn Z C x = 0) (sh : |x 0 - X 0| < |C 0 - X 0| / 3) : False := by
  rw [sixGoalComeBack_nearIff hR] at nC nX
  have cC := sixGoalComeBack_uvCirc hR hC
  obtain ⟨d, t, e1, e2⟩ := sixGoalComeBack_unitLine cC (sixGoalComeBack_uvCirc hR hx) (sixGoalComeBack_uvNe hR ne) (sixGoalComeBack_uvTurn hR l)
  have k := sixGoalComeBack_unitNearer (sixGoalComeBack_uvCirc hR hX) (sixGoalComeBack_uvCirc hR hx) cC (sixGoalComeBack_uvLow hR lX) (sixGoalComeBack_uvLow hR lx) (sixGoalComeBack_uvLow hR lC)
    (sixGoalComeBack_uvShort hR sh)
  have k1 := sixGoalComeBack_unitOne (sixGoalComeBack_uvCirc hR hX) cC
  rw [e1, e2] at nC nX
  generalize sixGoalComeBackU A B C = c at *
  generalize sixGoalComeBackV A B C = c' at *
  generalize sixGoalComeBackU A B X = a at *
  generalize sixGoalComeBackV A B X = a' at *
  generalize sixGoalComeBackU A B x = b at *
  generalize sixGoalComeBackV A B x = b' at *
  have t0 : 0 < t := by
    by_contra h
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) d.le
    have e : c * (c + t * (c - b)) + c' * (c' + t * (c' - b')) = 1 + t * (1 - (c * b + c' * b')) := by linear_combination (1 + t) * cC
    linarith
  have := mul_nonneg t0.le (sub_nonneg.2 k)
  linarith

/-- **Who hides `Z` from an end is near, and stays near in a step of less than a third of the way to the columns of `Z` and of this end.** -/
theorem sixGoalComeBack_keepNear {E : P} (hR : 0 < radius A B) (hl : A 1 = B 1) (hE : E = A ∨ E = B) (hX : OnCirc A B X) (lX : X 1 < A 1) (out : ¬ InDisc A B Z) (zc : |Z 0 - midX A B| < radius A B)
    (l : turn E Z X = 0) : SixGoalComeBackNear A B Z X ∧ (OnCirc A B x → x 1 < A 1 → |x 0 - X 0| < |E 0 - X 0| / 3 → (Z 0 ≠ X 0 → |x 0 - X 0| < |Z 0 - X 0| / 3) → SixGoalComeBackNear A B Z x) := by
  have uE : sixGoalComeBackU A B E = 1 ∨ sixGoalComeBackU A B E = -1 := by
    have h1 : |E 0 - midX A B| = radius A B := by
      unfold midX radius
      rcases hE with rfl | rfl
      · rw [show E 0 - (E 0 + B 0) / 2 = -((B 0 - E 0) / 2) by ring, abs_neg, abs_div, abs_two]
      · rw [show E 0 - (A 0 + E 0) / 2 = (E 0 - A 0) / 2 by ring, abs_div, abs_two]
    unfold sixGoalComeBackU
    rcases abs_choice (E 0 - midX A B) with h | h
    · left; rw [← h, h1, div_self hR.ne']
    · right; rw [show E 0 - midX A B = -radius A B by linarith, neg_div, div_self hR.ne']
  have vE : sixGoalComeBackV A B E = 0 := by unfold sixGoalComeBackV; rcases hE with rfl | rfl <;> simp [hl]
  have uZ : |sixGoalComeBackU A B Z| < 1 := by unfold sixGoalComeBackU; rw [abs_div, abs_of_pos hR, div_lt_one hR]; exact zc
  have hEl : E 1 = A 1 := by rcases hE with rfl | rfl; exacts [rfl, hl.symm]
  have ne : X ≠ E := fun h => by rw [h] at lX; linarith
  have line : turn Z X E = 0 := by unfold turn at l ⊢; linarith
  have cX := sixGoalComeBack_uvCirc hR hX
  have cE : sixGoalComeBackU A B E ^ 2 + sixGoalComeBackV A B E ^ 2 = 1 := by rw [vE]; rcases uE with h | h <;> rw [h] <;> norm_num
  have hu := sixGoalComeBack_uvTurn hR line
  have hn := sixGoalComeBack_uvNe hR ne
  have out' := sixGoalComeBack_uvOut hR out
  rw [abs_lt] at uZ
  have nX : 1 < sixGoalComeBackU A B X * sixGoalComeBackU A B Z + sixGoalComeBackV A B X * sixGoalComeBackV A B Z := by
    rcases sixGoalComeBack_unitOnce cX cE out' hn hu with h | h
    · exact h.1
    · exfalso
      have := h.2
      rw [vE] at this
      rcases uE with h | h <;> rw [h] at this <;> linarith
  refine ⟨(sixGoalComeBack_nearIff hR).2 nX, fun hx lx s1 s2 => (sixGoalComeBack_nearIff hR).2 ?_⟩
  obtain ⟨d, t, e1, e2⟩ := sixGoalComeBack_unitLine cX cE hn hu
  have t0 : 0 < t := by
    by_contra h
    have h1 := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) d.le
    rw [e1, e2] at nX
    have e : ∀ a a' b b' : ℝ, a ^ 2 + a' ^ 2 = 1 → a * (a + t * (a - b)) + a' * (a' + t * (a' - b')) = 1 + t * (1 - (a * b + a' * b')) := fun a a' b b' h => by linear_combination (1 + t) * h
    rw [e _ _ _ _ cX] at nX
    linarith
  have cx := sixGoalComeBack_uvCirc hR hx
  have vX := sixGoalComeBack_uvLow hR lX
  have vx := sixGoalComeBack_uvLow hR lx
  have s1 := sixGoalComeBack_uvShort hR s1
  have s2 : 3 * |sixGoalComeBackU A B x - sixGoalComeBackU A B X| < |sixGoalComeBackU A B Z - sixGoalComeBackU A B X| := by
    refine sixGoalComeBack_uvShort hR (s2 fun h => ?_)
    have h1 : sixGoalComeBackU A B Z = sixGoalComeBackU A B X := by unfold sixGoalComeBackU; rw [h]
    have h2 : t * (sixGoalComeBackU A B X - sixGoalComeBackU A B E) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    rw [vE] at cE
    have h4 : sixGoalComeBackV A B X ^ 2 = 0 := by
      rw [sub_eq_zero.1 h3] at cX; linarith
    exact vX.ne' (pow_eq_zero_iff two_ne_zero |>.1 h4)
  rw [vE, sub_zero] at e2
  rw [e1, e2]
  rw [e1] at s2
  generalize sixGoalComeBackU A B E = w at *
  generalize sixGoalComeBackU A B X = a at *
  generalize sixGoalComeBackV A B X = a' at *
  generalize sixGoalComeBackU A B x = b at *
  generalize sixGoalComeBackV A B x = b' at *
  have a1 : a < 1 ∧ -1 < a := by constructor <;> nlinarith [mul_pos vX vX]
  rcases uE with rfl | rfl
  · rw [abs_of_pos (sub_pos.2 a1.1)] at s1
    rw [show a + t * (a - 1) - a = -(t * (1 - a)) by ring, abs_neg, abs_of_pos (mul_pos t0 (sub_pos.2 a1.1))] at s2
    exact sixGoalComeBack_unitHide cX cx vX vx s1 s2
  · have e : |b - a| = |-b - -a| := by rw [show -b - -a = -(b - a) by ring, abs_neg]
    rw [abs_of_neg (show -1 - a < 0 by linarith), e] at s1
    rw [show a + t * (a - -1) - a = t * (1 + a) by ring, abs_of_pos (mul_pos t0 (by linarith)), e] at s2
    have := sixGoalComeBack_unitHide (x := -a) (x' := -b) (t := t) (by rw [neg_sq]; exact cX) (by rw [neg_sq]; exact cx) vX vx (by linarith) (by linarith)
    linarith

/-- **Spent**: a place of the circle that is not near and not rational; or a near one whose line through `Z` meets the circle a second time in no rational place. -/
def SixGoalComeBackSpent (A B Z X : P) : Prop :=
  (¬ SixGoalComeBackNear A B Z X ∧ ¬ FiveSingleBlindRat A B X) ∨ (SixGoalComeBackNear A B Z X ∧ ∀ Y, OnCirc A B Y → Y ≠ X → turn Z X Y = 0 → ¬ FiveSingleBlindRat A B Y)

end Places

/-! ## One robot at rest outside, all others on the circle -/

section Three

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l v w z : Fin n}

/-- **A dive from a full semicircle needs rational places**, for every choice: a robot that sees one full semicircle rests or goes to a place of the circle; or it and all robots in sight between the ends are on rational places. -/
theorem sixGoalComeBack_diveFrame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨
      OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) ∨
        (FiveSingleBlindRat (q a) (q b) (q i) ∧ ∀ w, w ≠ a → w ≠ b → w ≠ i → SeesOpaque q i w → FiveSingleBlindRat (q a) (q b) (q w)) := by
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
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC]
  unfold circleRule5By
  rw [ite_eq_left (Or.inl hL)]
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fiveQuiet_slide _ _ _ _
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
    refine Or.inr (Or.inl ?_)
    show OnCirc _ _ (slide _ _ _ _)
    rw [e]; exact h1
  | jump r =>
    obtain ⟨hL', hU, -⟩ := act3_jump h
    have en : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (chart (viewAt (q a) (q b) (q i) (globalView col q i))).n := (chart_n hm).symm
    have ec : ∀ y, cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) y = bend (unwarp (viewAt (q a) (q b) (q i) (globalView col q i))) (Program.unit (q a) (q b) y) :=
      fun y => (cp_num en _ _ y).symm
    refine Or.inr (Or.inr ⟨?_, fun w wa wb wi sw => ?_⟩)
    · obtain ⟨⟨h1, h2⟩, -⟩ := hU
      have h3 := hL'.1.1.2.2 h1 h2
      refine sixGoalUnseen_rat (E := chart (viewAt (q a) (q b) (q i) (globalView col q i))) hm ?_ (Or.inl ?_)
      · rw [ec]; exact h1
      · rw [ec]; exact h3
    · have hw : OnCirc (q a) (q b) (q w) ∧ q w 1 < q a 1 := by
        rcases hall _ (mem_vis.2 ⟨w, wi, sw, rfl⟩) with h | h | h
        · exact absurd (hq h) wa
        · exact absurd (hq h) wb
        · exact h
      obtain ⟨c1, c2⟩ := cp_low (D := chart (viewAt (q a) (q b) (q i) (globalView col q i))) hm hab hw.1 hw.2
      have mem : (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w), col w) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).seen := by
        rw [ec]
        refine Finset.mem_image.2 ⟨(Program.unit (q a) (q b) (q w), col w), Finset.mem_image.2 ⟨(q w, col w), ?_, rfl⟩, rfl⟩
        simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, ⟨wi, sw⟩, rfl⟩
      have oth : (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w), col w) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).others := Finset.mem_filter.2 ⟨mem, And.intro (fun h => absurd (congrArg Prod.snd h) c2.ne) fun h => absurd (congrArg Prod.snd h) c2.ne⟩
      refine sixGoalUnseen_rat (E := chart (viewAt (q a) (q b) (q i) (globalView col q i))) hm c1 ?_
      by_cases A : (chart (viewAt (q a) (q b) (q i) (globalView col q i))).Arc (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w))
      · right
        have h1 : (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w), col w) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).arcs := Finset.mem_filter.2 ⟨oth, A⟩
        have h2 := hL'.2.2.2
        rw [ite_eq_left (Or.inr ⟨_, h1⟩)] at h2
        exact (h2.2.2.1 _ h1).1
      · left
        have h1 : (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w), col w) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).rest := Finset.mem_filter.2 ⟨oth, A⟩
        have h2 : (cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) (q w), col w) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).onW := Finset.mem_filter.2 ⟨h1, c1⟩
        exact hL'.1.1.2.1 _ h2
  | go u =>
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
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      exact Or.inr (Or.inl h1)

/-- **The dive needs rational places**, for every choice and all colours: a robot of the circle that sees both ends and nobody off the circle rests or stays on the circle; or it and all robots that it sees between the ends are on rational
places. -/
theorem sixGoalComeBack_diveRat (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j))
    (hall : ∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → OnCirc (p e) (p f) (p w)) : step5 χ n m col τ s p j = p j ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨
      (FiveSingleBlindRat (p e) (p f) (p j) ∧ ∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → FiveSingleBlindRat (p e) (p f) (p w)) := by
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
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ FiveSingleBlindRat (p e) (p f) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap H.lev
  have M := (sixGoalComeBack_diveFrame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 ?_, low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2)
    · exact hall k (by assumption) (by assumption) k1 ((sv k).1 k2))).resolve_left (by
      rw [← hr]; intro h; refine hj ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  refine M.imp (cv _).1 fun h => ⟨(rv _).1 h.1, fun w we wf wj sw => (rv _).1 (h.2 w ?_ ?_ wj ((sv w).2 sw))⟩
  · rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
  · rcases hAB with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption

/-- **One outside**: the ends are a `Pair`, `z` is between them and outside the disc, all others between the ends are on the circle. -/
structure SixGoalComeBackOne (o : ℝ) (p : Config n) (e f z : Fin n) : Prop where
  pair : Pair o p e f
  zi : z ≠ e ∧ z ≠ f
  out : ¬ InDisc (p e) (p f) (p z)
  on : ∀ j, j ≠ e → j ≠ f → j ≠ z → OnCirc (p e) (p f) (p j)

namespace SixGoalComeBackOne

variable (S : SixGoalComeBackOne o p e f z)
include S

theorem pos : 0 < radius (p e) (p f) := by
  have h := S.pair.lt
  unfold radius
  refine div_pos (abs_pos.2 fun h' => ?_) two_pos
  rw [sub_eq_zero.1 h'] at h; exact lt_irrefl _ h

theorem noLoose (v : Fin n) : ¬ SixGoalReturnsLoose p e f v := fun ⟨vi, D, C⟩ => by
  by_cases h : v = z
  · exact S.out (h ▸ D)
  · exact C (S.on v vi.1 vi.2 h)

/-- All robots of the circle see each other and the ends. -/
theorem seesDisc (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (wj : w ≠ j) (Dw : InDisc (p e) (p f) (p w)) : SeesOpaque p j w := by
  by_contra hn
  obtain ⟨l, -, -, -, -, B⟩ := sixGoalCircle_hider hp S.pair (S.pair.low j je jf) hn
  exact S.noLoose l (sixGoalReturns_between hp S.pair (le_of_eq (S.on j je jf jz)) Dw wj.symm B)

theorem seesEnds (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) : SeesOpaque p j e ∧ SeesOpaque p j f := by
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  exact ⟨S.seesDisc hp je jf jz je.symm (le_of_eq ce), S.seesDisc hp je jf jz jf.symm (le_of_eq cf)⟩

/-- **Who does not see `z` is not near, and a near robot on the line hides `z` from it.** -/
theorem hidden (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (hn : ¬ SeesOpaque p j z) :
    ¬ SixGoalComeBackNear (p e) (p f) (p z) (p j) ∧ ∃ h, (h ≠ e ∧ h ≠ f ∧ h ≠ z) ∧ h ≠ j ∧ SixGoalComeBackNear (p e) (p f) (p z) (p h) ∧ turn (p z) (p h) (p j) = 0 := by
  have hR := S.pos
  obtain ⟨l, le, lf, lj, lz, t, t0, t1, a0, a1⟩ := sixGoalCircle_hider hp S.pair (S.pair.low j je jf) hn
  have cl := S.on l le lf lz
  have cj := S.on j je jf jz
  have ln : turn (p z) (p l) (p j) = 0 := by unfold turn; rw [a0, a1]; ring
  have O := sixGoalComeBack_oneNear hR cl cj S.out (hp.ne lj) ln
  have nj : ¬ SixGoalComeBackNear (p e) (p f) (p z) (p j) := fun nj => by
    have nl := (O.resolve_left fun h => h.2 nj).1
    refine nl ?_
    have out := not_le.1 S.out
    unfold SixGoalComeBackNear at nj ⊢
    rw [a0, a1]
    have h1 := mul_lt_mul_of_pos_left nj (sub_pos.2 t1)
    have h2 := mul_lt_mul_of_pos_left out t0
    linarith
  exact ⟨nj, l, ⟨le, lf, lz⟩, lj, (O.resolve_right fun h => nj h.2).1, ln⟩

theorem midZ : |p z 0 - midX (p e) (p f)| < radius (p e) (p f) := by
  obtain ⟨x1, x2⟩ := S.pair.strict S.zi.1 S.zi.2
  unfold midX radius
  rcases S.pair.ho with rfl | rfl
  · rw [abs_of_neg (show p f 0 - p e 0 < 0 by linarith), abs_lt]; constructor <;> linarith
  · rw [abs_of_pos (show 0 < p f 0 - p e 0 by linarith), abs_lt]; constructor <;> linarith

/-- **The moves of a robot of the circle that sees `z`**, for every choice: along the circle to an irrational place; it was on a rational place, or it hid `z` from an end, and then it was near and stays near. -/
theorem seesMove (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) (sz : SeesOpaque p j z) :
    step5 χ n m col τ s p j = p j ∨ (FiveQuietMove p e f j (step5 χ n m col τ s p j) ∧ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p j) ∧
      (FiveSingleBlindRat (p e) (p f) (p j) ∨ (SixGoalComeBackNear (p e) (p f) (p z) (p j) ∧ SixGoalComeBackNear (p e) (p f) (p z) (step5 χ n m col τ s p j)))) := by
  have cj := S.on j je jf jz
  have lj := S.pair.low j je jf
  obtain ⟨sje, -⟩ := S.seesEnds hp je jf jz
  refine (sixGoalSecond_quiet (m := m) (col := col) (τ := τ) hχ hp S.pair hs je jf (Or.inl sje) jz.symm S.zi sz S.out).imp id fun ⟨_, _, M⟩ => ?_
  obtain ⟨-, -, K2, K3⟩ := M.kind.resolve_left fun h => h.1 cj
  have C := K2.resolve_right fun h => S.out (h z jz.symm sz S.zi.1 S.zi.2)
  refine ⟨M, C, M.rat C, K3.imp id fun ⟨u, uj, _, ou, tu⟩ => ?_⟩
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have uz : u = z := by
    by_contra h
    refine ou (le_of_eq ?_)
    by_cases ue : u = e
    · rw [ue]; exact ce
    by_cases uf : u = f
    · rw [uf]; exact cf
    exact S.on u ue uf h
  rw [uz] at tu
  have col0 : ∀ {E : Fin n}, E = e ∨ E = f → p E 0 ≠ p j 0 := fun {E} hE h => by
    obtain ⟨x1, x2⟩ := S.pair.strict je jf
    rcases hE with rfl | rfl <;> first | (rw [h] at x2; exact lt_irrefl _ x2) | (rw [h] at x1; exact lt_irrefl _ x1)
  have fin : ∀ {E : Fin n}, E = e ∨ E = f → turn (p E) (p z) (p j) = 0 → SixGoalComeBackNear (p e) (p f) (p z) (p j) ∧ SixGoalComeBackNear (p e) (p f) (p z) (step5 χ n m col τ s p j) := fun {E} hE t => by
    obtain ⟨k1, k2⟩ := sixGoalComeBack_keepNear (x := step5 χ n m col τ s p j) S.pos S.pair.lev.symm (hE.imp (fun h => by rw [h]) fun h => by rw [h]) cj lj S.out S.midZ t
    exact ⟨k1, k2 C M.low (M.short E (col0 hE)) (M.short z)⟩
  rcases tu with tu | tu
  · exact fin (Or.inl rfl) tu
  · exact fin (Or.inr rfl) tu

end SixGoalComeBackOne

/-- **Two spent**: somebody is near `z` on an irrational place; or two robots of the circle are on spent places, not on one line with `z`. -/
def SixGoalComeBackTwo (p : Config n) (e f z : Fin n) : Prop :=
  (∃ i, (i ≠ e ∧ i ≠ f ∧ i ≠ z) ∧ SixGoalComeBackNear (p e) (p f) (p z) (p i) ∧ ¬ FiveSingleBlindRat (p e) (p f) (p i)) ∨
    ∃ i j, (i ≠ e ∧ i ≠ f ∧ i ≠ z) ∧ (j ≠ e ∧ j ≠ f ∧ j ≠ z) ∧ SixGoalComeBackSpent (p e) (p f) (p z) (p i) ∧ SixGoalComeBackSpent (p e) (p f) (p z) (p j) ∧ turn (p z) (p i) (p j) ≠ 0

namespace SixGoalComeBackOne

variable (S : SixGoalComeBackOne o p e f z)
include S

/-- Two robots of the circle on irrational places are enough. -/
theorem start (hp : Function.Injective p) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z) (hj : j ≠ e ∧ j ≠ f ∧ j ≠ z) (ij : i ≠ j) (ri : ¬ FiveSingleBlindRat (p e) (p f) (p i)) (rj : ¬ FiveSingleBlindRat (p e) (p f) (p j)) :
    SixGoalComeBackTwo p e f z := by
  by_cases ni : SixGoalComeBackNear (p e) (p f) (p z) (p i)
  · exact Or.inl ⟨i, hi, ni, ri⟩
  by_cases nj : SixGoalComeBackNear (p e) (p f) (p z) (p j)
  · exact Or.inl ⟨j, hj, nj, rj⟩
  refine Or.inr ⟨i, j, hi, hj, Or.inl ⟨ni, ri⟩, Or.inl ⟨nj, rj⟩, fun l => ?_⟩
  rcases sixGoalComeBack_oneNear S.pos (S.on i hi.1 hi.2.1 hi.2.2) (S.on j hj.1 hj.2.1 hj.2.2) S.out (hp.ne ij) l with h | h
  exacts [ni h.1, nj h.2]

/-- A spent robot, or the one that hides `z` from it, is spent and sees `z`; or somebody near is on an irrational place. -/
theorem spentSees (hp : Function.Injective p) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z) (si : SixGoalComeBackSpent (p e) (p f) (p z) (p i)) :
    SixGoalComeBackTwo p e f z ∧ (∃ i, (i ≠ e ∧ i ≠ f ∧ i ≠ z) ∧ SixGoalComeBackNear (p e) (p f) (p z) (p i) ∧ ¬ FiveSingleBlindRat (p e) (p f) (p i)) ∨
      ∃ h, (h ≠ e ∧ h ≠ f ∧ h ≠ z) ∧ SixGoalComeBackSpent (p e) (p f) (p z) (p h) ∧ SeesOpaque p h z ∧
        (h = i ∨ (h ≠ i ∧ SixGoalComeBackNear (p e) (p f) (p z) (p h) ∧ turn (p z) (p h) (p i) = 0)) := by
  by_cases sz : SeesOpaque p i z
  · exact Or.inr ⟨i, hi, si, sz, Or.inl rfl⟩
  obtain ⟨ni, h, hh, hi', nh, l⟩ := S.hidden hp hi.1 hi.2.1 hi.2.2 sz
  have ri := (si.resolve_right fun h => ni h.1).2
  by_cases rh : FiveSingleBlindRat (p e) (p f) (p h)
  swap
  · exact Or.inl ⟨Or.inl ⟨h, hh, nh, rh⟩, h, hh, nh, rh⟩
  refine Or.inr ⟨h, hh, Or.inr ⟨nh, fun Y cY Yh t => ?_⟩, ?_, Or.inr ⟨hi', nh, l⟩⟩
  · rw [← sixGoalComeBack_twoPlaces S.pos (S.on h hh.1 hh.2.1 hh.2.2) (S.on i hi.1 hi.2.1 hi.2.2) cY S.out (hp.ne hi') Yh.symm l t]; exact ri
  · by_contra hn
    exact (S.hidden hp hh.1 hh.2.1 hh.2.2 hn).1 nh

/-- A spent robot that sees `z` is spent after the round, or near on an irrational place. -/
theorem spentStays (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z) (si : SixGoalComeBackSpent (p e) (p f) (p z) (p i)) (sz : SeesOpaque p i z) :
    (SixGoalComeBackNear (p e) (p f) (p z) (step5 χ n m col τ s p i) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p i)) ∨ SixGoalComeBackSpent (p e) (p f) (p z) (step5 χ n m col τ s p i) := by
  rcases S.seesMove (col := col) (τ := τ) hχ hp hs hi.1 hi.2.1 hi.2.2 sz with r | ⟨-, -, r, -⟩
  · rw [r]; exact Or.inr si
  · by_cases ni : SixGoalComeBackNear (p e) (p f) (p z) (step5 χ n m col τ s p i)
    · exact Or.inl ⟨ni, r⟩
    · exact Or.inr (Or.inl ⟨ni, r⟩)

/-- Two spent robots that see `z`, not on one line with it, do not come to such a line with the near one, `i`, on a rational place. -/
theorem notMatched (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hi : i ≠ e ∧ i ≠ f ∧ i ≠ z) (hj : j ≠ e ∧ j ≠ f ∧ j ≠ z)
    (sj : SixGoalComeBackSpent (p e) (p f) (p z) (p j)) (zi : SeesOpaque p i z) (zj : SeesOpaque p j z) (un : turn (p z) (p i) (p j) ≠ 0) (ne : step5 χ n m col τ s p i ≠ step5 χ n m col τ s p j)
    (ni : SixGoalComeBackNear (p e) (p f) (p z) (step5 χ n m col τ s p i))
    (l : turn (p z) (step5 χ n m col τ s p i) (step5 χ n m col τ s p j) = 0) : ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p i) := by
  rcases S.seesMove (col := col) (τ := τ) hχ hp hs hi.1 hi.2.1 hi.2.2 zi with r | ⟨-, -, r, -⟩
  swap
  · exact r
  rw [r] at ni l ne
  rcases S.seesMove (col := col) (τ := τ) hχ hp hs hj.1 hj.2.1 hj.2.2 zj with r' | ⟨M, C, -, K⟩
  · rw [r'] at l; exact absurd l un
  exfalso
  have nj0 : SixGoalComeBackNear (p e) (p f) (p z) (p j) := by
    rcases K with K | K
    · by_contra h; exact (sj.resolve_right fun h' => h h'.1).2 K
    · exact K.1
  have ci := S.on i hi.1 hi.2.1 hi.2.2
  have cj := S.on j hj.1 hj.2.1 hj.2.2
  have li := S.pair.low i hi.1 hi.2.1
  have lj := S.pair.low j hj.1 hj.2.1
  exact sixGoalComeBack_notBehind S.pos ci cj C li lj M.low ni nj0 ne l (M.short i fun h => un (by rw [sixGoalUnseen_column ci cj li lj h]; unfold turn; ring))

/-- **Two spent stay**, for every choice, for every number of robots, while `z` and the ends rest. -/
theorem twoNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (U : SixGoalComeBackTwo p e f z) (es : q = step5 χ n m col τ s p) (hq : Function.Injective q) (ee : q e = p e) (ef : q f = p f)
    (ez : q z = p z) : SixGoalComeBackTwo q e f z := by
  have near : ∀ i, (i ≠ e ∧ i ≠ f ∧ i ≠ z) → SixGoalComeBackNear (p e) (p f) (p z) (p i) → ¬ FiveSingleBlindRat (p e) (p f) (p i) → SixGoalComeBackTwo q e f z := fun i hi ni ri => by
    refine Or.inl ⟨i, hi, ?_⟩
    rw [ee, ef, ez, es]
    have sz : SeesOpaque p i z := by by_contra hn; exact (S.hidden hp hi.1 hi.2.1 hi.2.2 hn).1 ni
    rcases S.seesMove (col := col) (τ := τ) hχ hp hs hi.1 hi.2.1 hi.2.2 sz with r | ⟨-, -, r, K⟩
    · rw [r]; exact ⟨ni, ri⟩
    · exact ⟨(K.resolve_left ri).2, r⟩
  rcases U with ⟨i, hi, ni, ri⟩ | ⟨i, j, hi, hj, si, sj, un⟩
  · exact near i hi ni ri
  have ij : i ≠ j := fun h => un (by rw [h]; unfold turn; ring)
  have sw : ∀ {X Y : P}, turn (p z) X Y = 0 → turn (p z) Y X = 0 := fun h => by unfold turn at h ⊢; linarith
  rcases S.spentSees hp hi si with ⟨-, k, hk, nk, rk⟩ | ⟨i', hi', si', zi', Ki⟩
  · exact near k hk nk rk
  rcases S.spentSees hp hj sj with ⟨-, k, hk, nk, rk⟩ | ⟨j', hj', sj', zj', Kj⟩
  · exact near k hk nk rk
  have on := fun k (hk : k ≠ e ∧ k ≠ f ∧ k ≠ z) => S.on k hk.1 hk.2.1 hk.2.2
  have un' : turn (p z) (p i') (p j') ≠ 0 := by
    have two : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → k ≠ i → k ≠ j → turn (p z) (p k) (p i) = 0 → turn (p z) (p k) (p j) = 0 → False := fun k hk ki kj l1 l2 =>
      ij (hp (sixGoalComeBack_twoPlaces S.pos (on k hk) (on i hi) (on j hj) S.out (hp.ne ki) (hp.ne kj) l1 l2))
    rcases Ki with rfl | ⟨i1, i2, i3⟩ <;> rcases Kj with rfl | ⟨j1, j2, j3⟩
    · exact un
    · intro l
      by_cases h : j' = i'
      · rw [h] at j3; exact un j3
      · exact two j' hj' h j1 (sw l) j3
    · intro l
      by_cases h : i' = j'
      · rw [h] at i3; exact un (sw i3)
      · exact two i' hi' i1 h i3 l
    · intro l
      by_cases h : i' = j'
      · rw [← h] at j3 j1; exact two i' hi' i1 j1 i3 j3
      · rcases sixGoalComeBack_oneNear S.pos (on i' hi') (on j' hj') S.out (hp.ne h) l with h | h
        exacts [h.2 j2, h.1 i2]
  have nq : i' ≠ j' := fun h => un' (by rw [h]; unfold turn; ring)
  have ne : step5 χ n m col τ s p i' ≠ step5 χ n m col τ s p j' := by rw [← es]; exact hq.ne nq
  have cq : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → SeesOpaque p k z → OnCirc (p e) (p f) (step5 χ n m col τ s p k) := fun k hk zk => by
    rcases S.seesMove (col := col) (τ := τ) hχ hp hs hk.1 hk.2.1 hk.2.2 zk with r | r
    · rw [r]; exact on k hk
    · exact r.2.1
  unfold SixGoalComeBackTwo
  rw [ee, ef, ez, es]
  rcases S.spentStays (col := col) (τ := τ) hχ hp hs hi' si' zi' with h | hi2
  · exact Or.inl ⟨i', hi', h⟩
  rcases S.spentStays (col := col) (τ := τ) hχ hp hs hj' sj' zj' with h | hj2
  · exact Or.inl ⟨j', hj', h⟩
  by_cases l : turn (p z) (step5 χ n m col τ s p i') (step5 χ n m col τ s p j') = 0
  swap
  · exact Or.inr ⟨i', j', hi', hj', hi2, hj2, l⟩
  left
  rcases sixGoalComeBack_oneNear S.pos (cq i' hi' zi') (cq j' hj' zj') S.out ne l with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ⟨i', hi', h1, S.notMatched hχ hp hs hi' hj' sj' zi' zj' un' ne h1 l⟩
  · exact ⟨j', hj', h2, S.notMatched hχ hp hs hj' hi' si' zj' zi' (fun h => un' (sw h)) ne.symm h2 (sw l)⟩

/-- **With two spent robots nobody goes inside**, for every choice and all colours: four robots between the ends. -/
theorem onNext (four : (fiveQuietInner e f).card ≤ 4) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (U : SixGoalComeBackTwo p e f z) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) :
    OnCirc (p e) (p f) (step5 χ n m col τ s p j) := by
  have cj := S.on j je jf jz
  by_cases sz : SeesOpaque p j z
  · rcases S.seesMove (col := col) (τ := τ) hχ hp hs je jf jz sz with r | r
    · rw [r]; exact cj
    · exact r.2.1
  obtain ⟨nj, h, hh, hj, nh, l⟩ := S.hidden hp je jf jz sz
  obtain ⟨sje, sjf⟩ := S.seesEnds hp je jf jz
  rcases sixGoalComeBack_diveRat (χ := χ) (col := col) (τ := τ) hp S.pair hs je jf sje sjf cj (fun w we wf _ sw => S.on w we wf fun h => sz (h ▸ sw)) with r | r | ⟨rj, ra⟩
  · rw [r]; exact cj
  · exact r
  exfalso
  have rat : ∀ k, (k ≠ e ∧ k ≠ f ∧ k ≠ z) → FiveSingleBlindRat (p e) (p f) (p k) := fun k hk => by
    by_cases kj : k = j
    · rw [kj]; exact rj
    · exact ra k hk.1 hk.2.1 kj (S.seesDisc hp je jf jz kj (le_of_eq (S.on k hk.1 hk.2.1 hk.2.2)))
  rcases U with ⟨i, hi, -, ri⟩ | ⟨i, k, hi, hk, si, sk, un⟩
  · exact ri (rat i hi)
  have ik : i ≠ k := fun h => un (by rw [h]; unfold turn; ring)
  have key : ∀ i, (i ≠ e ∧ i ≠ f ∧ i ≠ z) → SixGoalComeBackSpent (p e) (p f) (p z) (p i) → i ≠ j ∧ i ≠ h := fun i hi si => by
    obtain ⟨ni, K⟩ := si.resolve_left fun h => h.2 (rat i hi)
    refine ⟨fun h => nj (h ▸ ni), fun h' => ?_⟩
    rw [h'] at K
    exact K (p j) cj (hp.ne hj.symm) l rj
  obtain ⟨ij, ih⟩ := key i hi si
  obtain ⟨kj, kh⟩ := key k hk sk
  have h5 : ({z, h, j, i, k} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair ik]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ij.symm, kj.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hj, ih.symm, kh.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hh.2.2.symm, jz.symm, hi.2.2.symm, hk.2.2.symm⟩
  have h6 : ({z, h, j, i, k} : Finset (Fin n)) ⊆ fiveQuietInner e f := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine fiveQuiet_inner.2 ?_
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [S.zi, ⟨hh.1, hh.2.1⟩, ⟨je, jf⟩, ⟨hi.1, hi.2.1⟩, ⟨hk.1, hk.2.1⟩]
  have := Finset.card_le_card h6
  omega

end SixGoalComeBackOne

end Three

section ThreeRun

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b i j k z : Fin n} {t u T : ℕ}

theorem sixGoalComeBack_threeRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (restz : ∀ r, u ≤ r → r ≤ T → c r z = c u z) (S : SixGoalComeBackOne (-1) (c u) a b z) (U : SixGoalComeBackTwo (c u) a b z) (ut : u ≤ t) (tT : t ≤ T) :
    SixGoalComeBackOne (-1) (c t) a b z ∧ SixGoalComeBackTwo (c t) a b z := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr S.pair rest
  induction t, ut using Nat.le_induction with
  | base => exact ⟨S, U⟩
  | succ t ut ih =>
    obtain ⟨S', U'⟩ := ih (by omega)
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t ut (by omega)
    have ez : c (t + 1) z = c t z := (restz (t + 1) (by omega) tT).trans (restz t ut (by omega)).symm
    refine ⟨⟨pr (t + 1) (by omega) tT, S.zi, by rw [ee, ef, ez]; exact S'.out, fun j je jf jz => ?_⟩, S'.twoNext hχ (hr.inj t) hs U' es (hr.inj (t + 1)) ee ef ez⟩
    rw [ee, ef, es]; exact S'.onNext four.le hχ (hr.inj t) hs U' je jf jz

/-- **No dive after two robots are on irrational places**, for every choice and all colours: four robots between the ends; in the round `u` one of them, `z`, is outside the disc, the three others are on the circle, and two of these, `i`
and `j`, are on irrational places.  As long as the ends and `z` rest, the three others stay on the circle, whatever they see. -/
theorem sixGoalComeBack_noDive (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (restz : ∀ r, u ≤ r → r ≤ T → c r z = c u z) (out : ¬ InDisc (c u a) (c u b) (c u z)) (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c u a) (c u b) (c u k))
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (iz : i ≠ z) (jz : j ≠ z) (ij : i ≠ j) (ri : ¬ FiveSingleBlindRat (c u a) (c u b) (c u i)) (rj : ¬ FiveSingleBlindRat (c u a) (c u b) (c u j))
    (ut : u ≤ t) (tT : t ≤ T) : (∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k)) ∧ ∀ v, ¬ SixGoalReturnsLoose (c t) a b v := by
  obtain ⟨i1, i2⟩ := fiveQuiet_inner.1 hi
  obtain ⟨j1, j2⟩ := fiveQuiet_inner.1 hj
  have S : SixGoalComeBackOne (-1) (c u) a b z := ⟨H, fiveQuiet_inner.1 hz, out, fun k k1 k2 kz => on k (fiveQuiet_inner.2 ⟨k1, k2⟩) kz⟩
  obtain ⟨S', -⟩ := sixGoalComeBack_threeRun hχ hr four rest restz S (S.start (hr.inj u) ⟨i1, i2, iz⟩ ⟨j1, j2, jz⟩ ij ri rj) ut tT
  exact ⟨fun k hk kz => S'.on k (fiveQuiet_inner.1 hk).1 (fiveQuiet_inner.1 hk).2 kz, S'.noLoose⟩

/-- **When somebody dives, at most one robot of the circle was on an irrational place at any time before**, for every choice and all colours: the ends and `z`, outside, rest from `u` to `T`, and
in the round `T` somebody is strictly inside.  Then in every round `t` of this time in which the three others are on the circle, at most one of them is on an irrational place. -/
theorem sixGoalComeBack_beforeDive (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hz : z ∈ fiveQuietInner a b) (restz : ∀ r, u ≤ r → r ≤ T → c r z = c u z) (out : ¬ InDisc (c u a) (c u b) (c u z)) (hv : ∃ v, SixGoalReturnsLoose (c T) a b v) (ut : u ≤ t) (tT : t ≤ T)
    (on : ∀ k ∈ fiveQuietInner a b, k ≠ z → OnCirc (c t a) (c t b) (c t k))
    (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (iz : i ≠ z) (jz : j ≠ z) (ri : ¬ FiveSingleBlindRat (c t a) (c t b) (c t i)) (rj : ¬ FiveSingleBlindRat (c t a) (c t b) (c t j)) : i = j := by
  by_contra ij
  obtain ⟨v, hv⟩ := hv
  have rt := rest t ut tT
  have zt := restz t ut tT
  exact (sixGoalComeBack_noDive (u := t) (T := T) (t := T) hχ hr four ((sixGoalComeBack_window hχ hr H rest).1 t ut tT)
    (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans rt.1.symm, (rest r (by omega) a2).2.trans rt.2.symm⟩) hz (fun r a1 a2 => (restz r (by omega) a2).trans zt.symm) (by rw [rt.1, rt.2, zt]; exact out) on hi hj iz jz ij ri rj tT
    le_rfl).2 v hv

end ThreeRun

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
