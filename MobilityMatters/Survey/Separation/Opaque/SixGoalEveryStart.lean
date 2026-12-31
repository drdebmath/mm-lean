module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, ways into the disc from every start

Hub task #7652 (continues #7644), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the
step from the circle into the disc, here called a dive, is our version of stage 5).

**For every choice and all colours, so also for ends of one colour and a second colour in the team: from EVERY start each of the four robots between the ends comes into the disc at most five times while the ends rest, and moves at most 96
times outside the disc.**  Nothing is asked of the places of the four robots at the start, of the colours, or of the run after the start, except that the ends rest.  These are the bounds of `sixGoalComeBack_threeIns` and `_outAll` without
`SixGoalComeBackPlain`, with other constants.  With `SixGoalAnyStart` this closes the two starts that were open: somebody strictly inside, and all four on the circle.  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`: the rounds in which
the ends move, and the moves inside the disc, are not counted here.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, and every robot has its view as it is or turned over (`s i = ±1`).  "The circle" is the circle over the ends, "the disc" its closed disc.
"Between the ends": every robot but the ends.  "Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside the disc.  "Rational" is `FiveSingleBlindRat`: the angle of the place on the circle is a rational multiple of `π`.
"Dive": on the circle in a round and loose after it.  "Blind": in the disc and sees neither end.  "Window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `u` (the ends are level, all others
strictly lower and between their columns), and the ends rest from `u` to `T`.  "Shape" (`SixGoalSecondShape`): the places of the four before a move of the outside robot `z`; the columns are in the order `k`, `z`, `h`, `g`, and `g`, `k` are
level and are the ends of the view of `z`.  "Ways in" of `j` from `u` to `T`: the rounds `r` with `u ≤ r < T` in which `j` is outside the disc and in it in the round `r + 1` (`sixGoalComeBackIns`).

## The kinds of start

Of the four robots between the ends let `O` be outside the disc, `C` on the circle and `L` loose, `O + C + L = 4`.

| start | ways in of each robot while the ends rest, for all colours | source |
|---|---|---|
| any | at most five | PROVED here, `sixGoalEveryStart_ins` |
| any, and in every round before the last one somebody is loose | at most four | PROVED here, `sixGoalEveryStart_insideIns` |
| `C = 4` | at most one, and none before a round with somebody outside and nobody loose | PROVED here, `sixGoalEveryStart_circleIns`, `sixGoalEveryStart_calm` |
| `L = 0`, `O ≥ 1` | at most one | PROVED in `SixGoalAnyStart`, `sixGoalAnyStart_oneIn` |

## Status

| source | Lean name | status |
|---|---|---|
| **at most five ways in for each robot, from any start** | `sixGoalEveryStart_ins` | PROVED, hypotheses: Window; `j` is between the ends |
| **at most 96 moves of one robot outside, from any start** | `sixGoalEveryStart_outMoves` | PROVED, hypotheses: Window; `j` is between the ends; `u ≤ T` |
| **at most four ways in while somebody is loose** | `sixGoalEveryStart_insideIns` | PROVED, hypotheses: Window; in every round `r` with `u ≤ r < T` somebody is loose; `j` is between the ends |
| **at most one way in from all four on the circle** | `sixGoalEveryStart_circleIns` | PROVED, hypotheses: Window; all four are on the circle in the round `u`; `j` is between the ends |
| no way in up to `t`, and the state in the round `t` | `sixGoalEveryStart_calm` | PROVED, hypotheses: those of `_circleIns`, `u ≤ t ≤ T`, and in every round from `u` to before `t` somebody is loose or all four are in the disc |
| `FiveCircleFlagGoal χ 6 K` | no name | OPEN for every `K` |
| **after a way in the state is Row, Guard or Held** | `sixGoalEveryStart_wayIn` | PROVED, hypotheses: Shape for the step of `z`, `Chooser χ`, Round, `Pair` after the round, the ends rest, `z` is in the disc after it |
| Row for all colours (`SixGoalEveryStartRow`): who has a reason to sink, the moves, and Row stays | `SixGoalEveryStartRow.kReason`, `.zReason`, `.kGo`, `.zMove'`, `.half`, `.next'`, `.firm'`, `.zIn` | PROVED, hypotheses: Row; `.kGo`, `.zMove'`, `.half`, `.next'`: `Chooser χ`, Round, somebody is loose; `.kGo`: a stop for `k` on a rational place; `.half`, `.next'`: the ends rest and the moves of `k` (and `g`); `.next'`: `Pair` after the round; `.firm'`: `k` and `g` are on no rational place of the circle; `.zIn`: `Chooser χ`, Round, `z` comes in |
| Guard: the moves, the next state, one way in for each robot | `SixGoalEveryStartGuard.gStop`, `.moves`, `.ngNext`, `.next`, `.spent` | PROVED, hypotheses: Guard; but for `.gStop` also `Chooser χ`, Round, somebody is loose; `.ngNext`, `.next`, `.spent`: the ends rest; `.ngNext`: `g` rests; `.next`: `Pair` after the round; `.spent`: `j` is between the ends.  `.gStop` does not assume distinct positions: it says that `g` has a stop, or that the positions are not distinct (`¬ Function.Injective p`) |
| Held: the next state, nobody comes in | `SixGoalEveryStartHeld.zD`, `.hD`, `.gSees`, `.gStop`, `.next`, `.noIn` | PROVED, hypotheses: Held; `.gSees`, `.gStop`: distinct positions; `.next`, `.noIn`: `Chooser χ`, Round, somebody is loose, the ends rest; `.next`: `Pair` after the round; `.noIn`: `j` is between the ends and outside |
| ways in from Guard and Held | `sixGoalEveryStart_guardRun`, `_guardIns`, `_bothIns`, `_heldIns` | PROVED, hypotheses: `Chooser χ`, `Run`, the state in the round `u`, `u ≤ T`, `Pair` in all rounds, the ends rest, somebody is loose in every round before `T`, `j` is between the ends |
| counting ways in over a window | `sixGoalEveryStart_insAdd`, `_insOne`, `_insNone`, `_insSwap` | PROVED, hypotheses: `_insNone`: `j` does not come in in the round; `_insSwap`: `Pair` in all rounds; the others none |
| a dive with somebody off the circle in sight needs rational places | `sixGoalEveryStart_diveFrame`, `sixGoalEveryStart_diveRat` | PROVED, hypotheses: `Chooser χ`, Round and `Pair` (or the frame of the robot), the robot is on the circle, sees both ends and somebody off the circle |
| the steps of a robot of the circle and of a loose one without a reason to sink | `sixGoalEveryStart_circ`, `sixGoalEveryStart_loose` | PROVED, hypotheses: `Chooser χ`, Round, `Pair`, the robot sees an end; `_circ`: somebody is loose, and a stop (`SixGoalEveryStartStop`) if its place is rational |
| Shape from the order of the columns; where the newcomer ends | `sixGoalEveryStart_shape`, `sixGoalEveryStart_offOwn` | PROVED, hypotheses: `Chooser χ`, Round, `z` is outside and moves; `_shape`: `SixGoalComeBackLine` with one colour; `_offOwn`: Shape, `z` comes in |
| small facts on steps and places | `sixGoalEveryStart_irrSwap`, `_deep`, `_low`, `_deepOn`, `SixGoalEveryStartStop.swap`, `SixGoalEveryStartGo.at`, `.firm`, `.near` | PROVED, hypotheses in the statements |
| **how far a loose robot sinks** | `sixGoalEveryStart_sinkFrame`, `sixGoalEveryStart_sink`, `sixGoalEveryStart_inStrip`, `sixGoalEveryStart_inNum` | PROVED, hypotheses: `Chooser χ`, Round and `Pair` (or the frame), the robot is in the disc and off the circle and sees both ends; `_sink`: it moves; `_inStrip`: `2 ≤ m`, the robot is in the strip, another column has a robot at most `8 / (5 m)` radii from the middle; `_inNum`: numbers only |
| **where a dive ends** | `sixGoalEveryStart_diveEnd`, `sixGoalEveryStart_diveTo`, `sixGoalEveryStart_goodOf`, `sixGoalEveryStart_parts` | PROVED, hypotheses: as for `_diveRat`; `_goodOf`: `Pair`, `2 ≤ m`, the three estimates of `_diveTo`; `_parts`: `2 ≤ m` |
| **the first round with a dive**, from all four on the circle | `sixGoalEveryStart_first`, `sixGoalEveryStart_firstOne`, `sixGoalEveryStart_firstFrame`, `sixGoalEveryStart_unled`, `sixGoalEveryStart_diveAway`, `sixGoalEveryStart_gridFlip`, `sixGoalEveryStart_gridAny`, `sixGoalEveryStart_seesAll` | PROVED, hypotheses: Round and `Pair` (or the frame), all four are on the circle; `_first`: `Chooser χ`, one robot is off the circle after the round; `_unled`: the command is a dive; `_grid…`: `SixGoalEveryStartGrid` in one frame |
| **the long step of a blind robot** | `sixGoalEveryStart_lowFrame`, `sixGoalEveryStart_longLow`, `sixGoalEveryStart_blindIn`, `sixGoalEveryStart_weirdY`, `SixGoalEveryStartWeird.flip` | PROVED, hypotheses: distinct positions, only robots of the circle over the ends of the view in sight (`_lowFrame`, `_longLow`); `_blindIn`: Four, `Chooser χ`, Round, `2 ≤ m`, both extreme robots where dives end, the robot is in the disc and sees neither end; `_weirdY`: Four, the long step |
| who is blind and moves | `sixGoalEveryStart_blind`, `sixGoalEveryStart_blindOn`, `sixGoalEveryStart_noBlind`, `sixGoalEveryStart_hidCirc`, `sixGoalEveryStart_sameHid` | PROVED, hypotheses: Four, `Chooser χ`, Round, the robot is in the disc, sees neither end and moves; `_blindOn`, `_noBlind`: it is between the columns of the extreme robots, one of which is on the circle; `_hidCirc`, `_sameHid`: hiders in the statements |
| **a step from outside** needs level extreme robots | `sixGoalEveryStart_outMover` | PROVED, hypotheses: Four, `Chooser χ`, Round, the other two are strictly between two extreme columns, the robot is outside and moves |
| extreme robots see an end and have no reason to sink | `sixGoalEveryStart_ext`, `sixGoalEveryStart_colExt`, `sixGoalEveryStart_exts` | PROVED, hypotheses: `Pair`, distinct positions, the order of the columns, the robot is in the disc |
| irrational places | `sixGoalEveryStart_irrRest`, `SixGoalEveryStartRound.irr` | PROVED, hypotheses: `Chooser χ`, Round, `Pair`, somebody is loose, the robot sees an end; `_irrRest`: all four are in the disc |
| one round with resting ends (`SixGoalEveryStartRound`) | `SixGoalEveryStartRound.at'`, `.quiet`, `.quietNear`, `.good`, `.strip` | PROVED, hypotheses: the round, and what is in the statements |
| state One | `SixGoalEveryStartOne.flip`, `.other`, `.apart`, `.wide`, `.xSees`, `.step`, `.next` | PROVED, hypotheses: One; `.step`, `.next`: the round, `2 ≤ m`, somebody is loose |
| state Two | `SixGoalEveryStartTwo.flip`, `.other`, `.moveG`, `.nearG`, `.stateG`, `.moveX`, `.seesY`, `.past`, `.next`, `.noIn` | PROVED, hypotheses: Two; `.next`, `.noIn`: the round, `2 ≤ m`; `.past`: also the long step past `k` |
| state Side | `SixGoalEveryStartSide.other`, `.dg`, `.offLev`, `.nearX`, `.noIn`, `.next` | PROVED, hypotheses: Side; `.noIn`: the round, `2 ≤ m`; `.next`, `.nearX`: also somebody is loose |
| state Past | `SixGoalEveryStartPast.order`, `.kg`, `.kSees`, `.ySees`, `.yReason`, `.gEnd`, `.xSees`, `.next` | PROVED, hypotheses: Past; `.next`: the round, `2 ≤ m`, somebody is loose |
| the four states together | `sixGoalEveryStart_put`, `sixGoalEveryStart_sorted`, `sixGoalEveryStart_begin`, `SixGoalEveryStartAny.round` | PROVED, hypotheses: `_sorted`: four robots between the ends in different columns; `_begin`: four robots between the ends, the round, all four on the circle, distinct positions after it; `.round`: a state, the round, `2 ≤ m`, somebody is loose |
| names, columns, estimates | `SixGoalEveryStartFour.flip`, `.other`, `.swap`, `.at'`, `SixGoalEveryStartCol.symm`, `.side`, `.next`, `.ne`, `sixGoalEveryStart_colOf`, `_looseAt`, `_irrAt`, `SixGoalEveryStartStrip.at`, `.wide`, `SixGoalEveryStartGood.at`, `sixGoalEveryStart_w`, `_pos`, `_strict`, `_overGood`, `_offLevel`, `_smallDisc`, `_tieNum`, `_deepNum`, `_sinkNum` | PROVED, hypotheses in the statements |

"Four" (`SixGoalEveryStartFour`): `Pair`, and the four robots between the ends by name, `k`, `x`, `y`, `g`.

## The mirrored case

The bounds are stated for `Pair (-1)`, the end `a` on the left.  This is no loss: a `Pair 1` with the ends `a`, `b` is a `Pair (-1)` with the ends `b`, `a` (`Pair.swap`), and the disc is the same.

## The argument

Let `m` be the number of colours of the model, `R` the radius of the disc and `w = 4 / (5 m)`; depth is measured from the line of the ends, in radii.  A dive needs `m ≥ 2`, and `1 - 1/m = 1 - 5w/4`.

*While somebody is loose* (`sixGoalEveryStart_insideIns`).  `SixGoalComeBack` proves at most two ways in from Row, but Row there needs `k` and `g` off the rational places of the circle, because of dives.  A robot that sees somebody off the
circle dives only if its own place and all places of the circle in its sight are rational, and only if everybody it sees off the circle is not deep.  After any way in, `k` or `g` can be on a rational place, but not both.  Either a robot next
to it stops its dives (Guard), then each robot comes in at most once until the state is Row; or nobody comes in until the state is Row or Guard or nobody is loose (Held).  So there are at most three ways in after the first one.

*From all four on the circle* (`sixGoalEveryStart_calm`).  A way in starts on the circle over the two extreme robots `k`, `g`, which are level.  If both are where dives end, at most `1 - 5w/4` deep and `37w/32` from the middle column, this small
circle is strictly inside the big one (`_overGood`), so nobody outside is on it.  If both are on the big circle, nobody comes in either (`sixGoalAnyStart_notBoth`).  So only a level pair of the two kinds is dangerous.  It does not arise:

* One: nobody is outside, all are near the middle column.  A first dive is commanded only by a grid without leaders, so all four robots are nearer than `w` to the middle column, and a robot that goes far goes to a low place.  A robot sinks
  only between two level loose robots, one of them extreme, so it stays in the disc.
* Two: both extreme robots are where dives end.  They rest or go to irrational places of the circle, still in the strip.  Only here a blind robot `x` between them can make a long step, on the circle over `k`, `g`.
* Side: `k` is on an irrational place of the circle, and `g` is so or is where a dive ends.  Then `k` is not level with `g`: in the strip it is deeper; and it leaves its place only if a robot outside hides an end from it, at most once for each
  such robot, the second time in sight of `g`, with which it does not become level.
* Past: `x` made the long step while `k` went to the circle, and is in the column of `k` or beyond it.  Then all four stay in the disc: `y` has no reason to sink, and `x` sinks only in the column of `k`, above `k`.

*Together.*  Up to the first round with nobody loose there are at most four ways in.  In this round somebody is outside, then there is at most one more (`sixGoalAnyStart_oneIn`), or all four are on the circle, then there is none until a round
with nobody loose and somebody outside, and at most one after it.  The moves outside are bounded by the ways in (`sixGoalComeBack_outByIns`): `16 · 5 + 16 = 96`.

## What is not covered

* A round in which the ends move, and so any bound over a whole run; `FiveCircleFlagGoal χ 6 K` for every `K`; Departure and Goal3 are not concluded.
* A bound on the number of dives, on the time a robot stays loose, and on the moves inside the disc.
* That the bounds five and 96 are reached; they are not meant to be sharp.
* Other numbers of robots between the ends than four; fairness is not used.
* The algorithm as printed.

Nothing here rests on a computation, and no search was made; all rows marked PROVED are proofs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart

noncomputable section

open Classical
section Frame

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- **A dive with somebody in sight off the circle needs rational places**, in the frame of the robot and for every choice: a robot of the circle rests or goes to a place of the circle; or it and all robots of the circle in sight between the ends are on rational places. -/
theorem sixGoalEveryStart_diveFrame {q : Config n} {a b : Fin n} (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (lo : ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ i ∧ SeesOpaque q i v ∧ ¬ OnCirc (q a) (q b) (q v)) (low : ∀ v, v ≠ a → v ≠ b → q v 1 < q a 1) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨
      OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) ∨
        (FiveSingleBlindRat (q a) (q b) (q i) ∧ ∀ w, w ≠ a → w ≠ b → w ≠ i → SeesOpaque q i w → OnCirc (q a) (q b) (q w) → FiveSingleBlindRat (q a) (q b) (q w)) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have slide := (fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1
  obtain ⟨v, va, vb, vi, sv, nv⟩ := lo
  have mv : q v ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨v, vi, sv, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X, midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X := ⟨_, rfl⟩
  rw [eX]
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at eX
  by_cases c1 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c1] at eX; exact Or.inl eX.symm
  rw [ite_eq_right c1, ite_eq_left hC] at eX
  unfold circleRule5By at eX
  by_cases d1 : (∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y) ∨ (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))
  swap
  · rw [ite_eq_right d1] at eX
    split_ifs at eX
    · rw [← eX]; exact Or.inr (Or.inl slide)
    · exact Or.inl eX.symm
    · rw [← eX]; exact Or.inr (Or.inl slide)
    · exact Or.inl eX.symm
  rw [ite_eq_left d1] at eX
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact Or.inl eX.symm
  | project =>
    rcases d1 with d | ⟨-, hL⟩
    · exact absurd ⟨mv, fun h => va (hq h), fun h => vb (hq h), low v va vb, nv⟩ (d (q v))
    · exact absurd h (fiveSingleBlind_project hL)
  | go u =>
    exfalso
    rcases long_circ (globalView col q i) hab (not_exists.1 (not_or.1 c1).2) d1 h _ mv with e | e | e
    · exact va (hq e)
    · exact vb (hq e)
    · exact nv e.1
  | jump r =>
    obtain ⟨hL', hU, -⟩ := act3_jump h
    have en : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (chart (viewAt (q a) (q b) (q i) (globalView col q i))).n := (chart_n hm).symm
    have ec : ∀ y, cp (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (q a) (q b) y = bend (unwarp (viewAt (q a) (q b) (q i) (globalView col q i))) (Program.unit (q a) (q b) y) :=
      fun y => (cp_num en _ _ y).symm
    refine Or.inr (Or.inr ⟨?_, fun w wa wb wi sw cw => ?_⟩)
    · obtain ⟨⟨h1, h2⟩, -⟩ := hU
      have h3 := hL'.1.1.2.2 h1 h2
      refine sixGoalUnseen_rat (E := chart (viewAt (q a) (q b) (q i) (globalView col q i))) hm ?_ (Or.inl ?_)
      · rw [ec]; exact h1
      · rw [ec]; exact h3
    · have hw : OnCirc (q a) (q b) (q w) ∧ q w 1 < q a 1 := ⟨cw, low w wa wb⟩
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

end Frame

section Plane

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k u v w z : Fin n}

/-- The same in the plane. -/
theorem sixGoalEveryStart_diveRat (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j))
    (lo : ∃ v, v ≠ e ∧ v ≠ f ∧ v ≠ j ∧ SeesOpaque p j v ∧ ¬ OnCirc (p e) (p f) (p v)) : step5 χ n m col τ s p j = p j ∨ OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨
      (FiveSingleBlindRat (p e) (p f) (p j) ∧ ∀ w, w ≠ e → w ≠ f → w ≠ j → SeesOpaque p j w → OnCirc (p e) (p f) (p w) → FiveSingleBlindRat (p e) (p f) (p w)) := by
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
  have M := (sixGoalEveryStart_diveFrame (χ := χ) (col := col) (Fin.pos (col j)) hχ hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 hC) (by
    obtain ⟨v, ve, vf, vj, sw, nv⟩ := lo
    refine ⟨v, ?_, ?_, vj, (sv v).2 sw, fun h => nv ((cv _).1 h)⟩
    · rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
    · rcases hAB with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption)
    low).resolve_left (by
      rw [← hr]; intro h; refine hj ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  refine M.imp (cv _).1 fun h => ⟨(rv _).1 h.1, fun w we wf wj sw cw => (rv _).1 (h.2 w ?_ ?_ wj ((sv w).2 sw) ((cv _).2 cw))⟩
  · rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
  · rcases hAB with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption

/-- **`j` rests or goes** to an irrational place of the circle, by a short step, and it was in the disc. -/
def SixGoalEveryStartGo (p : Config n) (e f j : Fin n) (x : P) : Prop :=
  x = p j ∨ (FiveQuietMove p e f j x ∧ OnCirc (p e) (p f) x ∧ ¬ FiveSingleBlindRat (p e) (p f) x)

/-- **Somebody in sight of `j` stops a dive**: a robot outside, or on an irrational place of the circle, or strictly inside and deep. -/
def SixGoalEveryStartStop (m : ℕ) (p : Config n) (e f j : Fin n) : Prop :=
  ∃ u, u ≠ j ∧ (u ≠ e ∧ u ≠ f) ∧ SeesOpaque p j u ∧ (¬ InDisc (p e) (p f) (p u) ∨ SixGoalCircleIrr p e f u ∨
    (¬ OnCirc (p e) (p f) (p u) ∧ (2 ≤ m → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → (1 - 1 / m) * radius (p e) (p f) < p e 1 - p u 1)))

theorem sixGoalEveryStart_irrSwap (l : p e 1 = p f 1) (h : SixGoalCircleIrr p e f j) : SixGoalCircleIrr p f e j :=
  ⟨(fiveEndlessRun_circ_swap l).1 h.1, fun h' => h.2 ((fiveQuiet_rat_swap l).2 h')⟩

/-- A robot of the circle near the middle column is deep, and so is whoever is not higher. -/
theorem sixGoalEveryStart_deep (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j)) (m2 : 2 ≤ m) (hj : |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f)) :
    (1 - 1 / m) * radius (p e) (p f) < p e 1 - p j 1 := by
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have w0 : (0 : ℝ) < 4 / 5 / m := by positivity
  have w1 : (4 : ℝ) / 5 / m ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have wm : (1 : ℝ) - 5 / 4 * (4 / 5 / m) = 1 - 1 / m := by field_simp
  have lj := H.low j je jf
  rw [← wm]
  exact sixGoalAnyStart_flat w0 w1 (H := p j 0 - midX (p e) (p f)) (by unfold OnCirc at C; linear_combination C) (by linarith) hj

/-- **A robot of the circle does not dive past a stop**, for every choice, while somebody is strictly inside: on a rational place it needs a stop, on an irrational one it does not dive. -/
theorem sixGoalEveryStart_circ (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j))
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (st : FiveSingleBlindRat (p e) (p f) (p j) → SixGoalEveryStartStop m p e f j) : SixGoalEveryStartGo p e f j (step5 χ n m col τ s p j) := by
  have qu := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs je jf so hv
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  obtain ⟨se, sf, M⟩ := qu.resolve_left hm
  have fin : OnCirc (p e) (p f) (step5 χ n m col τ s p j) → SixGoalEveryStartGo p e f j (step5 χ n m col τ s p j) := fun h => Or.inr ⟨M, h, M.rat h⟩
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have stop : SixGoalEveryStartStop m p e f j := by
    rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, K⟩
    · exact absurd C h
    rcases K with K | ⟨u, uj, su, ou, -⟩
    · exact st K
    · exact ⟨u, uj, ⟨fun h => ou (by rw [h]; exact le_of_eq ce), fun h => ou (by rw [h]; exact le_of_eq cf)⟩, su, Or.inl ou⟩
  obtain ⟨u, uj, ui, su, K⟩ := stop
  have stay : ¬ OnCirc (p e) (p f) (p u) → (2 ≤ m → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → ((1 - 1 / m) * radius (p e) (p f)) ^ 2 < (p u 0 - midX (p e) (p f)) ^ 2 + (p u 1 - p e 1) ^ 2) →
      SixGoalEveryStartGo p e f j (step5 χ n m col τ s p j) := fun nu far =>
    fin ((sixGoalAnyStart_stay hχ hp H hs je jf C ui.1 ui.2 uj su nu (fun m2 _ h => far m2 h) qu).resolve_left hm).2.2.2.1
  rcases K with ou | I | ⟨nu, dp⟩
  · exact stay (fun h => ou (le_of_eq h)) fun m2 _ => sixGoalAnyStart_far H ou m2
  · obtain ⟨w, hw, wj, sw⟩ := sixGoalReturns_seesLoose hp H (le_of_eq C) hv fun h => hv.2.2 (by rw [h]; exact C)
    rcases (sixGoalEveryStart_diveRat (m := m) (col := col) (τ := τ) hχ hp H hs je jf se sf C ⟨w, hw.1.1, hw.1.2, wj, sw, hw.2.2⟩).resolve_left hm with h | h
    · exact fin h
    · exact absurd (h.2 u ui.1 ui.2 uj su I.1) I.2
  · refine stay nu fun m2 hj => ?_
    have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
    have hR : 0 < radius (p e) (p f) := by rw [sixGoalAnyStart_rad H.ho H.lt]; linarith [H.lt]
    have h2 : (0 : ℝ) ≤ 1 - 1 / m := by
      have : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have := pow_lt_pow_left₀ (dp m2 hj) (mul_nonneg h2 hR.le) two_ne_zero
    nlinarith [sq_nonneg (p u 0 - midX (p e) (p f))]

/-- A robot strictly inside without a reason to sink rests or goes to an irrational place of the circle, and then down. -/
theorem sixGoalEveryStart_loose (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (L : SixGoalReturnsLoose p e f j)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (nr : ¬ FiveQuietReason p j) : SixGoalEveryStartGo p e f j (step5 χ n m col τ s p j) := by
  refine (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs L.1.1 L.1.2 so L).imp id fun ⟨_, _, M⟩ => ?_
  rcases M.kind with ⟨-, -, h | ⟨R, -⟩⟩ | ⟨h, -⟩
  exacts [⟨M, h, M.rat h⟩, absurd R nr, absurd h L.2.2]

/-- **The shape of a move of `z` outside the disc** has the order of the columns, for all colours. -/
theorem sixGoalEveryStart_shape (S : SixGoalComeBackLine (fun _ => (0 : Fin 1)) o p e f k z h g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (out : ¬ InDisc (p e) (p f) (p z)) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rcases sixGoalSecond_shape (S.base out) hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
  · have d1 := Q.c1; have d2 := Q.c2; have d3 := Q.c3
    have e1 : k' = k := by
      rcases S.all k' Q.ci.1 Q.ci.2 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at d1; linarith
    have e2 : h' = h := by
      rcases S.all h' Q.bi.1 Q.bi.2 with e2 | e2 | e2 | e2
      · exfalso; rw [e2] at d2; linarith
      · exfalso; rw [e2] at d2; linarith
      · exact e2
      · exfalso; rw [e2] at d3
        rcases S.all g' Q.ai.1 Q.ai.2 with e3 | e3 | e3 | e3 <;> rw [e3] at d3 <;> linarith
    have e3 : g' = g := by
      rw [e2] at d3
      rcases S.all g' Q.ai.1 Q.ai.2 with e3 | e3 | e3 | e3
      · exfalso; rw [e3] at d3; linarith
      · exfalso; rw [e3] at d3; linarith
      · exfalso; rw [e3] at d3; linarith
      · exact e3
    rw [e1, e2, e3] at Q; exact Q
  · exfalso
    have d2 := Q.c2; have d3 := Q.c3
    have eh : h' = k := by
      rcases S.all h' Q.bi.2 Q.bi.1 with e1 | e1 | e1 | e1
      · exact e1
      all_goals exfalso; rw [e1] at d2; linarith
    rw [eh] at d3
    rcases S.all g' Q.ai.2 Q.ai.1 with e1 | e1 | e1 | e1 <;> rw [e1] at d3 <;> linarith

/-- **Where `z` comes in**, for every choice and all colours: off the line through its old place and `k`, and lower than the level of `g` and `k`. -/
theorem sixGoalEveryStart_offOwn (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) : turn (p z) (p k) (step5 χ n m col τ s p z) ≠ 0 ∧ step5 χ n m col τ s p z 1 < p g 1 := by
  have S := sixGoalAnyStart_line Q
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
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


/-- Row for all colours: `SixGoalComeBackRow` with one colour for all robots, so that it says only columns and lines. -/
abbrev SixGoalEveryStartRow (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop := SixGoalComeBackRow (fun _ => (0 : Fin 1)) o p e f k z h g

namespace SixGoalEveryStartRow

variable (S : SixGoalEveryStartRow o p e f k z h g)
include S

/-- An outer robot has no reason to sink. -/
theorem kReason : ¬ FiveQuietReason p k := fun R => by
  obtain ⟨a, b, ai, bi, -, -, -, -, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.ki.1 S.ki.2 R
  have h1 := S.least ai.1 ai.2
  have h2 := S.least bi.1 bi.2
  rcases S.pair.ho with ho | ho <;> rw [ho] at h1 h2 <;> linarith

/-- The reason of `z`: it is level with `k`, and with `h` or `g`. -/
theorem zReason (R : FiveQuietReason p z) : p z 1 = p k 1 ∧ (p z 1 = p h 1 ∨ p z 1 = p g 1) := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  obtain ⟨a, b, ai, bi, -, -, a1, b1, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.zi.1 S.zi.2 R
  have key : ∀ i j, (i ≠ e ∧ i ≠ f) → (j ≠ e ∧ j ≠ f) → p i 1 = p z 1 → p j 1 = p z 1 → o * p i 0 < o * p z 0 → o * p z 0 < o * p j 0 → p z 1 = p k 1 ∧ (p z 1 = p h 1 ∨ p z 1 = p g 1) := fun i j hi hj i1 j1 i0 j0 => by
    constructor
    · rcases S.all i hi.1 hi.2 with e1 | e1 | e1 | e1
      · rw [← e1]; exact i1.symm
      all_goals exfalso; rw [e1] at i0; linarith
    · rcases S.all j hj.1 hj.2 with e1 | e1 | e1 | e1
      · exfalso; rw [e1] at j0; linarith
      · exfalso; rw [e1] at j0; linarith
      · left; rw [← e1]; exact j1.symm
      · right; rw [← e1]; exact j1.symm
  rcases S.pair.ho with ho | ho
  · exact key a b ai bi a1 b1 (by rw [ho]; linarith) (by rw [ho]; linarith)
  · exact key b a bi ai b1 a1 (by rw [ho]; linarith) (by rw [ho]; linarith)

/-- **The outer robot rests or goes to an irrational place of the circle**, for every choice, if it has a stop whenever it is on a rational place of the circle. -/
theorem kGo (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v)
    (st : OnCirc (p e) (p f) (p k) → FiveSingleBlindRat (p e) (p f) (p k) → SixGoalEveryStartStop m p e f k) : SixGoalEveryStartGo p e f k (step5 χ n m col τ s p k) := by
  by_cases D : InDisc (p e) (p f) (p k)
  swap
  · exact Or.inl (sixGoalSecond_rests hχ hp S.pair hs S.ki.1 S.ki.2 (Or.inr (S.kf hp)) D)
  by_cases C : OnCirc (p e) (p f) (p k)
  · exact sixGoalEveryStart_circ hχ hp S.pair hs hv S.ki.1 S.ki.2 C (Or.inr (S.kf hp)) (st C)
  · exact sixGoalEveryStart_loose hχ hp S.pair hs ⟨S.ki, D, C⟩ (Or.inr (S.kf hp)) S.kReason

theorem zMove' (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p z = p z ∨ (InDisc (p e) (p f) (p z) ∧ SeesOpaque p z f ∧ FiveQuietMove p e f z (step5 χ n m col τ s p z)) ∨
      (¬ InDisc (p e) (p f) (p z) ∧ SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) := by
  by_cases D : InDisc (p e) (p f) (p z)
  · exact (sixGoalReturns_quiet hχ hp S.pair hs S.zi.1 S.zi.2 (S.seesEnd hp S.zi.1 S.zi.2 D) hv).imp id fun h => Or.inl ⟨D, h.2⟩
  · by_cases hm : step5 χ n m col τ s p z = p z
    · exact Or.inl hm
    · exact Or.inr (Or.inr ⟨D, sixGoalEveryStart_shape S.toSixGoalComeBackLine hχ hp hs D hm⟩)

theorem half (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f)
    (K : SixGoalEveryStartGo p e f k (q k)) : SixGoalInsideNear p k (q k) ∧ SixGoalInsideNear p z (q z) ∧ (SixGoalReturnsLoose q e f k → turn (q f) (q k) (q z) ≠ 0) := by
  have Z := S.zMove' (col := col) (τ := τ) hχ hp hs hv
  rw [← es] at Z
  refine ⟨K.imp id fun h => h.1.short, ?_, fun ⟨_, L1, L2⟩ => ?_⟩
  · rcases Z with r | ⟨-, -, M⟩ | ⟨-, Q⟩
    exacts [Or.inl r, Or.inr M.short, Or.inr Q.go.short]
  rw [ee, ef] at L1 L2
  rw [ef]
  rcases K with r | r
  swap
  · exact absurd r.2.1 L2
  rw [r] at L1 L2 ⊢
  have a := S.ka ⟨S.ki, L1, L2⟩
  rcases Z with r | ⟨-, sf, M⟩ | ⟨-, Q⟩
  · rw [r]; exact a
  · exact M.off f k S.zi.2.symm (sixGoalComeBack_ne S.c1) S.ki.2.symm sf (StageInside.sees_symm (S.kz hp))
  · exact absurd Q.tf a

/-- **Row for all colours stays**, for every choice, in a round in which the ends rest, somebody is strictly inside before it, and the two outer robots rest or go to irrational places of the circle. -/
theorem next' (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f)
    (K : SixGoalEveryStartGo p e f k (q k)) (G : SixGoalEveryStartGo p f e g (q g)) : SixGoalEveryStartRow o q e f k z h g := by
  have ho := S.pair.ho
  obtain ⟨Nk, Nz, ka⟩ := S.half hχ hp hs hv es ee ef K
  obtain ⟨Ng, Nh, ga⟩ := SixGoalEveryStartRow.half S.swap hχ hp hs (sixGoalComeBack_looseSwap S.pair hv) es ef ee G
  exact ⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, sixGoalInside_order ho Nk Nz S.c1, sixGoalInside_order ho Nz Nh S.c2, sixGoalInside_order ho Nh Ng S.c3, Or.inl (Or.inr fun _ _ => rfl), Or.inl (Or.inr fun _ _ => rfl)⟩,
    ka, fun L => ga (sixGoalComeBack_looseSwap H L)⟩

/-- With firm outer robots it is Row for the colours of the team. -/
theorem firm' {col : Fin n → Fin m} (fk : ¬ (OnCirc (p e) (p f) (p k) ∧ FiveSingleBlindRat (p e) (p f) (p k))) (fg : ¬ (OnCirc (p e) (p f) (p g) ∧ FiveSingleBlindRat (p e) (p f) (p g))) : SixGoalComeBackRow col o p e f k z h g :=
  ⟨⟨S.pair, S.ki, S.zi, S.hi, S.gi, S.all, S.c1, S.c2, S.c3, Or.inr fk, Or.inr fg⟩, S.ka, S.ga⟩

/-- **Where `z` comes in**: lower than `g` and `k` before the round, on no rational place of the circle; and `k` and `g` are not both on the circle. -/
theorem zIn (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (out : ¬ InDisc (p e) (p f) (p z)) (into : InDisc (p e) (p f) (step5 χ n m col τ s p z)) :
    step5 χ n m col τ s p z 1 < p g 1 ∧ p g 1 = p k 1 ∧ (OnCirc (p e) (p f) (step5 χ n m col τ s p z) → ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p z)) ∧
      (OnCirc (p e) (p f) (p k) → OnCirc (p e) (p f) (p g) → False) := by
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => out (by rw [h] at into; exact into)
  have Q := sixGoalEveryStart_shape S.toSixGoalComeBackLine hχ hp hs out hm
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into
  obtain ⟨L, I, T, all⟩ := sixGoalAnyStart_wayStep Q hχ hp hs hm into
  exact ⟨L, Q.lev, I, sixGoalAnyStart_notBoth Q ((fiveEndlessRun_circ_swap Q.lev).1 C) T L all into⟩

end SixGoalEveryStartRow

end Plane

section Held

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h i j k u v w z : Fin n}

theorem SixGoalEveryStartStop.swap (l : p e 1 = p f 1) (S : SixGoalEveryStartStop m p e f j) : SixGoalEveryStartStop m p f e j := by
  obtain ⟨u, h1, h2, h3, h4⟩ := S
  have hm : midX (p f) (p e) = midX (p e) (p f) := by unfold midX; ring
  have hr : radius (p f) (p e) = radius (p e) (p f) := by unfold radius; rw [abs_sub_comm]
  refine ⟨u, h1, h2.symm, h3, h4.imp (fun h h' => h ((fiveQuiet_disc_swap l.symm).1 h')) (Or.imp (sixGoalEveryStart_irrSwap l) fun h => ⟨fun h' => h.1 ((fiveEndlessRun_circ_swap l).2 h'), ?_⟩)⟩
  rw [hm, hr, ← l]; exact h.2

/-- The robot `j` is not on a rational place of the circle. -/
def SixGoalEveryStartFirm (p : Config n) (e f j : Fin n) : Prop := ¬ (OnCirc (p e) (p f) (p j) ∧ FiveSingleBlindRat (p e) (p f) (p j))

theorem SixGoalEveryStartGo.at (G : SixGoalEveryStartGo p e f j (q j)) (ee : q e = p e) (ef : q f = p f) : q j = p j ∨ SixGoalCircleIrr q e f j :=
  G.imp id fun h => by unfold SixGoalCircleIrr; rw [ee, ef]; exact h.2

theorem SixGoalEveryStartGo.firm (G : SixGoalEveryStartGo p e f j (q j)) (ee : q e = p e) (ef : q f = p f) (F : SixGoalEveryStartFirm p e f j) : SixGoalEveryStartFirm q e f j := by
  rcases G.at ee ef with h | h
  · unfold SixGoalEveryStartFirm; rw [ee, ef, h]; exact F
  · exact fun h' => h.2 h'.2

/-- **Guard**: Row for all colours; `k` is not on a rational place of the circle, `g` is; and `h`, next to `g`, stops the dives of `g`: it is outside, on an irrational place of the circle, or strictly inside and lower than `g`. -/
structure SixGoalEveryStartGuard (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop where
  row : SixGoalEveryStartRow o p e f k z h g
  fk : SixGoalEveryStartFirm p e f k
  gc : OnCirc (p e) (p f) (p g)
  gr : FiveSingleBlindRat (p e) (p f) (p g)
  ng : ¬ InDisc (p e) (p f) (p h) ∨ SixGoalCircleIrr p e f h ∨ (SixGoalReturnsLoose p e f h ∧ p h 1 < p g 1)

/-- What holds of the robot `j` in Guard after it came in once, and then it does not come in again. -/
def SixGoalEveryStartSpent (p : Config n) (e f k z h j : Fin n) : Prop :=
  (j = h → InDisc (p e) (p f) (p h)) ∧ (j = z → (InDisc (p e) (p f) (p z) ∧ (SixGoalReturnsLoose p e f z → p z 1 ≠ p k 1)) ∨ OnCirc (p e) (p f) (p k))

namespace SixGoalEveryStartGuard

variable (S : SixGoalEveryStartGuard o p e f k z h g)
include S

theorem gStop : SixGoalEveryStartStop m p e f g ∨ ¬ Function.Injective p := by
  by_cases hp : Function.Injective p
  swap
  · exact Or.inr hp
  refine Or.inl ⟨h, sixGoalComeBack_ne S.row.c3, S.row.hi, S.row.swap.kz hp, S.ng.imp id (Or.imp id fun h => ⟨h.1.2.2, fun m2 hj => ?_⟩)⟩
  have := sixGoalEveryStart_deep S.row.pair S.row.gi.1 S.row.gi.2 S.gc m2 hj
  linarith [h.2]

theorem moves (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) :
    SixGoalEveryStartGo p e f k (step5 χ n m col τ s p k) ∧ SixGoalEveryStartGo p f e g (step5 χ n m col τ s p g) :=
  ⟨S.row.kGo hχ hp hs hv fun h1 h2 => absurd ⟨h1, h2⟩ S.fk, SixGoalEveryStartRow.kGo S.row.swap hχ hp hs (sixGoalComeBack_looseSwap S.row.pair hv) fun _ _ => (S.gStop.resolve_right fun h => h hp).swap S.row.pair.lev.symm⟩

/-- The guard `h` keeps guarding a resting `g`. -/
theorem ngNext (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) (rg : q g = p g) :
    ¬ InDisc (q e) (q f) (q h) ∨ SixGoalCircleIrr q e f h ∨ (SixGoalReturnsLoose q e f h ∧ q h 1 < q g 1) := by
  have lev := S.row.pair.lev.symm
  have fin : (OnCirc (p e) (p f) (q h) → ¬ FiveSingleBlindRat (p e) (p f) (q h)) → (InDisc (p e) (p f) (q h) → q h 1 < p g 1) → ¬ InDisc (q e) (q f) (q h) ∨ SixGoalCircleIrr q e f h ∨ (SixGoalReturnsLoose q e f h ∧ q h 1 < q g 1) := fun h1 h2 => by
    unfold SixGoalCircleIrr SixGoalReturnsLoose
    rw [ee, ef, rg]
    by_cases D : InDisc (p e) (p f) (q h)
    swap
    · exact Or.inl D
    by_cases C : OnCirc (p e) (p f) (q h)
    · exact Or.inr (Or.inl ⟨C, h1 C⟩)
    · exact Or.inr (Or.inr ⟨⟨S.row.hi, D, C⟩, h2 D⟩)
  by_cases r : q h = p h
  · unfold SixGoalCircleIrr SixGoalReturnsLoose
    rw [ee, ef, rg, r]; exact S.ng
  by_cases D : InDisc (p e) (p f) (p h)
  swap
  · by_cases D' : InDisc (p e) (p f) (q h)
    swap
    · exact Or.inl (by rw [ee, ef]; exact D')
    have I := SixGoalEveryStartRow.zIn (col := col) (τ := τ) S.row.swap hχ hp hs (fun h' => D ((fiveQuiet_disc_swap lev.symm).1 h')) (by rw [← es]; exact (fiveQuiet_disc_swap lev.symm).2 D')
    rw [← es] at I
    exact fin (fun C R => I.2.2.1 ((fiveEndlessRun_circ_swap lev).1 C) ((fiveQuiet_rat_swap lev).1 R)) fun _ => by linarith [I.1, I.2.1]
  have so := S.row.seesEnd hp S.row.hi.1 S.row.hi.2 D
  have M := (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.row.pair hs S.row.hi.1 S.row.hi.2 so hv).resolve_left (by rw [← es]; exact r)
  rw [← es] at M
  by_cases C : OnCirc (p e) (p f) (p h)
  · have I : SixGoalCircleIrr p e f h := (S.ng.resolve_left fun h' => h' D).resolve_right fun h' => h'.1.2.2 C
    have G := sixGoalEveryStart_circ (m := m) (col := col) (τ := τ) hχ hp S.row.pair hs hv S.row.hi.1 S.row.hi.2 C so fun R => absurd R I.2
    rw [← es] at G
    exact Or.inr (Or.inl ((G.at ee ef).resolve_left r))
  · have l := ((S.ng.resolve_left fun h' => h' D).resolve_left fun h' => C h'.1).2
    refine fin M.2.2.rat fun _ => ?_
    rcases M.2.2.kind with ⟨-, h1, -⟩ | ⟨h1, -⟩
    · linarith
    · exact absurd h1 C

/-- **Guard stays or becomes Row**, for every choice, in a round in which the ends rest and before which somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) :
    SixGoalComeBackRow col o q e f k z h g ∨ (SixGoalEveryStartGuard o q e f k z h g ∧ q g = p g) := by
  obtain ⟨K, G⟩ := S.moves (col := col) (τ := τ) hχ hp hs hv
  rw [← es] at K G
  have R := S.row.next' hχ hp hs hv es H ee ef K G
  have fk := K.firm ee ef S.fk
  rcases G.at ef ee with r | I
  · exact Or.inr ⟨⟨R, fk, by rw [ee, ef, r]; exact S.gc, by rw [ee, ef, r]; exact S.gr, S.ngNext hχ hp hs hv es ee ef r⟩, r⟩
  · exact Or.inl (R.firm' fk fun h => (sixGoalEveryStart_irrSwap H.lev I).2 h.2)

/-- **Who came in once does not come in again in Guard**, for every choice; and whoever comes in is Spent after it. -/
theorem spent (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) (je : j ≠ e) (jf : j ≠ f) :
    (SixGoalEveryStartSpent p e f k z h j → SixGoalEveryStartSpent q e f k z h j) ∧
      (¬ InDisc (p e) (p f) (p j) → InDisc (q e) (q f) (q j) → ¬ SixGoalEveryStartSpent p e f k z h j ∧ SixGoalEveryStartSpent q e f k z h j) := by
  have lev := S.row.pair.lev.symm
  have zh := sixGoalComeBack_ne S.row.c2
  obtain ⟨K, G⟩ := S.moves (col := col) (τ := τ) hχ hp hs hv
  rw [← es] at K G
  have kc : OnCirc (p e) (p f) (p k) → OnCirc (p e) (p f) (q k) := fun h => by
    rcases K with r | r
    · rw [r]; exact h
    · exact r.2.1
  unfold SixGoalEveryStartSpent SixGoalReturnsLoose
  rw [ee, ef]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun jh => ?_, fun jz => ?_⟩
    · have D := h1 jh
      by_contra out
      rw [es] at out
      obtain ⟨-, L, -, R⟩ := sixGoalReturns_exitSees hχ hp S.row.pair hs S.row.hi.1 S.row.hi.2 (S.row.seesEnd hp S.row.hi.1 S.row.hi.2 D) D out
      have r := (SixGoalEveryStartRow.zReason S.row.swap R).1
      have := ((S.ng.resolve_left fun h' => h' D).resolve_left fun h' => L.2.2 h'.1).2
      linarith
    · rcases h2 jz with ⟨D, nl⟩ | C
      swap
      · exact Or.inr (kc C)
      have so := S.row.seesEnd hp S.row.zi.1 S.row.zi.2 D
      rcases K with rk | rk
      swap
      · exact Or.inr rk.2.1
      refine Or.inl ⟨?_, fun L => ?_⟩
      · by_contra out
        rw [es] at out
        obtain ⟨-, L, -, R⟩ := sixGoalReturns_exitSees hχ hp S.row.pair hs S.row.zi.1 S.row.zi.2 so D out
        exact nl L (S.row.zReason R).1
      · rw [rk]
        have M := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.row.pair hs S.row.zi.1 S.row.zi.2 so hv
        rw [← es] at M
        rcases M with r | ⟨-, -, M⟩
        · rw [r] at L ⊢; exact nl L
        · exact (M.lev k (sixGoalComeBack_ne S.row.c1) (StageInside.sees_symm (S.row.kz hp))).symm
  · intro out into
    rcases S.row.all j je jf with e1 | e1 | e1 | e1 <;> subst e1
    · exfalso
      rcases K with r | r
      · rw [r] at into; exact out into
      · exact out r.1.disc
    · have I := S.row.zIn (col := col) (τ := τ) hχ hp hs out (by rw [← es]; exact into)
      rw [← es] at I
      refine ⟨fun h' => ?_, fun h' => absurd h' zh, fun _ => ?_⟩
      · rcases h'.2 rfl with h' | h'
        · exact out h'.1
        · exact I.2.2.2 h' S.gc
      · rcases K with r | r
        · exact Or.inl ⟨into, fun _ => by rw [r]; linarith [I.1, I.2.1]⟩
        · exact Or.inr r.2.1
    · exact ⟨fun h' => out (h'.1 rfl), fun _ => into, fun h' => absurd h'.symm zh⟩
    · exfalso
      rcases G with r | r
      · rw [r] at into; exact out into
      · exact out ((fiveQuiet_disc_swap lev.symm).1 r.1.disc)

end SixGoalEveryStartGuard

/-- **Held**: Row for all colours; `k` is not on a rational place of the circle, `g` is; `z` came in between `k` and `h` and is in the disc, and `h` does not guard `g`.  Three cases: `k` is outside, `h` on the circle and `z` deep;
all four are in the disc, and `z` is lower than `g`; or all but `z` are on the circle, and `z` is lower than `g` and not higher than `h`. -/
structure SixGoalEveryStartHeld (m : ℕ) (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop where
  row : SixGoalEveryStartRow o p e f k z h g
  fk : SixGoalEveryStartFirm p e f k
  gc : OnCirc (p e) (p f) (p g)
  gr : FiveSingleBlindRat (p e) (p f) (p g)
  kind : (OnCirc (p e) (p f) (p h) ∧ ¬ InDisc (p e) (p f) (p k) ∧ (SixGoalCircleIrr p e f z ∨ (SixGoalReturnsLoose p e f z ∧ p z 1 ≠ p k 1 ∧
      ∀ j, j = h ∨ j = g → 2 ≤ m → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → (1 - 1 / m) * radius (p e) (p f) < p e 1 - p z 1))) ∨
    (InDisc (p e) (p f) (p k) ∧ InDisc (p e) (p f) (p h) ∧ p z 1 < p g 1 ∧ (SixGoalCircleIrr p e f z ∨ (SixGoalReturnsLoose p e f z ∧ ¬ (p z 1 = p k 1 ∧ p z 1 = p h 1)))) ∨
    (OnCirc (p e) (p f) (p k) ∧ OnCirc (p e) (p f) (p h) ∧ p z 1 < p g 1 ∧ SixGoalReturnsLoose p e f z ∧ p z 1 ≤ p h 1)

namespace SixGoalEveryStartHeld

variable (S : SixGoalEveryStartHeld m o p e f k z h g)
include S

theorem zD : InDisc (p e) (p f) (p z) := by
  rcases S.kind with ⟨-, -, h | h⟩ | ⟨-, -, -, h | h⟩ | ⟨-, -, -, h, -⟩
  exacts [le_of_eq h.1, h.1.2.1, le_of_eq h.1, h.1.2.1, h.2.1]

theorem hD : InDisc (p e) (p f) (p h) := by
  rcases S.kind with h | h | h
  exacts [le_of_eq h.1, h.2.1, le_of_eq h.2.1]

/-- Between `g` and `z` only `h` can stand, and then it is strictly inside. -/
theorem gSees (hp : Function.Injective p) : SeesOpaque p g z ∨ (SeesOpaque p g h ∧ SixGoalReturnsLoose p e f h ∧ StageInside.Between p g h z) := by
  have c1 := S.row.c1; have c2 := S.row.c2; have c3 := S.row.c3
  by_cases sz : SeesOpaque p g z
  · exact Or.inl sz
  obtain ⟨l, le, lf, l1, l2, B⟩ := sixGoalCircle_hider hp S.row.pair (S.row.pair.low g S.row.gi.1 S.row.gi.2) sz
  obtain ⟨x1, x2⟩ := sixGoalCircle_betweenCol (o := -o) B (by linarith)
  have L := sixGoalReturns_between hp S.row.pair (le_of_eq S.gc) S.zD (sixGoalComeBack_ne (c2.trans c3)).symm B
  rcases S.row.all l le lf with e1 | e1 | e1 | e1
  · exfalso; rw [e1] at x1 x2; linarith
  · exact absurd e1 l2
  · rw [e1] at B L; exact Or.inr ⟨S.row.swap.kz hp, L, B⟩
  · exact absurd e1 l1

theorem gStop (hp : Function.Injective p) : SixGoalEveryStartStop m p e f g := by
  have zg := sixGoalComeBack_ne (S.row.c2.trans S.row.c3)
  have low : SixGoalReturnsLoose p e f z → p z 1 < p g 1 → SixGoalEveryStartStop m p e f g := fun L l => by
    rcases S.gSees hp with sz | ⟨sh, Lh, B⟩
    · exact ⟨z, zg, S.row.zi, sz, Or.inr (Or.inr ⟨L.2.2, fun m2 hj => by linarith [sixGoalEveryStart_deep S.row.pair S.row.gi.1 S.row.gi.2 S.gc m2 hj]⟩)⟩
    · refine ⟨h, (sixGoalComeBack_ne S.row.c3), S.row.hi, sh, Or.inr (Or.inr ⟨Lh.2.2, fun m2 hj => ?_⟩)⟩
      have := sixGoalEveryStart_deep S.row.pair S.row.gi.1 S.row.gi.2 S.gc m2 hj
      obtain ⟨t, t0, t1, -, b⟩ := B
      nlinarith
  rcases S.kind with ⟨hc, -, K⟩ | ⟨-, -, l, K⟩ | ⟨-, -, l, L, -⟩
  · have sz := (S.gSees hp).resolve_right fun h' => h'.2.1.2.2 hc
    refine ⟨z, zg, S.row.zi, sz, Or.inr (K.imp id fun h' => ⟨h'.1.2.2, h'.2.2 g (Or.inr rfl)⟩)⟩
  · rcases K with I | ⟨L, -⟩
    swap
    · exact low L l
    rcases S.gSees hp with sz | ⟨sh, Lh, B⟩
    · exact ⟨z, zg, S.row.zi, sz, Or.inr (Or.inl I)⟩
    · refine ⟨h, (sixGoalComeBack_ne S.row.c3), S.row.hi, sh, Or.inr (Or.inr ⟨Lh.2.2, fun m2 hj => ?_⟩)⟩
      have := sixGoalEveryStart_deep S.row.pair S.row.gi.1 S.row.gi.2 S.gc m2 hj
      obtain ⟨t, t0, t1, -, b⟩ := B
      nlinarith
  · exact low L l

/-- **Held goes to Held, Guard or Row, or nobody is strictly inside after the round**, for every choice, in a round in which the ends rest and before which somebody is strictly inside. -/
theorem next (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) :
    (∀ v, ¬ SixGoalReturnsLoose q e f v) ∨ SixGoalComeBackRow col o q e f k z h g ∨ SixGoalEveryStartGuard o q e f k z h g ∨ SixGoalEveryStartHeld m o q e f k z h g := by
  have lev := S.row.pair.lev.symm
  have hz := (sixGoalComeBack_ne S.row.c2).symm
  have kz := sixGoalComeBack_ne S.row.c1
  have sk := StageInside.sees_symm (S.row.kz hp)
  have szh := S.row.zh hp
  have shz := StageInside.sees_symm szh
  have K : SixGoalEveryStartGo p e f k (q k) := by rw [es]; exact S.row.kGo hχ hp hs hv fun h1 h2 => absurd ⟨h1, h2⟩ S.fk
  have G : SixGoalEveryStartGo p f e g (q g) := by
    rw [es]; exact SixGoalEveryStartRow.kGo S.row.swap hχ hp hs (sixGoalComeBack_looseSwap S.row.pair hv) fun _ _ => (S.gStop hp).swap lev
  have R := S.row.next' hχ hp hs hv es H ee ef K G
  have fk := K.firm ee ef S.fk
  rcases G.at ef ee with rg | I
  swap
  · exact Or.inr (Or.inl (R.firm' fk fun h => (sixGoalEveryStart_irrSwap H.lev I).2 h.2))
  have gc : OnCirc (q e) (q f) (q g) := by rw [ee, ef, rg]; exact S.gc
  have gr : FiveSingleBlindRat (q e) (q f) (q g) := by rw [ee, ef, rg]; exact S.gr
  have hI : SixGoalCircleIrr q e f h → SixGoalEveryStartGuard o q e f k z h g := fun h' => ⟨R, fk, gc, gr, Or.inr (Or.inl h')⟩
  have soz := S.row.seesEnd hp S.row.zi.1 S.row.zi.2 S.zD
  have soh := S.row.seesEnd hp S.row.hi.1 S.row.hi.2 S.hD
  have Z : (SixGoalReturnsLoose p e f z → ¬ FiveQuietReason p z) → (¬ SixGoalReturnsLoose p e f z → SixGoalCircleIrr p e f z) → SixGoalEveryStartGo p e f z (q z) := fun h1 h2 => by
    rw [es]
    by_cases L : SixGoalReturnsLoose p e f z
    · exact sixGoalEveryStart_loose hχ hp S.row.pair hs L soz (h1 L)
    · exact sixGoalEveryStart_circ hχ hp S.row.pair hs hv S.row.zi.1 S.row.zi.2 (h2 L).1 soz fun h' => absurd h' (h2 L).2
  have hStop : OnCirc (p e) (p f) (p h) → (SixGoalCircleIrr p e f z ∨ (¬ OnCirc (p e) (p f) (p z) ∧ (2 ≤ m → |p h 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → (1 - 1 / m) * radius (p e) (p f) < p e 1 - p z 1))) →
      SixGoalEveryStartGo p e f h (q h) := fun C h' => by
    rw [es]; exact sixGoalEveryStart_circ hχ hp S.row.pair hs hv S.row.hi.1 S.row.hi.2 C soh fun _ => ⟨z, hz.symm, S.row.zi, shz, Or.inr h'⟩
  rcases S.kind with ⟨hc, kd, B⟩ | ⟨kd, hd, l, B⟩ | ⟨kc, hc, l, L, lh⟩
  · -- `k` is outside
    have rk : q k = p k := by
      rcases K with r | r
      exacts [r, absurd r.1.disc kd]
    rcases (hStop hc (B.imp id fun h' => ⟨h'.1.2.2, h'.2.2 h (Or.inl rfl)⟩)).at ee ef with rh | I
    swap
    · exact Or.inr (Or.inr (Or.inl (hI I)))
    have Z' := (Z (fun L R' => by
      rcases B with I | ⟨-, h1, -⟩
      exacts [L.2.2 I.1, h1 (S.row.zReason R').1]) (fun L => B.resolve_right fun h' => L h'.1)).at ee ef
    refine Or.inr (Or.inr (Or.inr ⟨R, fk, gc, gr, Or.inl ⟨by rw [ee, ef, rh]; exact hc, by rw [ee, ef, rk]; exact kd, ?_⟩⟩))
    rcases Z' with rz | I
    swap
    · exact Or.inl I
    unfold SixGoalCircleIrr SixGoalReturnsLoose
    rw [ee, ef, rz, rk]
    refine B.imp id fun h' => ⟨h'.1, h'.2.1, fun j hj => ?_⟩
    have : q j = p j := by rcases hj with rfl | rfl <;> assumption
    rw [this]; exact h'.2.2 j hj
  · -- all four are in the disc
    have Dall : ∀ u, InDisc (p e) (p f) (p u) := fun u => by
      obtain ⟨ce, cf⟩ := circ_ends lev
      by_cases ue : u = e
      · rw [ue]; exact le_of_eq ce
      by_cases uf : u = f
      · rw [uf]; exact le_of_eq cf
      rcases S.row.all u ue uf with e1 | e1 | e1 | e1 <;> rw [e1]
      exacts [kd, S.zD, hd, le_of_eq S.gc]
    have Z0 := Z (fun L R' => by
      rcases B with I | ⟨-, h1⟩
      · exact L.2.2 I.1
      · obtain ⟨r1, r2 | r2⟩ := S.row.zReason R'
        exacts [h1 ⟨r1, r2⟩, l.ne r2]) (fun L => B.resolve_right fun h' => L h'.1)
    have Z' := Z0.at ee ef
    -- the level of `z`
    have lz : q z 1 < q g 1 := by
      rw [rg]
      rcases Z0 with r | ⟨M, -⟩
      · rw [r]; exact l
      · rcases M.kind with ⟨-, h1, -⟩ | ⟨C, -, -, h1 | ⟨u, -, -, ou, -⟩⟩
        · linarith
        · rcases B with I | L
          exacts [absurd h1 I.2, absurd C L.1.2.2]
        · exact absurd (Dall u) ou
    have kd' : InDisc (q e) (q f) (q k) := by
      rcases K.at ee ef with r | I
      · rw [ee, ef, r]; exact kd
      · exact le_of_eq I.1
    have stay : InDisc (q e) (q f) (q h) → (q z = p z → SixGoalReturnsLoose p e f z → ¬ (q z 1 = q k 1 ∧ q z 1 = q h 1)) → SixGoalEveryStartHeld m o q e f k z h g := fun D h' => by
      refine ⟨R, fk, gc, gr, Or.inr (Or.inl ⟨kd', D, lz, ?_⟩)⟩
      rcases Z' with rz | I
      swap
      · exact Or.inl I
      rcases B with I | L
      · left; unfold SixGoalCircleIrr; rw [ee, ef, rz]; exact I
      · refine Or.inr ⟨?_, h' rz L.1⟩
        unfold SixGoalReturnsLoose; rw [ee, ef, rz]; exact L.1
    have Hq := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.row.pair hs S.row.hi.1 S.row.hi.2 soh hv
    rw [← es] at Hq
    rcases Hq with rh | ⟨-, -, M⟩
    · refine Or.inr (Or.inr (Or.inr (stay (by rw [ee, ef, rh]; exact hd) fun rz L => ?_)))
      rw [rz, rh]
      rcases K with rk | ⟨Mk, -⟩
      · rw [rk]
        rcases B with I | h'
        exacts [absurd I.1 L.2.2, h'.2]
      · exact fun h' => Mk.lev z kz.symm (S.row.kz hp) h'.1
    rcases M.kind with ⟨-, h1, C | ⟨R', -⟩⟩ | ⟨-, D, -⟩
    · exact Or.inr (Or.inr (Or.inl (hI ⟨by rw [ee, ef]; exact C, by rw [ee, ef]; exact M.rat C⟩)))
    · have r := (SixGoalEveryStartRow.zReason S.row.swap R').1
      refine Or.inr (Or.inr (Or.inl ⟨R, fk, gc, gr, ?_⟩))
      unfold SixGoalCircleIrr SixGoalReturnsLoose
      rw [ee, ef, rg]
      by_cases D : InDisc (p e) (p f) (q h)
      swap
      · exact Or.inl D
      by_cases C : OnCirc (p e) (p f) (q h)
      · exact Or.inr (Or.inl ⟨C, M.rat C⟩)
      · exact Or.inr (Or.inr ⟨⟨S.row.hi, D, C⟩, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (stay (by rw [ee, ef]; exact D) fun rz _ h' => M.lev z hz.symm shz (by rw [← rz]; exact h'.2))))
  · -- all but `z` are on the circle
    have dh : 2 ≤ m → |p h 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) → (1 - 1 / m) * radius (p e) (p f) < p e 1 - p z 1 := fun m2 hj => by
      linarith [sixGoalEveryStart_deep S.row.pair S.row.hi.1 S.row.hi.2 hc m2 hj]
    rcases (hStop hc (Or.inr ⟨L.2.2, dh⟩)).at ee ef with rh | I
    swap
    · exact Or.inr (Or.inr (Or.inl (hI I)))
    have kc' : OnCirc (q e) (q f) (q k) := by
      rcases K.at ee ef with r | I
      · rw [ee, ef, r]; exact kc
      · exact I.1
    have hc' : OnCirc (q e) (q f) (q h) := by rw [ee, ef, rh]; exact hc
    have dn : q z 1 ≤ p z 1 := by
      have M := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp S.row.pair hs S.row.zi.1 S.row.zi.2 soz hv
      rw [← es] at M
      rcases M with r | ⟨-, -, M⟩
      · rw [r]
      · rcases M.kind with ⟨-, h1, -⟩ | ⟨C, -⟩
        exacts [h1.le, absurd C L.2.2]
    by_cases L' : SixGoalReturnsLoose q e f z
    · exact Or.inr (Or.inr (Or.inr ⟨R, fk, gc, gr, Or.inr (Or.inr ⟨kc', hc', by rw [rg]; linarith, L', by rw [rh]; linarith⟩)⟩))
    · refine Or.inl fun v Lv => ?_
      rcases S.row.all v Lv.1.1 Lv.1.2 with e1 | e1 | e1 | e1 <;> rw [e1] at Lv
      exacts [Lv.2.2 kc', L' Lv, Lv.2.2 hc', Lv.2.2 gc]

/-- **In Held nobody comes in**, for every choice. -/
theorem noIn (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (es : q = step5 χ n m col τ s p) (ee : q e = p e) (ef : q f = p f) (je : j ≠ e) (jf : j ≠ f)
    (out : ¬ InDisc (p e) (p f) (p j)) : ¬ InDisc (q e) (q f) (q j) := by
  rcases S.row.all j je jf with e1 | e1 | e1 | e1
  · rw [e1] at out ⊢
    have K : SixGoalEveryStartGo p e f k (q k) := by rw [es]; exact S.row.kGo hχ hp hs hv fun h1 h2 => absurd ⟨h1, h2⟩ S.fk
    rcases K with r | r
    · rw [ee, ef, r]; exact out
    · exact absurd r.1.disc out
  · exact absurd S.zD (e1 ▸ out)
  · exact absurd S.hD (e1 ▸ out)
  · exact absurd (le_of_eq S.gc) (e1 ▸ out)

end SixGoalEveryStartHeld

/-- Guard on the side of `g` or on the side of `k`. -/
def SixGoalEveryStartBoth (o : ℝ) (p : Config n) (e f k z h g : Fin n) : Prop := SixGoalEveryStartGuard o p e f k z h g ∨ SixGoalEveryStartGuard (-o) p f e g h z k

/-- **After a way in the state is Row, Guard or Held**, for every choice and all colours, from any state with a Shape: nothing is asked of the robots strictly inside before the round. -/
theorem sixGoalEveryStart_wayIn (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (into : InDisc (p e) (p f) (q z)) :
    SixGoalComeBackRow col o q e f k z h g ∨ SixGoalEveryStartBoth o q e f k z h g ∨ SixGoalEveryStartHeld m o q e f k z h g := by
  have S := sixGoalAnyStart_line Q
  have lev := Q.pair.lev.symm
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  have into' := into
  rw [es] at into'
  have hm : step5 χ n m col τ s p z ≠ p z := fun h => Q.out (by rw [h] at into'; exact into')
  obtain ⟨o1, o2, o3⟩ := sixGoalReturns_order Q hχ hp hs es
  obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into'
  have C := (fiveEndlessRun_circ_swap Q.lev).1 C
  obtain ⟨L, I, T, all⟩ := sixGoalAnyStart_wayStep Q hχ hp hs hm into'
  have W := (sixGoalEveryStart_offOwn Q hχ hp hs Q.out into').1
  rw [← es] at L I T W
  have gk := Q.lev
  have hl := Q.hl
  -- the three others rest or go to the circle
  have mv : ∀ j, j ≠ e → j ≠ f → j ≠ z → ¬ FiveQuietReason p j → SixGoalEveryStartGo p e f j (q j) := fun j je jf jz nr => by
    obtain ⟨sz, so⟩ := sixGoalReturns_seers Q hp je jf jz
    rw [es]
    exact (sixGoalAnyStart_seesOut hχ hp Q.pair hs je jf so jz.symm Q.zi sz Q.out fun _ => nr).imp id fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have right : ∀ j, j ≠ e → j ≠ f → FiveQuietReason p j → ∃ l, (l ≠ e ∧ l ≠ f) ∧ p l 1 = p j 1 ∧ o * p j 0 < o * p l 0 := fun j je jf R => by
    obtain ⟨a, b, ai, bi, -, -, a1, b1, a0, b0⟩ := sixGoalReturns_reason Q.pair S.apart je jf R
    rcases Q.pair.ho with ho | ho
    · exact ⟨b, bi, b1, by rw [ho]; linarith⟩
    · exact ⟨a, ai, a1, by rw [ho]; linarith⟩
  have left : ¬ FiveQuietReason p k := fun R => by
    obtain ⟨a, b, ai, bi, -, -, -, -, a0, b0⟩ := sixGoalReturns_reason S.pair S.apart S.ki.1 S.ki.2 R
    have h1 := S.least ai.1 ai.2
    have h2 := S.least bi.1 bi.2
    rcases S.pair.ho with ho | ho <;> rw [ho] at h1 h2 <;> linarith
  have K := mv k Q.ci.1 Q.ci.2 Q.cz left
  have G := mv g Q.ai.1 Q.ai.2 Q.az fun R => by
    obtain ⟨l, li, -, l0⟩ := right g Q.ai.1 Q.ai.2 R
    rcases Q.all l li.1 li.2 with e1 | e1 | e1 | e1 <;> rw [e1] at l0 <;> linarith
  have Hh := mv h Q.bi.1 Q.bi.2 Q.bz fun R => by
    obtain ⟨l, li, l1, l0⟩ := right h Q.bi.1 Q.bi.2 R
    rcases Q.all l li.1 li.2 with e1 | e1 | e1 | e1 <;> rw [e1] at l0 l1 <;> linarith
  have he := sixGoalReturns_he Q hp
  have R : SixGoalEveryStartRow o q e f k z h g := by
    refine ⟨⟨H, S.ki, S.zi, S.hi, S.gi, S.all, o1, o2, o3, Or.inl (Or.inr fun _ _ => rfl), Or.inl (Or.inr fun _ _ => rfl)⟩, fun L' => ?_, fun L' => ?_⟩
    · have L2 := L'.2.2
      rw [ee, ef] at L2
      rw [ef]
      rcases K with r | r
      swap
      · exact absurd r.2.1 L2
      rw [r]
      intro h0
      have := (sixGoalInside_line2 Q.tf h0 (sixGoalInside_col (S.pair.strict S.ki.1 S.ki.2).1)).2
      exact W (by unfold turn at this ⊢; linarith)
    · have L2 := L'.2.2
      rw [ee, ef] at L2
      rw [ee]
      rcases G with r | r
      swap
      · exact absurd r.2.1 L2
      rw [r]
      rcases Hh with r | ⟨M, -⟩
      · rw [r]
        intro h0
        have te := Q.te
        have h1 : turn (p e) (p h) (p g) = 0 := by unfold turn at h0 ⊢; linarith
        have ec : p e 0 ≠ p h 0 := (sixGoalInside_col (S.pair.strict S.hi.1 S.hi.2).2).symm
        have h2 := (sixGoalInside_line2 te h1 ec).2
        exact sixGoalCircle_hides (sixGoalComeBack_ne c2).symm (sixGoalComeBack_ne c3) (sixGoalCircle_betweenOf (p := p) (o := o) (by unfold turn at h2 ⊢; linarith) c2 c3) Q.sg
      · exact M.off e g S.hi.1.symm (sixGoalComeBack_ne c3).symm S.gi.1.symm he (StageInside.sees_symm (S.swap.kz hp))
  have nb := sixGoalAnyStart_notBoth Q C T L all into
  -- a robot on a rational place of the circle rested
  have rested : ∀ j, SixGoalEveryStartGo p e f j (q j) → OnCirc (q e) (q f) (q j) → FiveSingleBlindRat (q e) (q f) (q j) → q j = p j ∧ OnCirc (p e) (p f) (p j) := fun j M h1 h2 => by
    have r := (M.at ee ef).resolve_right fun I => I.2 h2
    rw [ee, ef, r] at h1; exact ⟨r, h1⟩
  have firmOf : ∀ j, SixGoalEveryStartGo p e f j (q j) → ¬ OnCirc (p e) (p f) (p j) → SixGoalEveryStartFirm q e f j := fun j M h1 h2 => h1 (rested j M h2.1 h2.2).2
  have zz : InDisc (q e) (q f) (q z) := by rw [ee, ef]; exact into
  have zc : OnCirc (q e) (q f) (q z) → SixGoalCircleIrr q e f z := fun h' => ⟨h', by rw [ee, ef] at h' ⊢; exact I h'⟩
  by_cases Rk : OnCirc (q e) (q f) (q k) ∧ FiveSingleBlindRat (q e) (q f) (q k)
  · -- `z` guards `k`
    obtain ⟨rk, Ck⟩ := rested k K Rk.1 Rk.2
    have fg := firmOf g G (nb Ck)
    refine Or.inr (Or.inl (Or.inr ⟨R.swap, fun h' => fg ⟨(fiveEndlessRun_circ_swap H.lev).1 h'.1, (fiveQuiet_rat_swap H.lev).1 h'.2⟩, (fiveEndlessRun_circ_swap H.lev).2 Rk.1, (fiveQuiet_rat_swap H.lev).2 Rk.2, Or.inr ?_⟩))
    by_cases Cz : OnCirc (q e) (q f) (q z)
    · exact Or.inl (sixGoalEveryStart_irrSwap H.lev.symm (zc Cz))
    · exact Or.inr ⟨sixGoalComeBack_looseSwap H ⟨Q.zi, zz, Cz⟩, by rw [rk]; linarith⟩
  by_cases Rg : OnCirc (q e) (q f) (q g) ∧ FiveSingleBlindRat (q e) (q f) (q g)
  swap
  · exact Or.inl (R.firm' Rk Rg)
  right
  obtain ⟨rg, Cg⟩ := rested g G Rg.1 Rg.2
  by_cases N : ¬ InDisc (q e) (q f) (q h) ∨ SixGoalCircleIrr q e f h ∨ (SixGoalReturnsLoose q e f h ∧ q h 1 < q g 1)
  · exact Or.inl (Or.inl ⟨R, Rk, Rg.1, Rg.2, N⟩)
  right
  obtain ⟨N1, N2⟩ := not_or.1 N
  obtain ⟨N2, N3⟩ := not_or.1 N2
  have N1 := not_not.1 N1
  have rh := (Hh.at ee ef).resolve_right N2
  have hc : OnCirc (q e) (q f) (q h) := by
    by_contra h'
    exact N3 ⟨⟨Q.bi, N1, h'⟩, by rw [rh, rg]; exact hl⟩
  refine ⟨R, Rk, Rg.1, Rg.2, ?_⟩
  by_cases Dk : InDisc (p e) (p f) (p k)
  swap
  · have rk : q k = p k := K.resolve_right fun h' => Dk h'.1.disc
    refine Or.inl ⟨hc, by rw [ee, ef, rk]; exact Dk, ?_⟩
    by_cases Cz : OnCirc (q e) (q f) (q z)
    · exact Or.inl (zc Cz)
    refine Or.inr ⟨⟨Q.zi, zz, Cz⟩, by rw [rk]; exact (show q z 1 < p k 1 by linarith).ne, fun j hj m2 jm => ?_⟩
    have rj : q j = p j := by rcases hj with rfl | rfl <;> assumption
    have ji : (j ≠ e ∧ j ≠ f) ∧ j ≠ z := by rcases hj with rfl | rfl; exacts [⟨Q.bi, Q.bz⟩, ⟨Q.ai, Q.az⟩]
    have Cj : OnCirc (p e) (p f) (p j) := by
      rcases hj with rfl | rfl
      · rw [ee, ef, rh] at hc; exact hc
      · exact Cg
    rw [ee, ef] at jm ⊢
    rw [rj] at jm
    exact sixGoalAnyStart_newDeep Q hp C T L (fun h' => Dk h'.2.1) m2 ji.1.1 ji.1.2 ji.2 Cj jm
  have kd : InDisc (q e) (q f) (q k) := by
    rcases K.at ee ef with r | r
    · rw [ee, ef, r]; exact Dk
    · exact le_of_eq r.1
  have l : q z 1 < q g 1 := by rw [rg]; exact L
  by_cases Cz : OnCirc (q e) (q f) (q z)
  · exact Or.inr (Or.inl ⟨kd, N1, l, Or.inl (zc Cz)⟩)
  have Lz : SixGoalReturnsLoose q e f z := ⟨Q.zi, zz, Cz⟩
  by_cases tr : q z 1 = q k 1 ∧ q z 1 = q h 1
  swap
  · exact Or.inr (Or.inl ⟨kd, N1, l, Or.inr ⟨Lz, tr⟩⟩)
  refine Or.inr (Or.inr ⟨?_, hc, l, Lz, tr.2.le⟩)
  rcases K.at ee ef with r | r
  · exfalso; rw [r] at tr; linarith [tr.1]
  · exact r.1

end Held

section Window

variable {n m : ℕ} {c : ℕ → Config n} {col : Fin n → Fin m} {χ : Choice} {σ : ℕ → Set (Fin n)} {o : ℝ} {a b e f g h j k z : Fin n} {t u v T : ℕ}

theorem sixGoalEveryStart_insAdd (c : ℕ → Config n) (e f j : Fin n) (u t T : ℕ) : (sixGoalComeBackIns c e f j u T).card ≤ (sixGoalComeBackIns c e f j u t).card + (sixGoalComeBackIns c e f j t T).card := by
  refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
  have r5 := Finset.mem_Ico.1 r1
  rcases Nat.lt_or_ge r t with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r5.1, h⟩, r2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, r5.2⟩, r2⟩)

theorem sixGoalEveryStart_insOne (c : ℕ → Config n) (e f j : Fin n) (t : ℕ) : (sixGoalComeBackIns c e f j t (t + 1)).card ≤ 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem sixGoalEveryStart_insNone (h : ¬ InDisc (c t e) (c t f) (c t j) → ¬ InDisc (c (t + 1) e) (c (t + 1) f) (c (t + 1) j)) : (sixGoalComeBackIns c e f j t (t + 1)).card = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun r hr => ?_)
  obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
  have r3 := Finset.mem_Ico.1 r1
  rw [show r = t by omega] at r2
  exact h r2.1 r2.2

theorem sixGoalEveryStart_insSwap (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f) (j : Fin n) : sixGoalComeBackIns c e f j u T = sixGoalComeBackIns c f e j u T := by
  refine Finset.filter_congr fun r hr => ?_
  have r1 := Finset.mem_Ico.1 hr
  exact and_congr (not_congr (fiveQuiet_disc_swap (pr r r1.1 r1.2.le).lev.symm)) (fiveQuiet_disc_swap (pr (r + 1) (by omega) (by omega)).lev.symm)

/-- **Guard over a window**, for every choice: at some round of it the state is Row and up to then `j` came in at most once; or it is Guard to the end, and `j` came in at most once. -/
theorem sixGoalEveryStart_guardRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalEveryStartGuard o (c u) e f k z h g) (je : j ≠ e) (jf : j ≠ f) (uT : u ≤ T) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) :
    (∃ t, u ≤ t ∧ t ≤ T ∧ SixGoalComeBackRow col o (c t) e f k z h g ∧ (sixGoalComeBackIns c e f j u t).card ≤ 1) ∨
      (SixGoalEveryStartGuard o (c T) e f k z h g ∧ ((sixGoalComeBackIns c e f j u T).card = 0 ∨ ((sixGoalComeBackIns c e f j u T).card ≤ 1 ∧ SixGoalEveryStartSpent (c T) e f k z h j))) := by
  induction T, uT using Nat.le_induction with
  | base => exact Or.inr ⟨S, Or.inl (by simp [sixGoalComeBackIns])⟩
  | succ T h1 ih =>
    rcases ih (fun r a1 a2 => pr r a1 (by omega)) (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => ins r a1 (by omega)) with ⟨t, t1, t2, t3⟩ | ⟨S', K⟩
    · exact Or.inl ⟨t, t1, by omega, t3⟩
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨v, hv⟩ := ins T h1 (by omega)
    obtain ⟨ee, ef⟩ := rest T h1 (by omega)
    obtain ⟨P1, P2⟩ := S'.spent hχ (hr.inj T) hs hv es ee ef je jf
    have add := sixGoalEveryStart_insAdd c e f j u T (T + 1)
    have one := sixGoalEveryStart_insOne c e f j T
    have key : (sixGoalComeBackIns c e f j u (T + 1)).card = 0 ∨ ((sixGoalComeBackIns c e f j u (T + 1)).card ≤ 1 ∧ SixGoalEveryStartSpent (c (T + 1)) e f k z h j) := by
      by_cases A : ¬ InDisc (c T e) (c T f) (c T j) ∧ InDisc (c (T + 1) e) (c (T + 1) f) (c (T + 1) j)
      · obtain ⟨q1, q2⟩ := P2 A.1 A.2
        have := K.resolve_right fun h => q1 h.2
        exact Or.inr ⟨by omega, q2⟩
      · have z0 := sixGoalEveryStart_insNone (c := c) (e := e) (f := f) (j := j) (t := T) fun h h' => A ⟨h, h'⟩
        rcases K with K | ⟨K, K'⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, P1 K'⟩
    rcases S'.next hχ (hr.inj T) hs hv es (pr (T + 1) (by omega) le_rfl) ee ef with R | ⟨S'', -⟩
    · exact Or.inl ⟨T + 1, by omega, le_rfl, R, by rcases key with h | h <;> omega⟩
    · exact Or.inr ⟨S'', key⟩

/-- **At most three ways in from Guard**, for every choice and all colours, while somebody is strictly inside. -/
theorem sixGoalEveryStart_guardIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalEveryStartGuard o (c u) e f k z h g) (je : j ≠ e) (jf : j ≠ f) (uT : u ≤ T) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) : (sixGoalComeBackIns c e f j u T).card ≤ 3 := by
  rcases sixGoalEveryStart_guardRun hχ hr S je jf uT pr rest ins with ⟨t, t1, t2, R, h⟩ | ⟨-, h | h⟩
  · have := sixGoalComeBack_twoInsRow (T := T) hχ hr R (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => rest r (by omega) a2) (fun r a1 a2 => ins r (by omega) a2) je jf
    have := sixGoalEveryStart_insAdd c e f j u t T
    omega
  · omega
  · omega

theorem sixGoalEveryStart_bothIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalEveryStartBoth o (c u) e f k z h g) (je : j ≠ e) (jf : j ≠ f) (uT : u ≤ T) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) : (sixGoalComeBackIns c e f j u T).card ≤ 3 := by
  rcases S with S | S
  · exact sixGoalEveryStart_guardIns hχ hr S je jf uT pr rest ins
  · rw [sixGoalEveryStart_insSwap pr j]
    exact sixGoalEveryStart_guardIns hχ hr S jf je uT (fun r a1 a2 => Pair.swap (pr r a1 a2)) (fun r a1 a2 => (rest r a1 a2).symm) fun r a1 a2 => by
      obtain ⟨v, hv⟩ := ins r a1 a2; exact ⟨v, sixGoalComeBack_looseSwap (pr r a1 a2.le) hv⟩

/-- **At most three ways in from Held**, for every choice and all colours, while somebody is strictly inside. -/
theorem sixGoalEveryStart_heldIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalEveryStartHeld m o (c u) e f k z h g) (je : j ≠ e) (jf : j ≠ f) (uT : u ≤ T) (pr : ∀ r, u ≤ r → r ≤ T → Pair o (c r) e f)
    (rest : ∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) : (sixGoalComeBackIns c e f j u T).card ≤ 3 := by
  have key : ∀ t, u ≤ t → t ≤ T → (∃ t', u ≤ t' ∧ t' ≤ T ∧ (sixGoalComeBackIns c e f j u t').card = 0 ∧ (t' = T ∨ SixGoalComeBackRow col o (c t') e f k z h g ∨ SixGoalEveryStartGuard o (c t') e f k z h g)) ∨
      (SixGoalEveryStartHeld m o (c t) e f k z h g ∧ (sixGoalComeBackIns c e f j u t).card = 0) := by
    intro t ut
    induction t, ut using Nat.le_induction with
    | base => exact fun _ => Or.inr ⟨S, by simp [sixGoalComeBackIns]⟩
    | succ t ut ih =>
      intro tT
      rcases ih (by omega) with h | ⟨S', h⟩
      · exact Or.inl h
      obtain ⟨s, hs, es⟩ := hr.step t
      obtain ⟨v, hv⟩ := ins t ut (by omega)
      obtain ⟨ee, ef⟩ := rest t ut (by omega)
      have add := sixGoalEveryStart_insAdd c e f j u t (t + 1)
      have z0 := sixGoalEveryStart_insNone (c := c) (S'.noIn hχ (hr.inj t) hs hv es ee ef je jf)
      have z1 : (sixGoalComeBackIns c e f j u (t + 1)).card = 0 := by omega
      rcases S'.next hχ (hr.inj t) hs hv es (pr (t + 1) (by omega) tT) ee ef with h' | h' | h' | h'
      · refine Or.inl ⟨t + 1, by omega, tT, z1, Or.inl ?_⟩
        by_contra hn
        obtain ⟨v, hv⟩ := ins (t + 1) (by omega) (by omega)
        exact h' v hv
      · exact Or.inl ⟨t + 1, by omega, tT, z1, Or.inr (Or.inl h')⟩
      · exact Or.inl ⟨t + 1, by omega, tT, z1, Or.inr (Or.inr h')⟩
      · exact Or.inr ⟨h', z1⟩
  rcases key T uT le_rfl with ⟨t, t1, t2, h, K⟩ | ⟨-, h⟩
  swap
  · omega
  have add := sixGoalEveryStart_insAdd c e f j u t T
  rcases K with rfl | R | G
  · omega
  · have := sixGoalComeBack_twoInsRow (T := T) hχ hr R (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => rest r (by omega) a2) (fun r a1 a2 => ins r (by omega) a2) je jf
    omega
  · have := sixGoalEveryStart_guardIns hχ hr G je jf t2 (fun r a1 a2 => pr r (by omega) a2) (fun r a1 a2 => rest r (by omega) a2) (fun r a1 a2 => ins r (by omega) a2)
    omega

/-- **At most four ways in while somebody is strictly inside, from any start and for all colours**, for every choice: four robots between the ends; from `u` to `T` the ends rest, and in every round before `T` somebody is strictly inside.
Nothing is asked of the colours of the ends. -/
theorem sixGoalEveryStart_insideIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (ins : ∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) a b v) (hj : j ∈ fiveQuietInner a b) :
    (sixGoalComeBackIns c a b j u T).card ≤ 4 := by
  by_cases h0 : (sixGoalComeBackIns c a b j u T).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 h0]; simp
  obtain ⟨x, hx⟩ : ∃ x, x = (sixGoalComeBackIns c a b j u T).min' h0 := ⟨_, rfl⟩
  have mx : x ∈ sixGoalComeBackIns c a b j u T := by rw [hx]; exact Finset.min'_mem _ h0
  obtain ⟨x0, x1, x2⟩ := Finset.mem_filter.1 mx
  have x0 := Finset.mem_Ico.1 x0
  have first : (sixGoalComeBackIns c a b j u x).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun r hr => ?_)
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
    have r1 := Finset.mem_Ico.1 r1
    have : x ≤ r := by rw [hx]; exact Finset.min'_le _ r (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1.1, r1.2.trans x0.2⟩, r2⟩)
    omega
  have a1 := sixGoalEveryStart_insAdd c a b j u x (x + 1)
  have a2 := sixGoalEveryStart_insAdd c a b j u (x + 1) T
  have a3 := sixGoalEveryStart_insOne c a b j x
  suffices (sixGoalComeBackIns c a b j (x + 1) T).card ≤ 3 by omega
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  obtain ⟨s, hs, es⟩ := hr.step x
  obtain ⟨ee, ef⟩ := still x x0.1 x0.2
  have into := x2
  rw [ee, ef] at into
  have hm : step5 χ n m col (σ x) s (c x) j ≠ c x j := fun h => x1 (by rw [es, h] at into; exact into)
  have ut : u ≤ x + 1 := by omega
  obtain ⟨g', h', k', B⟩ := sixGoalInside_base four hj (pr x x0.1 x0.2.le) x1
  have go : ∀ {o : ℝ} {e f : Fin n} {g h k : Fin n}, SixGoalSecondShape o (c x) e f j g h k (step5 χ n m col (σ x) s (c x) j) → (∀ r, u ≤ r → r ≤ T → Pair o (c r) e f) → (∀ r, u ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f) →
      (∀ r, u ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v) → InDisc (c x e) (c x f) (c (x + 1) j) → j ≠ e → j ≠ f → (sixGoalComeBackIns c e f j (x + 1) T).card ≤ 3 := fun {o e f g h k} Q pr still ins into je jf => by
    obtain ⟨ee, ef⟩ := still x x0.1 x0.2
    have p' : ∀ r, x + 1 ≤ r → r ≤ T → Pair o (c r) e f := fun r a1 a2 => pr r (by omega) a2
    have s' : ∀ r, x + 1 ≤ r → r < T → c (r + 1) e = c r e ∧ c (r + 1) f = c r f := fun r a1 a2 => still r (by omega) a2
    have i' : ∀ r, x + 1 ≤ r → r < T → ∃ v, SixGoalReturnsLoose (c r) e f v := fun r a1 a2 => ins r (by omega) a2
    rcases sixGoalEveryStart_wayIn Q hχ (hr.inj x) hs es (pr (x + 1) ut (by omega)) ee ef into with R | R | R
    · exact (sixGoalComeBack_twoInsRow hχ hr R p' s' i' je jf).trans (by omega)
    · exact sixGoalEveryStart_bothIns hχ hr R je jf (by omega) p' s' i'
    · exact sixGoalEveryStart_heldIns hχ hr R je jf (by omega) p' s' i'
  rcases sixGoalSecond_shape B hχ (hr.inj x) hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact go Q pr still ins into ja jb
  · rw [sixGoalEveryStart_insSwap (fun r a1 a2 => pr r (by omega) a2) j]
    exact go Q (fun r a1 a2 => Pair.swap (pr r a1 a2)) (fun r a1 a2 => (still r a1 a2).symm) (fun r a1 a2 => by obtain ⟨v, hv⟩ := ins r a1 a2; exact ⟨v, sixGoalComeBack_looseSwap (pr r a1 a2.le) hv⟩)
      ((fiveQuiet_disc_swap (pr x x0.1 x0.2.le).lev.symm).1 into) jb ja

end Window

section Moves

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice} {a b z : P} {S : Finset P} {V : Finset (P × Fin m)}

/-- **How far a robot strictly inside sinks**, for every choice, over the ends `a`, `b` of its view: it rests, or goes to the circle, or goes down by less than a third of the way to the nearest robot and of the way to the next column; and it goes towards the middle column. -/
theorem sixGoalEveryStart_sinkFrame (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hC : ¬ OnCirc a b z)
    {X : P} (eX : midRule5By χ a b z V (V.image Prod.fst) = X) (hne : X ≠ z) :
    (OnCirc a b X ∨ (z 1 - near z (V.image Prod.fst) / 3 < X 1 ∧ z 1 - horiz z (V.image Prod.fst) / 3 < X 1)) ∧ (z 0 ≤ midX a b → z 0 < X 0) ∧ (midX a b < z 0 → X 0 < z 0) := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have k1 := horiz_pos hc
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at eX
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at eX; exact absurd eX.symm hne
  rw [ite_eq_right c1, ite_eq_right hC] at eX
  unfold looseRule5By at eX
  by_cases d1 : InDisc a b z
  swap
  · rw [ite_eq_left d1] at eX; exact absurd eX.symm hne
  rw [ite_eq_right (not_not.2 d1)] at eX
  split_ifs at eX with d2 d3
  · exact absurd eX.symm hne
  · have h2 := (sink_low (a := a) (b := b) hχ hc hz).2
    rw [eX] at h2
    have m1 := min_le_left (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst))
    have m2 := min_le_right (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst))
    refine ⟨Or.inr ⟨by linarith, by linarith⟩, ?_⟩
    obtain ⟨w, hw, e⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ fun w => (!₂[z 0 + w.1 * (inward a b z * (horiz z (V.image Prod.fst) / 3)), z 1 - w.2 * (min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3)] : P)
    have e' : X = !₂[z 0 + w.1 * (inward a b z * (horiz z (V.image Prod.fst) / 3)), z 1 - w.2 * (min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3)] := eX.symm.trans e
    exact (FiveDistinct.inward_step (a := a) (b := b) (S := V.image Prod.fst) hw.1.1 hw.1.2 (by positivity) le_rfl (by rw [e']; simp)).2.2
  · have k2 := gap_pos hab d1 hC
    refine ⟨Or.inl (by rw [← eX]; exact (down_low hχ hc hab d1 hC hlt).1), ?_⟩
    obtain ⟨w, hw, e⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ fun w => lower a b (z 0 + w.1 * (inward a b z * min (horiz z (V.image Prod.fst) / 3) (gap a b z)))
    have e' : X = lower a b (z 0 + w.1 * (inward a b z * min (horiz z (V.image Prod.fst) / 3) (gap a b z))) := eX.symm.trans e
    exact (FiveDistinct.inward_step (a := a) (b := b) (S := V.image Prod.fst) hw.1.1 hw.1.2 (lt_min (by positivity) k2) (min_le_left _ _) (by rw [e']; simp [lower])).2.2

/-- **Where a dive ends**, with somebody in sight off the circle, in the frame of the robot: at most `1 - 1 / m` radii from the centre, at most `1 / (8 m)` radii to the side; and it starts near the middle column. -/
theorem sixGoalEveryStart_diveEnd {q : Config n} {a b : Fin n} (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (lo : ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ i ∧ SeesOpaque q i v ∧ ¬ OnCirc (q a) (q b) (q v)) (low : ∀ v, v ≠ a → v ≠ b → q v 1 < q a 1) {X : P}
    (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) :
    X = q i ∨ OnCirc (q a) (q b) X ∨ (2 ≤ m ∧ |q i 0 - midX (q a) (q b)| < 4 / 5 / m * radius (q a) (q b) ∧ |X 0 - q i 0| ≤ radius (q a) (q b) / (8 * m) ∧
      (X 0 - midX (q a) (q b)) ^ 2 + (X 1 - q a 1) ^ 2 ≤ ((1 - 1 / m) * radius (q a) (q b)) ^ 2) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have slide := (fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt).1
  obtain ⟨v, va, vb, vi, sv, nv⟩ := lo
  have mv : q v ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨v, vi, sv, rfl⟩
  have hw : Loose (q a) (q b) ((globalView col q i).image Prod.fst) (q v) := ⟨mv, hq.ne va, hq.ne vb, low v va vb, nv⟩
  by_cases hne : X = q i
  · exact Or.inl hne
  obtain ⟨-, -, F⟩ := sixGoalAnyStart_frame (col := col) hm hχ hq hl hab ia ib sa sb hlt hC ⟨_, hw⟩ eX hne
  rcases F with ⟨h1, -⟩ | ⟨m2, near, -, -⟩
  · exact Or.inr (Or.inl h1)
  right
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at eX
  by_cases c1 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c1] at eX; exact absurd eX.symm hne
  rw [ite_eq_right c1, ite_eq_left hC] at eX
  unfold circleRule5By at eX
  by_cases d1 : (∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y) ∨ (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))
  swap
  · rw [ite_eq_right d1] at eX
    split_ifs at eX
    · rw [← eX]; exact Or.inl slide
    · exact absurd eX.symm hne
    · rw [← eX]; exact Or.inl slide
    · exact absurd eX.symm hne
  rw [ite_eq_left d1] at eX
  obtain ⟨-, hL⟩ := d1.resolve_left fun h => h _ hw
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact absurd eX.symm hne
  | project => exact absurd h (fiveSingleBlind_project hL)
  | go u =>
    exfalso
    rcases long_circ (globalView col q i) hab (not_exists.1 (not_or.1 c1).2) d1 h _ mv with e | e | e
    exacts [va (hq e), vb (hq e), nv e.1]
  | jump r =>
    rw [h] at eX
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab (globalView col q i) hL' hU
    rw [← hr] at r0 r1 r2
    have rm : r ≤ 1 - 1 / m := by
      have hkm : (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k ≤ m := k_le _
      have hU2 := hU.2
      rw [hr]
      generalize (chart (viewAt (q a) (q b) (q i) (globalView col q i))).sect _ = s at hU2 ⊢
      generalize (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k = k at hkm hU2 ⊢
      have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have h1 : (s : ℝ) + 1 ≤ k := by exact_mod_cast hU2
      have h2 : (s : ℝ) / k ≤ 1 - 1 / k := by rw [div_le_iff₀ hK, sub_mul, one_div, inv_mul_cancel₀ hK.ne']; linarith
      have h3 : 1 / (m : ℝ) ≤ 1 / k := one_div_le_one_div_of_le hK (by exact_mod_cast hkm)
      linarith
    obtain ⟨g1, g2⟩ := sixGoalAnyStart_diveAt (z := q i) hm hab ha hb r0 r2 (show dive m (q a) (q b) (q i) ((globalView col q i).image Prod.fst) r = X from eX)
    have hR := radius_pos' hab
    exact Or.inr ⟨m2, near, g2, by rw [g1]; exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right rm hR.le) 2⟩

end Moves

section MovesPlane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f i j v : Fin n}

/-- **How far a robot strictly inside sinks**, in the plane: it goes to the circle, or down by less than a third of the horizontal way to every robot in another column, and of the way down to every robot in sight in its own column; and it goes
towards the middle column. -/
theorem sixGoalEveryStart_sink (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : ¬ OnCirc (p e) (p f) (p j)) (hj : step5 χ n m col τ s p j ≠ p j) :
    (OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨ ((∀ v, p v 0 ≠ p j 0 → p j 1 - |p v 0 - p j 0| / 3 < step5 χ n m col τ s p j 1) ∧
      ∀ v, v ≠ j → SeesOpaque p j v → p v 0 = p j 0 → p j 1 - |p v 1 - p j 1| / 3 < step5 χ n m col τ s p j 1)) ∧
      0 < (midX (p e) (p f) - p j 0) * (step5 χ n m col τ s p j 0 - p j 0) + (if p j 0 = midX (p e) (p f) then 1 else 0) := by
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
  have ab : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s2 : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have mid : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p e) (p f) := by
    rw [k0, k0]; unfold midX; simp only [flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have rad : radius (fl (s j) p a) (fl (s j) p b) = radius (p e) (p f) := by
    rw [k0, k0]; unfold radius; simp only [flip_zero']
    rw [← mul_sub, abs_mul, ab, one_mul]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [abs_sub_comm]
  have dab : ∀ y : P, |Program.flip (s j) y 0 - midX (fl (s j) p a) (fl (s j) p b)| = |y 0 - midX (p e) (p f)| := fun y => by rw [mid, flip_zero', ← mul_sub, abs_mul, ab, one_mul]
  have hl1 : fl (s j) p a 1 = p e 1 := by
    rw [k0, flip_one']; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    exact H.lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have hne : Program.flip (s j) (step5 χ n m col τ s p j) ≠ fl (s j) p j := fun h => hj (by
    have := congrArg (Program.flip (s j)) h
    rwa [Program.flip_flip (hs j), k0, Program.flip_flip (hs j)] at this)
  obtain ⟨M, I1, I2⟩ := sixGoalEveryStart_sinkFrame (V := globalView col (fl (s j) p) j) hχ B.level B.lt (mem a ja.symm sa) (mem b jb.symm sb) (own_not hq) (low j ja jb) (fun h => hC ((cv _).1 h)) (hr.symm.trans hx.symm) hne
  refine ⟨?_, ?_⟩
  · rcases M with M | ⟨h1, h2⟩
    · exact Or.inl ((cv _).1 M)
    right
    constructor
    · intro v hv
      have h3 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := v) (by simp only [flip_zero']; exact fun h => hv (mul_left_cancel₀ s0 h))
      simp only [flip_zero', flip_one', ← mul_sub, abs_mul, ab, one_mul] at h2 h3
      linarith
    · intro v vj sv' hv
      have h3 := fiveQuiet_near (mem v vj sv') (z := fl (s j) p j) (by simp only [flip_zero', hv])
      simp only [flip_one'] at h1 h3
      linarith
  · rw [mid] at I1 I2
    simp only [flip_zero'] at I1 I2
    by_cases h : p j 0 = midX (p e) (p f)
    · rw [ite_eq_left h, h]; simp
    rw [ite_eq_right h, add_zero]
    rcases hs j with h' | h' <;> rw [h'] at I1 I2
    · rcases lt_or_gt_of_ne h with h3 | h3
      · have := I1 (by linarith); exact mul_pos (by linarith) (by linarith)
      · have := I2 (by linarith); exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne h with h3 | h3
      · have := I2 (by linarith); exact mul_pos (by linarith) (by linarith)
      · have := I1 (by linarith); exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **Where a dive ends**, in the plane, while a robot in sight is off the circle: at most `1 - 1 / m` radii from the centre, at most `1 / (8 m)` radii to the side; and it starts nearer than `4 / (5 m)` radii to the middle column. -/
theorem sixGoalEveryStart_diveTo (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (se : SeesOpaque p j e) (sf : SeesOpaque p j f) (hC : OnCirc (p e) (p f) (p j))
    (lo : ∃ v, v ≠ e ∧ v ≠ f ∧ v ≠ j ∧ SeesOpaque p j v ∧ ¬ OnCirc (p e) (p f) (p v)) (hj : step5 χ n m col τ s p j ≠ p j) :
    OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∨ (2 ≤ m ∧ |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f) ∧ |step5 χ n m col τ s p j 0 - p j 0| ≤ radius (p e) (p f) / (8 * m) ∧
      (step5 χ n m col τ s p j 0 - midX (p e) (p f)) ^ 2 + (step5 χ n m col τ s p j 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2) := by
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
  have ab : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s2 : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have mid : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p e) (p f) := by
    rw [k0, k0]; unfold midX; simp only [flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have rad : radius (fl (s j) p a) (fl (s j) p b) = radius (p e) (p f) := by
    rw [k0, k0]; unfold radius; simp only [flip_zero']
    rw [← mul_sub, abs_mul, ab, one_mul]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [abs_sub_comm]
  have dab : ∀ y : P, |Program.flip (s j) y 0 - midX (fl (s j) p a) (fl (s j) p b)| = |y 0 - midX (p e) (p f)| := fun y => by rw [mid, flip_zero', ← mul_sub, abs_mul, ab, one_mul]
  have hl1 : fl (s j) p a 1 = p e 1 := by
    rw [k0, flip_one']; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    exact H.lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have hne : Program.flip (s j) (step5 χ n m col τ s p j) ≠ fl (s j) p j := fun h => hj (by
    have := congrArg (Program.flip (s j)) h
    rwa [Program.flip_flip (hs j), k0, Program.flip_flip (hs j)] at this)
  obtain ⟨v, ve, vf, vj, sv', nv⟩ := lo
  rcases sixGoalEveryStart_diveEnd (χ := χ) (col := col) (Fin.pos (col j)) hχ hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 hC) ⟨v, by rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption,
      by rcases hAB with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption, vj, (sv v).2 sv', fun h => nv ((cv _).1 h)⟩ low (hr.symm.trans hx.symm) with h | h | ⟨h1, h2, h3, h4⟩
  · exact absurd h hne
  · exact Or.inl ((cv _).1 h)
  · right
    rw [k0 j, dab, rad] at h2
    rw [← sq_abs, dab, sq_abs, rad, hl1, flip_one'] at h4
    rw [rad] at h3
    simp only [flip_zero', ← mul_sub, abs_mul, ab, one_mul] at h3
    exact ⟨h1, h2, h3, h4⟩

/-! ## Places near the middle of the disc: numbers only -/

/-- **A small disc over two places near the middle column**: whoever is in the disc over two places at the depth `d`, at most `L` from the middle column, is at most `d + L` from the centre. -/
theorem sixGoalEveryStart_smallDisc {d k g L x y : ℝ} (d0 : 0 ≤ d) (hk : -L ≤ k) (hg : g ≤ L) (kg : k ≤ g) (h : (x - (k + g) / 2) ^ 2 + (y - d) ^ 2 ≤ ((g - k) / 2) ^ 2) : x ^ 2 + y ^ 2 ≤ (d + L) ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = (k + g) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (g - k) / 2 := ⟨_, rfl⟩
  rw [← hM, ← hr] at h
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have h1 : |M| + r ≤ L := by
    rcases abs_cases M with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have M0 := abs_nonneg M
  -- the centre `(M, d)` is at most `d + |M|` from the middle
  obtain ⟨u, hu⟩ : ∃ u, u = x - M := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - d := ⟨_, rfl⟩
  rw [← hu, ← hv] at h
  have ex : x = M + u := by rw [hu]; ring
  have ey : y = d + v := by rw [hv]; ring
  have h2 : M * u + d * v ≤ (d + |M|) * r := by
    refine abs_le_of_sq_le_sq' (a := M * u + d * v) (b := (d + |M|) * r) ?_ (by positivity) |>.2
    have c1 : (M * u + d * v) ^ 2 ≤ (M ^ 2 + d ^ 2) * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (M * v - d * u)]
    have c2 : (M ^ 2 + d ^ 2) * (u ^ 2 + v ^ 2) ≤ (M ^ 2 + d ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
    have c3 : (M ^ 2 + d ^ 2) * r ^ 2 ≤ (d + |M|) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_abs M, mul_nonneg d0 M0]) (sq_nonneg r)
    rw [mul_pow]; linarith
  have h3 : x ^ 2 + y ^ 2 ≤ (d + |M| + r) ^ 2 := by rw [ex, ey]; nlinarith [sq_abs M, mul_nonneg d0 M0]
  exact h3.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- A robot of the circle at most `2 w` radii from the middle column is deeper than `1 - 5 w / 4` radii. -/
theorem sixGoalEveryStart_low {w R u d : ℝ} (w0 : 0 < w) (w1 : w ≤ 2 / 5) (hR : 0 < R) (d0 : 0 < d) (hu : |u| ≤ 2 * w * R) (c : u ^ 2 + d ^ 2 = R ^ 2) : (1 - 5 / 4 * w) * R < d := by
  refine lt_of_pow_lt_pow_left₀ 2 d0.le ?_
  have h1 : u ^ 2 ≤ (2 * w * R) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h2 : ((1 - 5 / 4 * w) * R) ^ 2 < (1 - 4 * w ^ 2) * R ^ 2 := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  nlinarith

end MovesPlane

/-! ## The first round with a dive: all four on the circle before it -/

section First

variable {n m : ℕ} {col : Fin n → Fin m} {i l : Fin n} {χ : Choice}

/-- **No leader when somebody dives**: a dive is commanded only by a grid without leaders. -/
theorem sixGoalEveryStart_unled {E : View m} {g : Prop} {r : ℝ} (h : act3 E g = .jump r) : E.GridOK ∧ ¬ E.Arc E.me ∧ ¬ E.arcs.Nonempty := by
  have hp : E.pack ≠ .jump r := by unfold View.pack; split_ifs <;> simp
  have hl : lead3 E ≠ .jump r := by unfold lead3 leadTwo3 leadOne3; split_ifs <;> simp
  have hf : follow3 E g ≠ .jump r := by unfold follow3; split_ifs <;> simp
  unfold act3 at h
  split_ifs at h with c1 c2 c3 c4 c5 c6
  · exact absurd h hl
  · exact absurd h hf
  · exact ⟨c3, c4, c5⟩
  · exact absurd h hp

/-- **All robots of the circle are on grid points of the chart, and nobody is a leader.** -/
def SixGoalEveryStartGrid (m : ℕ) (q : Config n) (a b : Fin n) : Prop :=
  ∀ l ∈ Bod q a b, ¬ (Num q m a b).Arc (cp (Num q m a b) (q a) (q b) (q l)) ∧ 0 < (Num q m a b).idx (cp (Num q m a b) (q a) (q b) (q l))

/-- A dive ends further from the middle column than it starts. -/
theorem sixGoalEveryStart_diveAway (hm : 0 < m) {a b z : P} {S : Finset P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) {r : ℝ} {X : P} (eX : dive m a b z S r = X) :
    (z 0 - midX a b) ^ 2 < (X 0 - midX a b) ^ 2 := by
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have ps : ∀ x, 0 < horiz x (insert z S) := fun x => by
    by_cases h : a 0 = x 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by unfold diveStep; exact lt_min (div_pos (lt_min (ps _) (ps _)) (by norm_num)) (by positivity)
  have hw := (chooseTwo_unit (DiveOK m a b z (insert z S) r)).1.1
  have h := away_sq (a := a) (b := b) (z := z) (mul_pos hw p4)
  rw [← eX]
  unfold dive diveAt
  simp only [lower, Matrix.cons_val_zero]
  rw [mul_assoc]; exact h

/-- The round in the frame of one robot, with a full semicircle in sight: from a grid without leaders it rests, dives, or goes to a place of the circle that is not higher than any robot of it; and if it dives the grid has no leaders. -/
theorem sixGoalEveryStart_firstFrame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {X : P} (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) (hne : X ≠ q i) :
    (¬ OnCirc (q a) (q b) X → SixGoalEveryStartGrid m q a b ∧ (q i 0 - midX (q a) (q b)) ^ 2 < (X 0 - midX (q a) (q b)) ^ 2 ∧ |X 0 - q i 0| ≤ radius (q a) (q b) / (8 * m)) ∧
      (SixGoalEveryStartGrid m q a b → OnCirc (q a) (q b) X → ∀ l ∈ Bod q a b, X 1 ≤ q l 1) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hR := radius_pos' hab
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
  have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
  have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans eN
  have H := reads_cv (col := col) hm hq hl hab hi si hlow
  have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
  have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
  have me : (cv q col a b i).me = cp (Num q m a b) (q a) (q b) (q i) := H.me
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact absurd eX.symm hne
  | project =>
    rw [h] at eX
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fiveQuiet_slide _ _ _ _
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
    have hX : OnCirc (q a) (q b) X := by rw [← eX]; show OnCirc _ _ (slide _ _ _ _); rw [e]; exact h1
    refine ⟨fun h' => absurd hX h', fun G _ => ?_⟩
    -- with the grid nobody is moved by `pack`
    exfalso
    have gr : (cv q col a b i).GridOK := H.gridOK.2 ⟨fun j hj j' hj' _ A _ => absurd (by rw [arc_num hN] at A; exact A) (G j hj).1, fun j hj => Or.inr (by rw [idx_num hN]; exact (G j hj).2)⟩
    have na : ¬ (cv q col a b i).Arc (cv q col a b i).me := by rw [me, arc_num hN]; exact (G i hi).1
    have ne' : ¬ (cv q col a b i).arcs.Nonempty := fun ⟨o, ho⟩ => by
      obtain ⟨j, hj, -, A, -⟩ := H.mem_arcs.1 ho
      rw [arc_num hN] at A; exact (G j hj).1 A
    change act3 (cv q col a b i) _ = _ at h
    unfold act3 unled3 goIn3 at h
    split_ifs at h
  | jump r =>
    rw [h] at eX
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab (globalView col q i) hL' hU
    rw [← hr] at r0 r1 r2
    have eX' : dive m (q a) (q b) (q i) ((globalView col q i).image Prod.fst) r = X := eX
    obtain ⟨u1, u2, u3⟩ := sixGoalEveryStart_unled h
    have gb := H.gridOK.1 u1
    have G : SixGoalEveryStartGrid m q a b := fun l hl' => by
      have A : ¬ (cv q col a b i).Arc (cp (Num q m a b) (q a) (q b) (q l)) := fun A => by
        by_cases e : l = i
        · rw [e, ← me] at A; exact u2 A
        · exact u3 ⟨_, H.mem_arcs.2 ⟨l, hl', e, A, rfl⟩⟩
      have B := (gb.2 l hl').resolve_left A
      rw [arc_num hN] at A
      rw [idx_num hN] at B
      exact ⟨A, B⟩
    refine ⟨fun _ => ⟨G, sixGoalEveryStart_diveAway hm hab ha hb eX', (sixGoalAnyStart_diveAt hm hab ha hb r0 r2 eX').2⟩, fun _ hX => ?_⟩
    exfalso
    have g1 := (sixGoalAnyStart_diveAt hm hab ha hb r0 r2 eX').1
    have hk : 1 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k := by
      have : 0 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).sect ((chart (viewAt (q a) (q b) (q i) (globalView col q i))).idx (chart (viewAt (q a) (q b) (q i) (globalView col q i))).me) := Nat.succ_pos _
      have := hU.2; omega
    have r3 : r < 1 := by
      rw [hr, div_lt_one (by exact_mod_cast (show 0 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k by omega))]
      exact_mod_cast hU.2
    unfold OnCirc at hX
    rw [hX] at g1
    have := pow_lt_pow_left₀ (show r * radius (q a) (q b) < radius (q a) (q b) by nlinarith) (by positivity) two_ne_zero
    linarith
  | go v =>
    rw [h] at eX
    rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
    · exfalso
      refine hne ?_
      rw [← eX]
      replace h' : v = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v)) = q i
      rw [h3]
      have hR := hR.ne'
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    obtain ⟨g1, g2, -, g4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
    rw [eX] at g1 g2 g4
    have e4 : cp (Num q m a b) (q a) (q b) X = v := by rw [← cp_num eN]; exact g4
    refine ⟨fun h' => absurd g1 h', fun G _ l hl' => ?_⟩
    have gr : (cv q col a b i).GridOK := H.gridOK.2 ⟨fun j hj j' hj' _ A _ => absurd (by rw [arc_num hN] at A; exact A) (G j hj).1, fun j hj => Or.inr (by rw [idx_num hN]; exact (G j hj).2)⟩
    have na : ¬ (cv q col a b i).Arc (cv q col a b i).me := by rw [me, arc_num hN]; exact (G i hi).1
    have ne' : ¬ (cv q col a b i).arcs.Nonempty := fun ⟨o, ho⟩ => by
      obtain ⟨j, hj, -, A, -⟩ := H.mem_arcs.1 ho
      rw [arc_num hN] at A; exact (G j hj).1 A
    have hc : ∃ two, v = cmd2 (cv q col a b i) two := by
      change act3 (cv q col a b i) _ = _ at h
      unfold act3 unled3 goIn3 at h
      split_ifs at h
      all_goals exact ⟨_, (Act.go.inj h).symm⟩
    obtain ⟨two, hc⟩ := hc
    by_contra hlow'
    have lt := not_le.1 hlow'
    have ll := hlow l hl'
    have hh := ThreeGrid.height_bend (D := Num q m a b) hm (z := Program.unit (q a) (q b) (q l)) (z' := Program.unit (q a) (q b) X) ⟨(unit_onC hab).2 (mem_bod.1 hl').2.2, (unit_neg hab).2 ll⟩ ⟨(unit_onC hab).2 g1, (unit_neg hab).2 g2⟩
      (by unfold Program.unit; exact div_lt_div_of_pos_right (by linarith) hR)
    change (cp (Num q m a b) (q a) (q b) (q l)).2 < (cp (Num q m a b) (q a) (q b) X).2 at hh
    rw [e4] at hh
    have cl := (cp_low (D := Num q m a b) hm hab (mem_bod.1 hl').2.2 ll).1
    rcases H.cmd2_spec hm two with e | ⟨A, -⟩
    · rw [← hc] at e
      -- the place of `i` itself
      have : cp (Num q m a b) (q a) (q b) X = cp (Num q m a b) (q a) (q b) (q i) := e4.trans e
      exact hne (cp_inj (D := Num q m a b) hm hab this)
    · rw [← hc, arc_num hN] at A
      exact (G l hl').1 ⟨cl, hh.trans A.2⟩

end First

section FirstPlane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f i j l v : Fin n}

theorem sixGoalEveryStart_gridFlip {q : Config n} {a b : Fin n} (hl : q a 1 = q b 1) (G : SixGoalEveryStartGrid m q a b) : SixGoalEveryStartGrid m (fl (-1) q) b a := by
  have eB : Bod (fl (-1) q) b a = Bod q a b := by
    ext l
    rw [mem_bod, mem_bod]
    have := circ_flip (y := q l) hl.symm
    exact ⟨fun h => ⟨h.2.1, h.1, this.1 h.2.2⟩, fun h => ⟨h.2.1, h.1, this.2 h.2.2⟩⟩
  have eN : Num (fl (-1) q) m b a = Num q m a b := by unfold Num; rw [eB]
  intro l hl'
  rw [eB] at hl'
  obtain ⟨h1, h2⟩ := G l hl'
  have ec : cp (Num (fl (-1) q) m b a) (fl (-1) q b) (fl (-1) q a) (fl (-1) q l) = InnerPoint.refl (-1) (cp (Num q m a b) (q a) (q b) (q l)) := by
    rw [eN]; exact cp_flip _ hl.symm _
  rw [ec, eN]
  generalize cp (Num q m a b) (q a) (q b) (q l) = z at h1 h2
  refine ⟨fun A => h1 ⟨?_, ?_⟩, ?_⟩
  · have := A.1
    unfold OnC InnerPoint.refl at this
    unfold OnC
    simpa using this
  · have := A.2
    simpa [InnerPoint.refl] using this
  · unfold View.idx at h2 ⊢
    simpa [InnerPoint.refl] using h2

/-- Whoever is on the circle sees everybody if all four are on the circle and it moves. -/
theorem sixGoalEveryStart_seesAll (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (on : ∀ l, l ≠ e → l ≠ f → OnCirc (p e) (p f) (p l)) (je : j ≠ e) (jf : j ≠ f)
    (hj : step5 χ n m col τ s p j ≠ p j) : SeesOpaque p j e ∧ SeesOpaque p j f := by
  have no : ∀ v, ¬ SixGoalReturnsLoose p e f v := fun v h => h.2.2 (on v h.1.1 h.1.2)
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := by
    by_contra h
    obtain ⟨na, nb⟩ := not_or.1 h
    obtain ⟨a, -, h, -⟩ := sixGoalReturns_blind hp H je jf na nb (le_of_eq (on j je jf))
    exact no a h
  obtain ⟨se, sf, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs je jf so).resolve_left hj
  exact ⟨se, sf⟩

/-- The grid without leaders in the frame of sign `t`. -/
def SixGoalEveryStartGridAt (m : ℕ) (p : Config n) (e f : Fin n) (t : ℝ) : Prop :=
  ∃ a b, ((a = f ∧ b = e) ∨ (a = e ∧ b = f)) ∧ fl t p a 0 < fl t p b 0 ∧ SixGoalEveryStartGrid m (fl t p) a b

theorem sixGoalEveryStart_gridAny (H : Pair o p e f) {t t' : ℝ} (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1) (G : SixGoalEveryStartGridAt m p e f t) : SixGoalEveryStartGridAt m p e f t' := by
  by_cases h : t' = t
  · rw [h]; exact G
  have h' : t' = -1 * t := by rcases ht with a | a <;> rcases ht' with b | b <;> rw [a, b] at h ⊢ <;> first | exact absurd rfl h | norm_num
  obtain ⟨a, b, hAB, lt, g⟩ := G
  have lev : fl t p a 1 = fl t p b 1 := by
    simp only [flip_one']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [H.lev, H.lev.symm]
  have e : fl (-1) (fl t p) = fl t' p := by
    funext i
    refine P_ext ?_ ?_
    · simp only [flip_zero', h']; ring
    · simp only [flip_one']
  have g' := sixGoalEveryStart_gridFlip lev g
  rw [e] at g'
  refine ⟨b, a, hAB.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩, ?_, g'⟩
  simp only [flip_zero'] at lt ⊢
  rw [h']; linarith

/-- **One robot in a round that starts with all four on the circle**: if it leaves the circle, the grid has no leaders, and it goes away from the middle column by at most `1 / (8 m)` radii; if the grid has no leaders and it goes to a place of
the circle, this place is not higher than any robot between the ends was. -/
theorem sixGoalEveryStart_firstOne (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (on : ∀ l, l ≠ e → l ≠ f → OnCirc (p e) (p f) (p l)) (je : j ≠ e) (jf : j ≠ f)
    (hj : step5 χ n m col τ s p j ≠ p j) :
    (¬ OnCirc (p e) (p f) (step5 χ n m col τ s p j) → SixGoalEveryStartGridAt m p e f (s j) ∧ (p j 0 - midX (p e) (p f)) ^ 2 < (step5 χ n m col τ s p j 0 - midX (p e) (p f)) ^ 2 ∧
      |step5 χ n m col τ s p j 0 - p j 0| ≤ radius (p e) (p f) / (8 * m)) ∧
      (SixGoalEveryStartGridAt m p e f (s j) → OnCirc (p e) (p f) (step5 χ n m col τ s p j) → ∀ l, l ≠ e → l ≠ f → step5 χ n m col τ s p j 1 ≤ p l 1) := by
  obtain ⟨se, sf⟩ := sixGoalEveryStart_seesAll hχ hp H hs on je jf hj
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
  have ab : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s2 : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have mid : midX (fl (s j) p a) (fl (s j) p b) = s j * midX (p e) (p f) := by
    rw [k0, k0]; unfold midX; simp only [flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have rad : radius (fl (s j) p a) (fl (s j) p b) = radius (p e) (p f) := by
    rw [k0, k0]; unfold radius; simp only [flip_zero']
    rw [← mul_sub, abs_mul, ab, one_mul]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [abs_sub_comm]
  have dab : ∀ y : P, |Program.flip (s j) y 0 - midX (fl (s j) p a) (fl (s j) p b)| = |y 0 - midX (p e) (p f)| := fun y => by rw [mid, flip_zero', ← mul_sub, abs_mul, ab, one_mul]
  have hl1 : fl (s j) p a 1 = p e 1 := by
    rw [k0, flip_one']; rcases hAB with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    exact H.lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have hne : Program.flip (s j) (step5 χ n m col τ s p j) ≠ fl (s j) p j := fun h => hj (by
    have := congrArg (Program.flip (s j)) h
    rwa [Program.flip_flip (hs j), k0, Program.flip_flip (hs j)] at this)
  have ne' : ∀ {w}, w ≠ e → w ≠ f → w ≠ a ∧ w ≠ b := fun h1 h2 => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> constructor <;> assumption
  have ne'' : ∀ {w}, w ≠ a → w ≠ b → w ≠ e ∧ w ≠ f := fun h1 h2 => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h1 <;> rw [h4] at h2 <;> constructor <;> assumption
  obtain ⟨F1, F2⟩ := sixGoalEveryStart_firstFrame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a).2 sa) ((sv b).2 sb) (low j ja jb) ((cv _).2 (on j je jf)) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    exact Or.inr (Or.inr ⟨(cv _).2 (on k (ne'' ka kb).1 (ne'' ka kb).2), low k ka kb⟩)) (hr.symm.trans hx.symm) hne
  constructor
  · intro h
    obtain ⟨g1, g2, g3⟩ := F1 fun h' => h ((cv _).1 h')
    refine ⟨⟨a, b, hAB, B.lt, g1⟩, ?_, ?_⟩
    · rw [← sq_abs, dab, sq_abs, ← sq_abs (Program.flip (s j) _ 0 - _), dab, sq_abs] at g2; exact g2
    · rw [rad] at g3
      simp only [flip_zero', ← mul_sub, abs_mul, ab, one_mul] at g3; exact g3
  · rintro ⟨a', b', hAB', lt', G⟩ C l le lf
    have : a' = a ∧ b' = b := by
      have lt := B.lt
      rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hAB' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2] at lt <;> rw [h3, h4] at lt' ⊢ <;> rw [h1, h2] <;> first | exact ⟨rfl, rfl⟩ | exact absurd lt (not_lt.2 lt'.le)
    rw [this.1, this.2] at G
    have := F2 G ((cv _).2 C) l (mem_bod.2 ⟨(ne' le lf).1, (ne' le lf).2, (cv _).2 (on l le lf)⟩)
    simpa only [flip_one'] using this

/-- **The first round with a dive**, for every choice: all four are on the circle before it and somebody is off it after it.  Then all four were nearer than `4 / (5 m)` radii to the middle column; and each of them rests; or goes to a place of
the circle that is not higher than any of the four was; or dives: at most `1 - 1 / m` radii from the centre, away from the middle column by at most `1 / (8 m)` radii, and by less than a third of the way to every other column. -/
theorem sixGoalEveryStart_first (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (on : ∀ l, l ≠ e → l ≠ f → OnCirc (p e) (p f) (p l)) (je : j ≠ e) (jf : j ≠ f)
    (off : ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p j)) :
    2 ≤ m ∧ (∀ l, l ≠ e → l ≠ f → |p l 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f)) ∧ ∀ i, i ≠ e → i ≠ f → step5 χ n m col τ s p i = p i ∨
      (OnCirc (p e) (p f) (step5 χ n m col τ s p i) ∧ ∀ l, l ≠ e → l ≠ f → step5 χ n m col τ s p i 1 ≤ p l 1) ∨
      (¬ OnCirc (p e) (p f) (step5 χ n m col τ s p i) ∧ (step5 χ n m col τ s p i 0 - midX (p e) (p f)) ^ 2 + (step5 χ n m col τ s p i 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2 ∧
        (p i 0 - midX (p e) (p f)) ^ 2 < (step5 χ n m col τ s p i 0 - midX (p e) (p f)) ^ 2 ∧ |step5 χ n m col τ s p i 0 - p i 0| ≤ radius (p e) (p f) / (8 * m) ∧
        ∀ r, p r 0 ≠ p i 0 → |step5 χ n m col τ s p i 0 - p i 0| < |p r 0 - p i 0| / 3) := by
  have hj : step5 χ n m col τ s p j ≠ p j := fun h => off (by rw [h]; exact on j je jf)
  have sall : ∀ i w, i ≠ e → i ≠ f → w ≠ e → w ≠ f → w ≠ i → SeesOpaque p i w := fun i w ie jf' we wf wi => by
    by_contra h
    obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp h
    have L := sixGoalReturns_between hp H (le_of_eq (on i ie jf')) (le_of_eq (on w we wf)) wi.symm B
    exact L.2.2 (on l L.1.1 L.1.2)
  have dive : ∀ i, i ≠ e → i ≠ f → ¬ OnCirc (p e) (p f) (step5 χ n m col τ s p i) → 2 ≤ m ∧ (∀ l, l ≠ e → l ≠ f → |p l 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f)) ∧
      (step5 χ n m col τ s p i 0 - midX (p e) (p f)) ^ 2 + (step5 χ n m col τ s p i 1 - p e 1) ^ 2 ≤ ((1 - 1 / m) * radius (p e) (p f)) ^ 2 := fun i ie jf' off => by
    have hi : step5 χ n m col τ s p i ≠ p i := fun h => off (by rw [h]; exact on i ie jf')
    obtain ⟨se, sf⟩ := sixGoalEveryStart_seesAll hχ hp H hs on ie jf' hi
    obtain ⟨m2, h2, h3, h4⟩ := ((sixGoalAfterDive_plane (m := m) (col := col) (τ := τ) (χ := χ) hp H hs ie jf' se sf (on i ie jf') fun w we wf _ _ => on w we wf).resolve_left hi).resolve_left off
    refine ⟨m2, fun l le lf => ?_, h4⟩
    by_cases li : l = i
    · rw [li]; exact h2
    · exact (h3 l le lf li (sall i l ie jf' le lf li)).1
  have G := ((sixGoalEveryStart_firstOne (m := m) (col := col) (τ := τ) hχ hp H hs on je jf hj).1 off).1
  refine ⟨(dive j je jf off).1, (dive j je jf off).2.1, fun i ie jf' => ?_⟩
  by_cases hi : step5 χ n m col τ s p i = p i
  · exact Or.inl hi
  right
  obtain ⟨F1, F2⟩ := sixGoalEveryStart_firstOne (m := m) (col := col) (τ := τ) hχ hp H hs on ie jf' hi
  by_cases C : OnCirc (p e) (p f) (step5 χ n m col τ s p i)
  · exact Or.inl ⟨C, F2 (sixGoalEveryStart_gridAny H (hs j) (hs i) G) C⟩
  · obtain ⟨-, g2, g3⟩ := F1 C
    refine Or.inr ⟨C, (dive i ie jf' C).2.2, g2, g3, ?_⟩
    obtain ⟨se, -⟩ := sixGoalEveryStart_seesAll hχ hp H hs on ie jf' hi
    rcases sixGoalUnseen_kind hχ hp H hs ie jf' (Or.inl se) hi with ⟨-, -, M⟩ | ⟨-, -, -, h | ⟨h, -⟩⟩
    exacts [M.short, h, absurd h C]

end FirstPlane

section Hidden

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h i j k l r u v w x y z : Fin n}

/-- A long step on the circle ends lower than the ends, in the frame of the robot, with a full semicircle in sight. -/
theorem sixGoalEveryStart_lowFrame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {X : P} (eX : midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = X) :
    X = q i ∨ |X 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∨ (OnCirc (q a) (q b) X ∧ X 1 < q a 1) := by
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
  unfold midRule5By at eX
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at eX
  unfold circleRule5By at eX
  rw [ite_eq_left (Or.inl hLo)] at eX
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => rw [h] at eX; exact Or.inl eX.symm
  | project => rw [h] at eX; rw [← eX]; exact Or.inr (Or.inl (slide_short hab ha hb hz hC hlt).2.2.1)
  | jump r => rw [h] at eX; rw [← eX]; exact Or.inr (Or.inl (dive_short hm hab _ ha hb hA hC hlt h).2.2.1)
  | go v =>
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
      rw [← eX]
      replace h' : v = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) v)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      rw [eX] at g1 g2
      exact Or.inr (Or.inr ⟨g1, g2⟩)

/-- **A step with only robots of the circle over the ends `a`, `b` of the view in sight** is short, or it ends on that circle lower than `a`, `b`. -/
theorem sixGoalEveryStart_longLow (hp : Function.Injective p) (hs : s z = 1 ∨ s z = -1) (sa : a ≠ z ∧ SeesOpaque p z a) (sb : b ≠ z ∧ SeesOpaque p z b)
    (ca : s z * p a 0 < s z * p z 0) (cb : s z * p z 0 < s z * p b 0) (lab : p a 1 = p b 1)
    (oa : ∀ y, y ≠ z → SeesOpaque p z y → s z * p a 0 < s z * p y 0 ∨ y = a) (ob : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p b 0 ∨ y = b)
    (low : p z 1 < p a 1) (C : OnCirc (p a) (p b) (p z)) (all : ∀ v, v ≠ z → SeesOpaque p z v → v ≠ a → v ≠ b → OnCirc (p a) (p b) (p v) ∧ p v 1 < p a 1) :
    SixGoalInsideNear p z (step5 χ n m col τ s p z) ∨ (OnCirc (p a) (p b) (step5 χ n m col τ s p z) ∧ step5 χ n m col τ s p z 1 < p a 1) := by
  by_cases hm : step5 χ n m col τ s p z = p z
  · exact Or.inl (Or.inl hm)
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip hs p z i
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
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
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by rw [e1]; exact Program.flip_flip hs _
  have hq := fl_inj hs hp
  have s0 : s z ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have sabs : |s z| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have cv : ∀ y, OnCirc (fl (s z) p a) (fl (s z) p b) (Program.flip (s z) y) ↔ OnCirc (p a) (p b) y := fun y => fiveEndlessRun_circ_flip hs _ _ _
  have hall : AllCirc (fl (s z) p a) (fl (s z) p b) ((globalView col (fl (s z) p) z).image Prod.fst) := fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a
    · left; rw [ka]
    by_cases kb : k = b
    · right; left; rw [kb]
    obtain ⟨h1, h2⟩ := all k k1 ((sv k).1 k2) ka kb
    exact Or.inr (Or.inr ⟨(cv _).2 h1, by simp only [flip_one']; exact h2⟩)
  have eX : midRule5By χ (fl (s z) p a) (fl (s z) p b) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) = Program.flip (s z) (step5 χ n m col τ s p z) := by
    rw [hx]; unfold rule5By; rw [ite_eq_right hT, eL, eR]
  rcases sixGoalEveryStart_lowFrame (Fin.pos (col z)) hq (by simpa only [flip_one'] using lab) (by simp only [flip_zero']; linarith) sa.1.symm sb.1.symm ((sv a).2 sa.2) ((sv b).2 sb.2)
    (by simp only [flip_one']; exact low) ((cv _).2 C) hall eX with M | M | ⟨M, M'⟩
  · exact absurd (by rw [e1, ← hx, M]; exact Program.flip_flip hs _) hm
  · refine Or.inl (Or.inr fun r hr' => ?_)
    have h1 := FiveDistinct.horiz_all (col := col) hq (i := z) (r := r) (by simp only [flip_zero']; exact fun h => hr' (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at M h1
    linarith
  · exact Or.inr ⟨(cv _).1 M, by simpa only [flip_one'] using M'⟩

/-- Nobody hides two places of the circle from a robot of the disc. -/
theorem sixGoalEveryStart_hidCirc {A B : P} (hp : Function.Injective p) (D : InDisc A B (p x)) (hl : l ≠ x) (B1 : StageInside.Between p x l u) (B2 : StageInside.Between p x l v)
    (cu : OnCirc A B (p u)) (cv : OnCirc A B (p v)) : u = v := by
  obtain ⟨t, t0, -, a0, a1⟩ := B1
  obtain ⟨t', t0', -, b0, b1⟩ := B2
  unfold OnCirc at cu cv
  unfold InDisc at D
  have E0 : t' * (p v 0 - p x 0) = t * (p u 0 - p x 0) := by linarith
  have E1 : t' * (p v 1 - p x 1) = t * (p u 1 - p x 1) := by linarith
  have ne : 0 < (p u 0 - p x 0) ^ 2 + (p u 1 - p x 1) ^ 2 := by
    by_contra h
    have s0 := sq_nonneg (p u 0 - p x 0)
    have s1 := sq_nonneg (p u 1 - p x 1)
    have h0 : p u 0 - p x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h1 : p u 1 - p x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact hl (hp (P_ext (by rw [a0, h0]; ring) (by rw [a1, h1]; ring)))
  obtain ⟨c, hc⟩ : ∃ c, c = t / t' := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have F0 : p v 0 = p x 0 + c * (p u 0 - p x 0) := by rw [hc]; field_simp; linarith
  have F1 : p v 1 = p x 1 + c * (p u 1 - p x 1) := by rw [hc]; field_simp; linarith
  rw [F0, F1] at cv
  have key : (c - 1) * (((p x 0 - midX A B) ^ 2 + (p x 1 - A 1) ^ 2 - radius A B ^ 2) - c * ((p u 0 - p x 0) ^ 2 + (p u 1 - p x 1) ^ 2)) = 0 := by linear_combination c * cu - cv
  have c1 : c = 1 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have := mul_pos c0 ne; linarith
  exact hp (P_ext (by rw [F0, c1]; ring) (by rw [F1, c1]; ring))

/-- **Four robots between the ends**, by name. -/
structure SixGoalEveryStartFour (o : ℝ) (p : Config n) (e f k x y g : Fin n) : Prop where
  pair : Pair o p e f
  ki : k ≠ e ∧ k ≠ f
  xi : x ≠ e ∧ x ≠ f
  yi : y ≠ e ∧ y ≠ f
  gi : g ≠ e ∧ g ≠ f
  all : ∀ j, j ≠ e → j ≠ f → j = k ∨ j = x ∨ j = y ∨ j = g
  kx : k ≠ x
  ky : k ≠ y
  kg : k ≠ g
  xy : x ≠ y
  xg : x ≠ g
  yg : y ≠ g

/-- `x` is in a column strictly between the columns of `k` and `g`. -/
def SixGoalEveryStartCol (p : Config n) (k x g : Fin n) : Prop := (p k 0 - p x 0) * (p g 0 - p x 0) < 0

namespace SixGoalEveryStartFour

variable (F : SixGoalEveryStartFour o p e f k x y g)
include F

theorem flip : SixGoalEveryStartFour o p e f g x y k :=
  ⟨F.pair, F.gi, F.xi, F.yi, F.ki, fun j h1 h2 => by rcases F.all j h1 h2 with h | h | h | h <;> simp [h], F.xg.symm, F.yg.symm, F.kg.symm, F.xy, F.kx.symm, F.ky.symm⟩

theorem other : SixGoalEveryStartFour o p e f k y x g :=
  ⟨F.pair, F.ki, F.yi, F.xi, F.gi, fun j h1 h2 => by rcases F.all j h1 h2 with h | h | h | h <;> simp [h], F.ky, F.kx, F.kg, F.xy.symm, F.yg, F.xg⟩

theorem swap : SixGoalEveryStartFour (-o) p f e k x y g :=
  ⟨Pair.swap F.pair, F.ki.symm, F.xi.symm, F.yi.symm, F.gi.symm, fun j h1 h2 => F.all j h2 h1, F.kx, F.ky, F.kg, F.xy, F.xg, F.yg⟩

theorem at' (H : Pair o q e f) : SixGoalEveryStartFour o q e f k x y g := ⟨H, F.ki, F.xi, F.yi, F.gi, F.all, F.kx, F.ky, F.kg, F.xy, F.xg, F.yg⟩

end SixGoalEveryStartFour

theorem SixGoalEveryStartCol.symm (C : SixGoalEveryStartCol p k x g) : SixGoalEveryStartCol p g x k := by
  unfold SixGoalEveryStartCol at C ⊢; linarith

/-- The columns in the order of one of the two directions. -/
theorem SixGoalEveryStartCol.side (C : SixGoalEveryStartCol p k x g) (ho : o = 1 ∨ o = -1) : (o * p k 0 < o * p x 0 ∧ o * p x 0 < o * p g 0) ∨ (o * p g 0 < o * p x 0 ∧ o * p x 0 < o * p k 0) := by
  unfold SixGoalEveryStartCol at C
  rcases mul_neg_iff.1 C with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ho with rfl | rfl
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem sixGoalEveryStart_colOf (ho : o = 1 ∨ o = -1) (h1 : o * p k 0 < o * p x 0) (h2 : o * p x 0 < o * p g 0) : SixGoalEveryStartCol p k x g := by
  unfold SixGoalEveryStartCol
  rcases ho with rfl | rfl <;> nlinarith

/-- Short steps keep the order of the columns. -/
theorem SixGoalEveryStartCol.next (C : SixGoalEveryStartCol p k x g) (nk : SixGoalInsideNear p k (q k)) (nx : SixGoalInsideNear p x (q x)) (ng : SixGoalInsideNear p g (q g)) : SixGoalEveryStartCol q k x g := by
  rcases C.side (Or.inl rfl) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sixGoalEveryStart_colOf (Or.inl rfl) (sixGoalInside_order (Or.inl rfl) nk nx h1) (sixGoalInside_order (Or.inl rfl) nx ng h2)
  · exact (sixGoalEveryStart_colOf (Or.inl rfl) (sixGoalInside_order (Or.inl rfl) ng nx h1) (sixGoalInside_order (Or.inl rfl) nx nk h2)).symm

/-- **A step of a robot of the disc that sees neither end**: its view ends in two level robots `K`, `R` higher than it, the two hiders `h`, `h'` are strictly inside. -/
theorem sixGoalEveryStart_blind (F : SixGoalEveryStartFour o p e f k x y g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (D : InDisc (p e) (p f) (p x))
    (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : step5 χ n m col τ s p x ≠ p x) :
    ∃ K R h h', SixGoalInsideTo o p e f x K R h h' (step5 χ n m col τ s p x) ∧ SixGoalReturnsLoose p e f h ∧ SixGoalReturnsLoose p e f h' ∧ (∀ v, v ≠ x → SeesOpaque p x v → v = k ∨ v = y ∨ v = g) ∧ p x 1 < p K 1 := by
  obtain ⟨K, R, h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp F.pair hs F.xi.1 F.xi.2 na nb hm
  obtain ⟨ce, cf⟩ := circ_ends F.pair.lev.symm
  have mem : ∀ v, v ≠ x → SeesOpaque p x v → v = k ∨ v = y ∨ v = g := fun v v1 v2 => by
    rcases F.all v (fun h => na (h ▸ v2)) (fun h => nb (h ▸ v2)) with h | h | h | h
    exacts [Or.inl h, absurd h v1, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  refine ⟨K, R, h, h', T, sixGoalReturns_between hp F.pair D (le_of_eq ce) F.xi.1 T.B, sixGoalReturns_between hp F.pair D (le_of_eq cf) F.xi.2 T.B', mem, ?_⟩
  refine (T.kind.resolve_left fun l => ?_).1
  have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'; have l1 := T.lh; have l2 := T.lh'; have l3 := T.lev
  have n1 : K ≠ h := fun h => by rw [h] at l; linarith
  have n2 : K ≠ h' := fun h => by rw [h] at l; linarith
  have n3 : R ≠ h := fun h => by rw [l3, h] at l; linarith
  have n4 : R ≠ h' := fun h => by rw [l3, h] at l; linarith
  have n5 : K ≠ R := fun h => by rw [h] at c1; linarith
  have n6 : h ≠ h' := fun h => by rw [h] at c3; linarith
  rcases mem K T.nk T.sk with a1 | a1 | a1 <;> rcases mem R T.nr T.sr with a2 | a2 | a2 <;> rcases mem h T.nh.1 T.sh with a3 | a3 | a3 <;> rcases mem h' T.nh'.1 T.sh' with a4 | a4 | a4 <;>
    first
    | exact n1 (a1.trans a3.symm) | exact n2 (a1.trans a4.symm) | exact n3 (a2.trans a3.symm) | exact n4 (a2.trans a4.symm) | exact n5 (a1.trans a2.symm) | exact n6 (a3.trans a4.symm)

/-- **A blind step with an extreme robot on the circle** needs the other extreme robot strictly inside on the same level; `g` is on the side of `e`. -/
theorem sixGoalEveryStart_blindOn (F : SixGoalEveryStartFour o p e f k x y g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (D : InDisc (p e) (p f) (p x))
    (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : step5 χ n m col τ s p x ≠ p x) (x1 : o * p k 0 < o * p x 0) (x2 : o * p x 0 < o * p g 0) (y2 : o * p y 0 < o * p g 0)
    (Cg : OnCirc (p e) (p f) (p g)) : p k 1 = p g 1 ∧ SixGoalReturnsLoose p e f k := by
  obtain ⟨K, R, h, h', T, lh, lh', mem, -⟩ := sixGoalEveryStart_blind hχ (F := F) hp hs D na nb hm
  obtain ⟨ce, -⟩ := circ_ends F.pair.lev.symm
  have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'
  have eh : h = y := by
    rcases mem h T.nh.1 T.sh with a | a | a
    · rw [a] at c3; linarith
    · exact a
    · exact absurd (a ▸ Cg) lh.2.2
  have eh' : h' = k := by
    rcases mem h' T.nh'.1 T.sh' with a | a | a
    · exact a
    · -- `y` is on the side of `e`
      rw [a] at c4; rw [eh] at c3; linarith
    · rw [a] at c4; linarith
  have sg : SeesOpaque p x g := by
    by_contra hn
    obtain ⟨l, l1, l2, B, sl⟩ := StageInside.nearest hp hn
    have cl := sixGoalCircle_betweenCol B x2
    have : l = y := by
      rcases mem l l1 sl with a | a | a
      · rw [a] at cl; linarith
      · exact a
      · exact absurd a l2
    exact F.gi.1 (sixGoalEveryStart_hidCirc hp D l1 B (by rw [this, ← eh]; exact T.B) Cg ce)
  have eK : K = g := by
    rcases mem K T.nk T.sk with a | a | a
    · rw [a] at c1; linarith
    · rcases T.outk g F.xg.symm sg with b | ⟨b, -⟩ <;> rw [a] at b
      · linarith
      · rw [b] at y2; linarith
    · exact a
  have eR : R = k := by
    rcases mem R T.nr T.sr with a | a | a
    · exact a
    · rw [a] at c2; rw [eh] at c3; linarith
    · rw [a] at c2; linarith
  have := T.lev
  rw [eK, eR] at this
  exact ⟨this.symm, eh' ▸ lh'⟩

end Hidden

section Strip

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {a b e f g h i j k l r u v w x y z : Fin n}

/-- `j` is at most `37 / (40 m)` radii from the middle column. -/
def SixGoalEveryStartStrip (m : ℕ) (p : Config n) (e f j : Fin n) : Prop := |p j 0 - midX (p e) (p f)| ≤ 37 / 32 * (4 / 5 / m) * radius (p e) (p f)

/-- **Where a dive ends**: strictly inside, in the strip, at most `1 - 1 / m` radii deep. -/
structure SixGoalEveryStartGood (m : ℕ) (p : Config n) (e f j : Fin n) : Prop where
  loose : SixGoalReturnsLoose p e f j
  strip : SixGoalEveryStartStrip m p e f j
  deep : p e 1 - p j 1 ≤ (1 - 5 / 4 * (4 / 5 / m)) * radius (p e) (p f)

theorem SixGoalEveryStartStrip.at (S : SixGoalEveryStartStrip m p e f j) (ee : q e = p e) (ef : q f = p f) (h : q j = p j) : SixGoalEveryStartStrip m q e f j := by
  unfold SixGoalEveryStartStrip; rw [ee, ef, h]; exact S

theorem sixGoalEveryStart_looseAt (S : SixGoalReturnsLoose p e f j) (ee : q e = p e) (ef : q f = p f) (h : q j = p j) : SixGoalReturnsLoose q e f j := by
  unfold SixGoalReturnsLoose; rw [ee, ef, h]; exact S

theorem sixGoalEveryStart_irrAt (S : SixGoalCircleIrr p e f j) (ee : q e = p e) (ef : q f = p f) (h : q j = p j) : SixGoalCircleIrr q e f j := by
  unfold SixGoalCircleIrr; rw [ee, ef, h]; exact S

theorem SixGoalEveryStartGood.at (S : SixGoalEveryStartGood m p e f j) (ee : q e = p e) (ef : q f = p f) (h : q j = p j) : SixGoalEveryStartGood m q e f j :=
  ⟨sixGoalEveryStart_looseAt S.loose ee ef h, S.strip.at ee ef h, by rw [ee, ef, h]; exact S.deep⟩

theorem sixGoalEveryStart_w (m2 : 2 ≤ m) : (0 : ℝ) < 4 / 5 / m ∧ (4 : ℝ) / 5 / m ≤ 2 / 5 := by
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m2
  exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩

theorem sixGoalEveryStart_pos (H : Pair o p e f) : 0 < radius (p e) (p f) := by
  rw [sixGoalAnyStart_rad H.ho H.lt]; linarith [H.lt]

/-- A robot of the circle at most `8 / (5 m)` radii from the middle column is deeper than a dive ends. -/
theorem sixGoalEveryStart_deepOn (H : Pair o p e f) (m2 : 2 ≤ m) (je : j ≠ e) (jf : j ≠ f) (C : OnCirc (p e) (p f) (p j)) (h : |p j 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f)) :
    (1 - 5 / 4 * (4 / 5 / m)) * radius (p e) (p f) < p e 1 - p j 1 := by
  obtain ⟨w0, w1⟩ := sixGoalEveryStart_w m2
  exact sixGoalEveryStart_low w0 w1 (sixGoalEveryStart_pos H) (by linarith [H.low j je jf]) h (by unfold OnCirc at C; linear_combination C)

/-- **Over two level places where dives end the disc is small**: whoever is in it is at most `1 - 3 / (40 m)` radii from the centre. -/
theorem sixGoalEveryStart_overGood {X : P} (H : Pair o p e f) (Gk : SixGoalEveryStartGood m p e f k) (Gg : SixGoalEveryStartGood m p e f g) (D : InDisc (p k) (p g) X) :
    (X 0 - midX (p e) (p f)) ^ 2 + (X 1 - p e 1) ^ 2 ≤ ((1 - 3 / 32 * (4 / 5 / m)) * radius (p e) (p f)) ^ 2 := by
  have hk := abs_le.1 Gk.strip
  have hg := abs_le.1 Gg.strip
  have dk := Gk.deep
  have lk := H.low k Gk.loose.1.1 Gk.loose.1.2
  have hR := sixGoalEveryStart_pos H
  unfold InDisc midX radius at D
  rw [div_pow, sq_abs] at D
  generalize midX (p e) (p f) = c at *
  generalize radius (p e) (p f) = R at *
  generalize (4 : ℝ) / 5 / m = w at *
  have key : (X 0 - c) ^ 2 + (p e 1 - X 1) ^ 2 ≤ ((p e 1 - p k 1) + 37 / 32 * w * R) ^ 2 := by
    rcases le_total (p k 0) (p g 0) with h | h
    · exact sixGoalEveryStart_smallDisc (d := p e 1 - p k 1) (k := p k 0 - c) (g := p g 0 - c) (by linarith) (by linarith [hk.1]) hg.2 (by linarith) (by linarith)
    · exact sixGoalEveryStart_smallDisc (d := p e 1 - p k 1) (k := p g 0 - c) (g := p k 0 - c) (by linarith) (by linarith [hg.1]) hk.2 (by linarith) (by linarith)
  have L0 : 0 ≤ 37 / 32 * w * R := by linarith [(abs_nonneg (p k 0 - c)).trans (abs_le.2 hk)]
  calc _ = (X 0 - c) ^ 2 + (p e 1 - X 1) ^ 2 := by ring
    _ ≤ _ := key
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Whoever is less than one radius from the centre is strictly inside. -/
theorem sixGoalEveryStart_strict {r : ℝ} (H : Pair o p e f) (ji : j ≠ e ∧ j ≠ f) (r0 : 0 ≤ r) (r1 : r < 1) (h : (p j 0 - midX (p e) (p f)) ^ 2 + (p j 1 - p e 1) ^ 2 ≤ (r * radius (p e) (p f)) ^ 2) :
    SixGoalReturnsLoose p e f j := by
  have hR := sixGoalEveryStart_pos H
  have : (r * radius (p e) (p f)) ^ 2 < radius (p e) (p f) ^ 2 := pow_lt_pow_left₀ (by nlinarith) (by positivity) two_ne_zero
  refine ⟨ji, ?_, fun C => ?_⟩
  · unfold InDisc; linarith
  · unfold OnCirc at C; linarith

/-- With the hiders of both ends as level ends of the view a robot of their circle is on the big circle. -/
theorem sixGoalEveryStart_sameHid (H : Pair o p e f) (xe : x ≠ e) (xf : x ≠ f) (B : StageInside.Between p x h e) (B' : StageInside.Between p x l f) (lev : p h 1 = p l 1) (C : OnCirc (p h) (p l) (p x)) :
    OnCirc (p e) (p f) (p x) := by
  obtain ⟨t, t0, -, a0, a1⟩ := B
  obtain ⟨t', t0', -, b0, b1⟩ := B'
  have lx := H.low x xe xf
  have e1 := H.lev
  have tt : t = t' := by
    have : (t - t') * (p e 1 - p x 1) = 0 := by rw [a1, b1, e1] at lev; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rw [sixGoalInside_circIff lev] at C
  rw [sixGoalInside_circIff e1.symm]
  rw [a0, a1, b0, ← tt] at C
  have : t ^ 2 * ((p x 0 - p e 0) * (p x 0 - p f 0) + (p x 1 - p e 1) ^ 2) = 0 := by linear_combination C
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

/-- **The long step of a robot that sees neither end**, between two level places `k`, `g` where dives end: `x` and `y` are on the circle over `k`, `g`, and `x` goes to a place of this circle, lower than `k` and `g`. -/
structure SixGoalEveryStartWeird (p : Config n) (e f k x y g : Fin n) (X : P) : Prop where
  lev : p k 1 = p g 1
  cx : OnCirc (p k) (p g) (p x)
  cy : OnCirc (p k) (p g) (p y)
  yg : p y 1 < p g 1
  xy : p x 1 < p y 1
  ne : p x 0 ≠ p y 0
  lx : SixGoalReturnsLoose p e f x
  ly : SixGoalReturnsLoose p e f y
  on : OnCirc (p k) (p g) X
  low : X 1 < p g 1

theorem SixGoalEveryStartWeird.flip {X : P} (W : SixGoalEveryStartWeird p e f k x y g X) : SixGoalEveryStartWeird p e f g x y k X :=
  ⟨W.lev.symm, (fiveEndlessRun_circ_swap W.lev).1 W.cx, (fiveEndlessRun_circ_swap W.lev).1 W.cy, by rw [W.lev]; exact W.yg, W.xy, W.ne, W.lx, W.ly, (fiveEndlessRun_circ_swap W.lev).1 W.on, by rw [W.lev]; exact W.low⟩

/-- **A step of a robot that sees neither end, between two places where dives end**: it is short, or it is the long step on the circle over the two. -/
theorem sixGoalEveryStart_blindIn (F : SixGoalEveryStartFour o p e f k x y g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (m2 : 2 ≤ m) (Cx : SixGoalEveryStartCol p k x g) (Cy : SixGoalEveryStartCol p k y g)
    (Gk : SixGoalEveryStartGood m p e f k) (Gg : SixGoalEveryStartGood m p e f g) (D : InDisc (p e) (p f) (p x)) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) :
    SixGoalInsideNear p x (step5 χ n m col τ s p x) ∨ SixGoalEveryStartWeird p e f k x y g (step5 χ n m col τ s p x) := by
  by_cases hm : step5 χ n m col τ s p x = p x
  · exact Or.inl (Or.inl hm)
  have go : ∀ {k g : Fin n}, SixGoalEveryStartFour o p e f k x y g → SixGoalEveryStartGood m p e f k → SixGoalEveryStartGood m p e f g → o * p k 0 < o * p x 0 → o * p x 0 < o * p g 0 → o * p k 0 < o * p y 0 → o * p y 0 < o * p g 0 →
      SixGoalInsideNear p x (step5 χ n m col τ s p x) ∨ SixGoalEveryStartWeird p e f k x y g (step5 χ n m col τ s p x) := fun {k g} F Gk Gg x1 x2 y1 y2 => by
    obtain ⟨K, R, h, h', T, lh, lh', mem, lK⟩ := sixGoalEveryStart_blind hχ (F := F) hp hs D na nb hm
    obtain ⟨-, DD, lows, S | ⟨c, cs, -, -⟩⟩ := T.kind.resolve_left lK.ne
    · exact Or.inl (Or.inr S.short)
    have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'
    have w := sixGoalEveryStart_w m2
    have goodY : SixGoalReturnsLoose p e f y → p y 1 = p k 1 → SixGoalEveryStartGood m p e f y := fun ly e1 => by
      refine ⟨ly, ?_, by rw [e1]; exact Gk.deep⟩
      have hk := Gk.strip; have hg := Gg.strip
      unfold SixGoalEveryStartStrip at hk hg ⊢
      rw [sixGoalAnyStart_midAbs F.pair.ho] at hk hg ⊢
      rw [abs_le] at hk hg ⊢
      constructor <;> linarith [hk.1, hk.2, hg.1, hg.2]
    have looseX : SixGoalEveryStartGood m p e f K → SixGoalEveryStartGood m p e f R → SixGoalReturnsLoose p e f x := fun h1 h2 =>
      sixGoalEveryStart_strict F.pair F.xi (by linarith) (by linarith) (sixGoalEveryStart_overGood F.pair h1 h2 DD)
    have same : K = h → R = h' → SixGoalReturnsLoose p e f x → False := fun e1 e2 lx =>
      lx.2.2 (sixGoalEveryStart_sameHid F.pair F.xi.1 F.xi.2 T.B T.B' (by rw [← e1, ← e2]; exact T.lev) (by rw [← e1, ← e2]; exact c))
    have right : ∀ v, (v = k ∨ v = y ∨ v = g) → o * p x 0 < o * p v 0 → v = y ∨ v = g := fun v hv h0 => by
      rcases hv with a | a | a
      · rw [a] at h0; linarith
      exacts [Or.inl a, Or.inr a]
    have left : ∀ v, (v = k ∨ v = y ∨ v = g) → o * p v 0 < o * p x 0 → v = k ∨ v = y := fun v hv h0 => by
      rcases hv with a | a | a
      · exact Or.inl a
      · exact Or.inr a
      · rw [a] at h0; linarith
    have nog : K = y → ¬ SeesOpaque p x g := fun a sg => by
      rcases T.outk g F.xg.symm sg with b | ⟨b, -⟩ <;> rw [a] at b
      · linarith
      · rw [b] at y2; linarith
    have nok : R = y → ¬ SeesOpaque p x k := fun a sk => by
      rcases T.outr k F.kx sk with b | ⟨b, -⟩ <;> rw [a] at b
      · linarith
      · rw [b] at y1; linarith
    have fin : K = g → R = k → SeesOpaque p x y → SixGoalReturnsLoose p e f y → p x 1 < p y 1 → o * p x 0 ≠ o * p y 0 → SixGoalReturnsLoose p e f x →
        SixGoalInsideNear p x (step5 χ n m col τ s p x) ∨ SixGoalEveryStartWeird p e f k x y g (step5 χ n m col τ s p x) := fun eK eR sy ly lxy nxy lx => by
      have lev := T.lev; have sK := T.sk; have sR := T.sr
      rw [eK] at c cs lows lK lev sK; rw [eR] at c cs lows lev sR
      have oa : ∀ v, v ≠ x → SeesOpaque p x v → o * p k 0 < o * p v 0 ∨ v = k := fun v v1 v2 => by
        rcases mem v v1 v2 with a | a | a <;> rw [a]
        exacts [Or.inr rfl, Or.inl y1, Or.inl (by linarith)]
      have ob : ∀ v, v ≠ x → SeesOpaque p x v → o * p v 0 < o * p g 0 ∨ v = g := fun v v1 v2 => by
        rcases mem v v1 v2 with a | a | a <;> rw [a]
        exacts [Or.inl (by linarith), Or.inl y2, Or.inr rfl]
      have so : s x = o ∨ s x = -o := by rcases hs x with h | h <;> rcases F.pair.ho with h' | h' <;> rw [h, h'] <;> norm_num
      have L : SixGoalInsideNear p x (step5 χ n m col τ s p x) ∨ (OnCirc (p g) (p k) (step5 χ n m col τ s p x) ∧ step5 χ n m col τ s p x 1 < p g 1) := by
        rcases so with e1 | e1
        · have := sixGoalEveryStart_longLow (m := m) (col := col) (τ := τ) (χ := χ) (a := k) (b := g) hp (hs x) ⟨F.kx, sR⟩ ⟨F.xg.symm, sK⟩ (by rw [e1]; exact x1) (by rw [e1]; exact x2) lev.symm
            (fun v v1 v2 => by rw [e1]; exact oa v v1 v2) (fun v v1 v2 => by rw [e1]; exact ob v v1 v2) (by rw [← lev]; exact lK) ((fiveEndlessRun_circ_swap lev).1 c)
            (fun v v1 v2 v3 v4 => ⟨(fiveEndlessRun_circ_swap lev).1 (cs v v1 v2 v4 v3), by rw [← lev]; exact lows v v1 v2 v4 v3⟩)
          exact this.imp id fun h => ⟨(fiveEndlessRun_circ_swap lev).2 h.1, by rw [lev]; exact h.2⟩
        · exact sixGoalEveryStart_longLow (m := m) (col := col) (τ := τ) (χ := χ) (a := g) (b := k) hp (hs x) ⟨F.xg.symm, sK⟩ ⟨F.kx, sR⟩ (by rw [e1]; linarith) (by rw [e1]; linarith) lev
            (fun v v1 v2 => by rw [e1]; exact (ob v v1 v2).imp (fun h => by linarith) id) (fun v v1 v2 => by rw [e1]; exact (oa v v1 v2).imp (fun h => by linarith) id) lK c
            (fun v v1 v2 v3 v4 => ⟨cs v v1 v2 v3 v4, lows v v1 v2 v3 v4⟩)
      have hy := cs y F.xy.symm sy F.yg F.ky.symm
      exact L.imp id fun h => ⟨lev.symm, (fiveEndlessRun_circ_swap lev).1 c, (fiveEndlessRun_circ_swap lev).1 hy, lows y F.xy.symm sy F.yg F.ky.symm, lxy, fun h => nxy (by rw [h]), lx, ly,
        (fiveEndlessRun_circ_swap lev).1 h.1, h.2⟩
    rcases right K (mem K T.nk T.sk) c1 with a1 | a1 <;> rcases left R (mem R T.nr T.sr) c2 with a2 | a2
    · -- `y` and `k`
      have a3 : h = y := (right h (mem h T.nh.1 T.sh) c3).resolve_right fun a => nog a1 (a ▸ T.sh)
      have a4 : h' = k := (left h' (mem h' T.nh'.1 T.sh') c4).resolve_right fun a => by rw [a] at c4; rw [a1] at c1; linarith
      have gy := goodY (a3 ▸ lh) (by rw [← a1, ← a2]; exact T.lev)
      exact (same (a1.trans a3.symm) (a2.trans a4.symm) (looseX (a1 ▸ gy) (a2 ▸ Gk))).elim
    · rw [a1] at c1; rw [a2] at c2; linarith
    · have lx := looseX (a1 ▸ Gg) (a2 ▸ Gk)
      rcases right h (mem h T.nh.1 T.sh) c3 with a3 | a3
      · have l1 := T.lh; have sy := T.sh
        rw [a3] at l1 sy lh c3
        exact fin a1 a2 sy lh l1 c3.ne lx
      · rcases left h' (mem h' T.nh'.1 T.sh') c4 with a4 | a4
        · exact (same (a1.trans a3.symm) (a2.trans a4.symm) lx).elim
        · have l1 := T.lh'; have sy := T.sh'
          rw [a4] at l1 sy lh' c4
          exact fin a1 a2 sy lh' l1 c4.ne' lx
    · have a4 : h' = y := (left h' (mem h' T.nh'.1 T.sh') c4).resolve_left fun a => nok a2 (a ▸ T.sh')
      have a3 : h = g := (right h (mem h T.nh.1 T.sh) c3).resolve_left fun a => by rw [a] at c3; rw [a2] at c2; linarith
      have e1 : p g 1 = p y 1 := by rw [← a1, ← a2]; exact T.lev
      have gy : SixGoalEveryStartGood m p e f y := by
        refine ⟨a4 ▸ lh', ?_, by rw [← e1]; exact Gg.deep⟩
        have hk := Gk.strip; have hg := Gg.strip
        unfold SixGoalEveryStartStrip at hk hg ⊢
        rw [sixGoalAnyStart_midAbs F.pair.ho] at hk hg ⊢
        rw [abs_le] at hk hg ⊢
        constructor <;> linarith [hk.1, hk.2, hg.1, hg.2]
      exact (same (a1.trans a3.symm) (a2.trans a4.symm) (looseX (a1 ▸ Gg) (a2 ▸ gy))).elim
  rcases Cx.side F.pair.ho with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases Cy.side F.pair.ho with ⟨y1, y2⟩ | ⟨y1, y2⟩
  · exact go F Gk Gg x1 x2 y1 y2
  · linarith
  · linarith
  · exact (go F.flip Gg Gk x1 x2 y1 y2).imp id SixGoalEveryStartWeird.flip

/-- **A step from outside** needs the two extreme robots on one level; then all steps are short, and if it ends in the disc it starts on the circle over the two, and they are not both on the big circle. -/
theorem sixGoalEveryStart_outMover (F : SixGoalEveryStartFour o p e f k x y g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (Cx : SixGoalEveryStartCol p k x g) (Cy : SixGoalEveryStartCol p k y g)
    (out : ¬ InDisc (p e) (p f) (p x)) (hm : step5 χ n m col τ s p x ≠ p x) :
    p k 1 = p g 1 ∧ (∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (step5 χ n m col τ s p j)) ∧
      (InDisc (p e) (p f) (step5 χ n m col τ s p x) → OnCirc (p k) (p g) (p x) ∧ ¬ (OnCirc (p e) (p f) (p k) ∧ OnCirc (p e) (p f) (p g))) := by
  have go : ∀ {o : ℝ} {e f g' h' k' : Fin n}, SixGoalEveryStartFour o p e f k x y g → SixGoalSecondShape o p e f x g' h' k' (step5 χ n m col τ s p x) →
      p k 1 = p g 1 ∧ (∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (step5 χ n m col τ s p j)) ∧
        (InDisc (p e) (p f) (step5 χ n m col τ s p x) → OnCirc (p k) (p g) (p x) ∧ ¬ (OnCirc (p e) (p f) (p k) ∧ OnCirc (p e) (p f) (p g))) := fun {o e f g' h' k'} F Q => by
    have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
    have ho := F.pair.ho
    have sx := Cx.side ho; have sy := Cy.side ho
    have hy := Q.all y F.yi.1 F.yi.2
    have hk := Q.all k F.ki.1 F.ki.2
    have hg := Q.all g F.gi.1 F.gi.2
    have E : (k = k' ∧ g = g') ∨ (k = g' ∧ g = k') := by
      rcases hy with a | a | a | a
      · exact absurd a F.xy.symm
      · rw [a] at sy
        rcases hk with b | b | b | b
        · exact absurd b F.kx
        · exact absurd (b.trans a.symm) F.ky
        · rw [b] at sx sy; rcases sx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases sy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
        · rcases hg with d | d | d | d
          · exact absurd d F.xg.symm
          · exact absurd (d.trans a.symm) F.yg.symm
          · rw [d, b] at sy; rcases sy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
          · exact absurd (b.trans d.symm) F.kg
      · rcases hk with b | b | b | b
        · exact absurd b F.kx
        · rcases hg with d | d | d | d
          · exact absurd d F.xg.symm
          · exact absurd (b.trans d.symm) F.kg
          · exact absurd (d.trans a.symm) F.yg.symm
          · exact Or.inr ⟨b, d⟩
        · exact absurd (b.trans a.symm) F.ky
        · rcases hg with d | d | d | d
          · exact absurd d F.xg.symm
          · exact Or.inl ⟨b, d⟩
          · exact absurd (d.trans a.symm) F.yg.symm
          · exact absurd (b.trans d.symm) F.kg
      · rw [a] at sy
        rcases hk with b | b | b | b
        · exact absurd b F.kx
        · rcases hg with d | d | d | d
          · exact absurd d F.xg.symm
          · exact absurd (b.trans d.symm) F.kg
          · rw [d, b] at sy; rcases sy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
          · exact absurd (d.trans a.symm) F.yg.symm
        · rcases hg with d | d | d | d
          · exact absurd d F.xg.symm
          · rw [b, d] at sx; rcases sx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [b, d] at sy <;> rcases sy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
          · exact absurd (b.trans d.symm) F.kg
          · exact absurd (d.trans a.symm) F.yg.symm
        · exact absurd (b.trans a.symm) F.ky
    have lev := Q.lev
    refine ⟨by rcases E with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; exacts [lev.symm, lev], fun j je jf => sixGoalReturns_allShort Q hχ hp hs je jf, fun into => ?_⟩
    obtain ⟨C, -⟩ := sixGoalComeBack_shape Q hχ hp hs hm into
    obtain ⟨L, -, T, all⟩ := sixGoalAnyStart_wayStep Q hχ hp hs hm into
    have C' := (fiveEndlessRun_circ_swap lev).1 C
    have nb := sixGoalAnyStart_notBoth Q C' T L all into
    rcases E with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact ⟨C', fun h => nb h.1 h.2⟩
    · exact ⟨C, fun h => nb h.2 h.1⟩
  have S : SixGoalInsideBase o p e f x k y g := ⟨F.pair, F.xi, F.ki, F.yi, F.gi, fun j h1 h2 => by rcases F.all j h1 h2 with h | h | h | h <;> simp [h], out, F.kx, F.xy.symm, F.xg.symm, F.ky, F.kg, F.yg⟩
  rcases sixGoalSecond_shape S hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
  · exact go F Q
  · obtain ⟨h1, h2, h3⟩ := go F.swap Q
    have cs := fun y => fiveEndlessRun_circ_swap (Y := y) F.pair.lev
    exact ⟨h1, fun j a b => h2 j b a, fun into => ⟨(h3 ((fiveQuiet_disc_swap F.pair.lev.symm).1 into)).1, fun h => (h3 ((fiveQuiet_disc_swap F.pair.lev.symm).1 into)).2 ⟨(cs _).2 h.1, (cs _).2 h.2⟩⟩⟩

/-- **An extreme robot** sees an end and has no reason to sink. -/
theorem sixGoalEveryStart_ext (H : Pair o p e f) (hp : Function.Injective p) (ht : t = 1 ∨ t = -1) (je : j ≠ e) (jf : j ≠ f) (ext : ∀ v, v ≠ e → v ≠ f → v ≠ j → t * p j 0 < t * p v 0) (D : InDisc (p e) (p f) (p j)) :
    (SeesOpaque p j e ∨ SeesOpaque p j f) ∧ ¬ FiveQuietReason p j := by
  obtain ⟨x1, x2⟩ := H.strict je jf
  have lj := H.low j je jf
  have lev := H.lev
  constructor
  · by_contra h
    obtain ⟨na, nb⟩ := not_or.1 h
    obtain ⟨a, b, la, lb, aj, bj, -, -, -, B, B'⟩ := sixGoalReturns_blind hp H je jf na nb D
    have c1 := (sixGoalCircle_betweenCol B x2).1
    have c2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
    have e1 := ext a la.1.1 la.1.2 aj
    have e2 := ext b lb.1.1 lb.1.2 bj
    rcases ht with rfl | rfl <;> rcases H.ho with rfl | rfl <;> linarith
  · rintro (⟨k, kj, -, h0, h1⟩ | ⟨k, l, -, -, h1, h2, h3, h4⟩)
    · have ke : k ≠ e := fun h => by rw [h] at h0; rw [h0] at x2; exact lt_irrefl _ x2
      have kf : k ≠ f := fun h => by rw [h] at h0; rw [h0] at x1; exact lt_irrefl _ x1
      have := ext k ke kf kj
      rw [h0] at this; exact lt_irrefl _ this
    · have ne : ∀ v, p v 1 = p j 1 → v ≠ e ∧ v ≠ f := fun v h => ⟨fun h' => by rw [h'] at h; linarith, fun h' => by rw [h'] at h; linarith⟩
      have e1 := ext k (ne k h1).1 (ne k h1).2 fun h => by rw [h] at h3; exact lt_irrefl _ h3
      have e2 := ext l (ne l h2).1 (ne l h2).2 fun h => by rw [h] at h4; exact lt_irrefl _ h4
      rcases ht with rfl | rfl <;> linarith

theorem sixGoalEveryStart_colExt (F : SixGoalEveryStartFour o p e f k x y g) (Cx : SixGoalEveryStartCol p k x g) (Cy : SixGoalEveryStartCol p k y g) :
    ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ (∀ v, v ≠ e → v ≠ f → v ≠ k → t * p k 0 < t * p v 0) ∧ (∀ v, v ≠ e → v ≠ f → v ≠ g → -t * p g 0 < -t * p v 0) := by
  have go : ∀ t : ℝ, t * p k 0 < t * p x 0 → t * p x 0 < t * p g 0 → t * p k 0 < t * p y 0 → t * p y 0 < t * p g 0 →
      (∀ v, v ≠ e → v ≠ f → v ≠ k → t * p k 0 < t * p v 0) ∧ (∀ v, v ≠ e → v ≠ f → v ≠ g → -t * p g 0 < -t * p v 0) := fun t h1 h2 h3 h4 =>
    ⟨fun v a b c => by rcases F.all v a b with d | d | d | d; exacts [absurd d c, by rw [d]; exact h1, by rw [d]; exact h3, by rw [d]; linarith],
      fun v a b c => by rcases F.all v a b with d | d | d | d; exacts [by rw [d]; linarith, by rw [d]; linarith, by rw [d]; linarith, absurd d c]⟩
  rcases Cx.side (Or.inl rfl) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases Cy.side (Or.inl rfl) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨1, Or.inl rfl, go 1 h1 h2 h3 h4⟩
  · linarith
  · linarith
  · exact ⟨-1, Or.inr rfl, go (-1) (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem SixGoalEveryStartGo.near {X : P} (G : SixGoalEveryStartGo p e f j X) : SixGoalInsideNear p j X := G.imp id fun h => h.1.short

theorem sixGoalEveryStart_inNum {u d v L w : ℝ} (hu : |u| ≤ L) (hv : |v| ≤ w) (wL : w / 3 ≤ L) (hd : |d| < |v - u| / 3) (hi : 0 < -u * d + (if u = 0 then 1 else 0)) : |u + d| ≤ L ∧ (|u + d| ≤ |u| ∨ |u + d| ≤ w / 3) := by
  rw [abs_le] at hu hv
  rw [abs_lt] at hd
  have hv1 : |v - u| ≤ w + |u| := (abs_sub _ _).trans (by linarith [abs_le.2 hv])
  have key : |u + d| ≤ |u| ∨ |u + d| ≤ w / 3 := by
    split_ifs at hi with h
    · right; rw [h] at hd hv1 ⊢; rw [abs_zero] at hv1; rw [abs_le]; constructor <;> linarith [hd.1, hd.2]
    · rcases lt_or_gt_of_ne h with h0 | h0
      · have d0 : 0 < d := by nlinarith
        rw [abs_of_neg h0]
        rcases le_total (u + d) 0 with h1 | h1
        · left; rw [abs_of_nonpos h1]; linarith
        · right; rw [abs_of_nonneg h1]
          rcases abs_cases (v - u) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at hd <;> linarith [hd.2, hv.1, hv.2]
      · have d0 : d < 0 := by nlinarith
        rw [abs_of_pos h0]
        rcases le_total 0 (u + d) with h1 | h1
        · left; rw [abs_of_nonneg h1]; linarith
        · right; rw [abs_of_nonpos h1]
          rcases abs_cases (v - u) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at hd <;> linarith [hd.1, hv.1, hv.2]
  refine ⟨?_, key⟩
  rcases key with h | h
  · exact h.trans (abs_le.2 hu)
  · exact h.trans wL

/-- **A step from strictly inside stays in the strip**, if some robot in another column is not far from the middle column. -/
theorem sixGoalEveryStart_inStrip (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (m2 : 2 ≤ m) (lj : SixGoalReturnsLoose p e f j) (so : SeesOpaque p j e ∨ SeesOpaque p j f)
    (S : SixGoalEveryStartStrip m p e f j) (hv : p v 0 ≠ p j 0) (Sv : |p v 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f)) :
    |step5 χ n m col τ s p j 0 - midX (p e) (p f)| ≤ 37 / 32 * (4 / 5 / m) * radius (p e) (p f) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · rw [hm]; exact S
  obtain ⟨se, sf, M⟩ := (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs lj.1.1 lj.1.2 so lj).resolve_left hm
  obtain ⟨-, i1⟩ := sixGoalEveryStart_sink (m := m) (col := col) (τ := τ) hχ hp H hs lj.1.1 lj.1.2 se sf lj.2.2 hm
  have sh := M.short v hv
  obtain ⟨w0, w1⟩ := sixGoalEveryStart_w m2
  have hR := sixGoalEveryStart_pos H
  have wR := mul_pos w0 hR
  have := (sixGoalEveryStart_inNum (u := p j 0 - midX (p e) (p f)) (d := step5 χ n m col τ s p j 0 - p j 0) (v := p v 0 - midX (p e) (p f)) S Sv (by nlinarith) (by rw [sub_sub_sub_cancel_right]; exact sh) (by
    have e1 : (p j 0 - midX (p e) (p f) = 0) = (p j 0 = midX (p e) (p f)) := propext sub_eq_zero
    simp only [e1]; linarith)).1
  rwa [show p j 0 - midX (p e) (p f) + (step5 χ n m col τ s p j 0 - p j 0) = step5 χ n m col τ s p j 0 - midX (p e) (p f) by ring] at this

/-- An irrational place of the circle is kept while nobody is outside. -/
theorem sixGoalEveryStart_irrRest (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (I : SixGoalCircleIrr p e f j)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (all : ∀ u, u ≠ e → u ≠ f → InDisc (p e) (p f) (p u)) : step5 χ n m col τ s p j = p j := by
  by_contra hm
  obtain ⟨-, -, M⟩ := (sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs je jf so hv).resolve_left hm
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h | ⟨u, -, -, ou, -⟩⟩
  · exact h I.1
  · exact I.2 h
  · exact ou (all u (fun h => ou (by rw [h]; exact le_of_eq ce)) fun h => ou (by rw [h]; exact le_of_eq cf))

end Strip

section States

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {a b e f g h i j k l r u v w x y z : Fin n}

/-- **One round with the ends at rest.** -/
structure SixGoalEveryStartRound (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (o : ℝ) (p q : Config n) (e f : Fin n) : Prop where
  ch : Chooser χ
  inj : Function.Injective p
  sg : ∀ i, s i = 1 ∨ s i = -1
  es : q = step5 χ n m col τ s p
  old : Pair o p e f
  new : Pair o q e f
  ee : q e = p e
  ef : q f = p f

/-- **The first rounds with somebody strictly inside**: all four are in the disc, in different columns, all near the middle column; an extreme robot strictly inside is where a dive ends. -/
structure SixGoalEveryStartOne (m : ℕ) (o : ℝ) (p : Config n) (e f k x y g : Fin n) : Prop where
  four : SixGoalEveryStartFour o p e f k x y g
  cx : SixGoalEveryStartCol p k x g
  cy : SixGoalEveryStartCol p k y g
  xy : p x 0 ≠ p y 0
  disc : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (p j)
  ins : ∀ j, SixGoalReturnsLoose p e f j → SixGoalEveryStartStrip m p e f j ∧ p e 1 - p j 1 ≤ (1 - 83 / 96 * (4 / 5 / m)) * radius (p e) (p f)
  gk : SixGoalReturnsLoose p e f k → SixGoalEveryStartGood m p e f k
  gg : SixGoalReturnsLoose p e f g → SixGoalEveryStartGood m p e f g
  on : ∀ j, j ≠ e → j ≠ f → OnCirc (p e) (p f) (p j) → |p j 0 - midX (p e) (p f)| ≤ 55 / 32 * (4 / 5 / m) * radius (p e) (p f) ∧
    (FiveSingleBlindRat (p e) (p f) (p j) → |p j 0 - midX (p e) (p f)| < 4 / 5 / m * radius (p e) (p f))

/-- **Both extreme robots are where dives end.** -/
structure SixGoalEveryStartTwo (m : ℕ) (o : ℝ) (p : Config n) (e f k x y g : Fin n) : Prop where
  four : SixGoalEveryStartFour o p e f k x y g
  cx : SixGoalEveryStartCol p k x g
  cy : SixGoalEveryStartCol p k y g
  gk : SixGoalEveryStartGood m p e f k
  gg : SixGoalEveryStartGood m p e f g

/-- **The extreme robot `k` is on an irrational place of the circle**, and so is `g`, or `g` is where a dive ends and `k` is not on its level: `k` is in the strip, or a robot `u` outside no longer hides an end from it. -/
structure SixGoalEveryStartSide (m : ℕ) (o : ℝ) (p : Config n) (e f k x y g : Fin n) : Prop where
  four : SixGoalEveryStartFour o p e f k x y g
  cx : SixGoalEveryStartCol p k x g
  cy : SixGoalEveryStartCol p k y g
  ik : SixGoalCircleIrr p e f k
  gg : SixGoalCircleIrr p e f g ∨ (SixGoalEveryStartGood m p e f g ∧ (SixGoalEveryStartStrip m p e f k ∨
    (p k 1 ≠ p g 1 ∧ ∃ u, (u = x ∨ u = y) ∧ ¬ InDisc (p e) (p f) (p u) ∧ turn (p e) (p u) (p k) ≠ 0 ∧ turn (p f) (p u) (p k) ≠ 0)))

/-- **`x` has passed `k`**: all are in the disc, `y` is strictly between `k` and `g`, and `x` is in the column of `k` or beyond it; `x` is lower than `g` as long as `g` is where a dive ends,
and a loose `y` hides neither end from `k`. -/
structure SixGoalEveryStartPast (m : ℕ) (o : ℝ) (p : Config n) (e f k x y g : Fin n) : Prop where
  four : SixGoalEveryStartFour o p e f k x y g
  cy : SixGoalEveryStartCol p k y g
  px : (p x 0 - p k 0) * (p g 0 - p k 0) ≤ 0
  disc : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (p j)
  ik : SixGoalCircleIrr p e f k
  sk : SixGoalEveryStartStrip m p e f k
  sg : SixGoalEveryStartStrip m p e f g
  fx : SixGoalEveryStartFirm p e f x
  fy : SixGoalEveryStartFirm p e f y
  gg : (SixGoalEveryStartGood m p e f g ∧ p x 1 < p g 1) ∨ (SixGoalCircleIrr p e f g ∧ (SixGoalReturnsLoose p e f y → p y 1 ≠ p g 1))
  off : SixGoalReturnsLoose p e f y → turn (p e) (p y) (p k) ≠ 0 ∧ turn (p f) (p y) (p k) ≠ 0
  tie : p x 0 = p k 0 → SixGoalReturnsLoose p e f x → (p x 0 - midX (p e) (p f)) ^ 2 + (p x 1 - p e 1) ^ 2 ≤ ((1 - 3 / 32 * (4 / 5 / m)) * radius (p e) (p f)) ^ 2

/-- One of the four states. -/
def SixGoalEveryStartAny (m : ℕ) (o : ℝ) (p : Config n) (e f : Fin n) : Prop := ∃ k x y g, SixGoalEveryStartOne m o p e f k x y g ∨ SixGoalEveryStartTwo m o p e f k x y g ∨
  SixGoalEveryStartSide m o p e f k x y g ∨ SixGoalEveryStartPast m o p e f k x y g

theorem SixGoalEveryStartCol.ne (C : SixGoalEveryStartCol p k x g) : p k 0 ≠ p x 0 ∧ p g 0 ≠ p x 0 ∧ p k 0 ≠ p g 0 := by
  unfold SixGoalEveryStartCol at C
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at C
  · simp at C
  · simp at C
  · nlinarith [sq_nonneg (p g 0 - p x 0)]

/-- The extreme robots see an end and have no reason to sink. -/
theorem sixGoalEveryStart_exts (F : SixGoalEveryStartFour o p e f k x y g) (hp : Function.Injective p) (Cx : SixGoalEveryStartCol p k x g) (Cy : SixGoalEveryStartCol p k y g) :
    (InDisc (p e) (p f) (p k) → (SeesOpaque p k e ∨ SeesOpaque p k f) ∧ ¬ FiveQuietReason p k) ∧ (InDisc (p e) (p f) (p g) → (SeesOpaque p g e ∨ SeesOpaque p g f) ∧ ¬ FiveQuietReason p g) := by
  obtain ⟨t, ht, h1, h2⟩ := sixGoalEveryStart_colExt F Cx Cy
  exact ⟨fun D => sixGoalEveryStart_ext F.pair hp ht F.ki.1 F.ki.2 h1 D, fun D => sixGoalEveryStart_ext F.pair hp (t := -t) (by rcases ht with h | h <;> rw [h] <;> norm_num) F.gi.1 F.gi.2 h2 D⟩

/-- A blind step with an extreme robot on the circle, seen from both sides. -/
theorem sixGoalEveryStart_noBlind (F : SixGoalEveryStartFour o p e f k x y g) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (Cx : SixGoalEveryStartCol p k x g) (Cy : SixGoalEveryStartCol p k y g)
    (D : InDisc (p e) (p f) (p x)) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : step5 χ n m col τ s p x ≠ p x) :
    (OnCirc (p e) (p f) (p g) → p k 1 = p g 1 ∧ SixGoalReturnsLoose p e f k) ∧ (OnCirc (p e) (p f) (p k) → p k 1 = p g 1 ∧ SixGoalReturnsLoose p e f g) := by
  have D' := (fiveQuiet_disc_swap F.pair.lev.symm).1 D
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) F.pair.lev.symm
  rcases Cx.side F.pair.ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases Cy.side F.pair.ho with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine ⟨fun C => sixGoalEveryStart_blindOn F hχ hp hs D na nb hm h1 h2 h4 C, fun C => ?_⟩
    have := sixGoalEveryStart_blindOn F.swap.flip hχ hp hs D' nb na hm (by linarith) (by linarith) (by linarith) ((cs _).1 C)
    exact ⟨this.1.symm, sixGoalComeBack_looseSwap (Pair.swap F.pair) this.2⟩
  · linarith
  · linarith
  · refine ⟨fun C => ?_, fun C => ?_⟩
    · have := sixGoalEveryStart_blindOn F.swap hχ hp hs D' nb na hm (by linarith) (by linarith) (by linarith) ((cs _).1 C)
      exact ⟨this.1, sixGoalComeBack_looseSwap (Pair.swap F.pair) this.2⟩
    · have := sixGoalEveryStart_blindOn F.flip hχ hp hs D na nb hm h1 h2 h4 C
      exact ⟨this.1.symm, this.2⟩

theorem SixGoalEveryStartStrip.wide (S : SixGoalEveryStartStrip m p e f j) (m2 : 2 ≤ m) (H : Pair o p e f) : |p j 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f) := by
  have := mul_pos (sixGoalEveryStart_w m2).1 (sixGoalEveryStart_pos H)
  refine S.trans ?_
  linarith

/-- A robot of the strip on the circle is not on the level of a place where a dive ends. -/
theorem sixGoalEveryStart_offLevel (H : Pair o p e f) (m2 : 2 ≤ m) (ki : k ≠ e ∧ k ≠ f) (C : OnCirc (p e) (p f) (p k)) (S : |p k 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f)) (G : SixGoalEveryStartGood m p e f g) : p k 1 < p g 1 := by
  have h1 := sixGoalEveryStart_deepOn H m2 ki.1 ki.2 C S
  have h2 := G.deep
  linarith

namespace SixGoalEveryStartRound

variable (R : SixGoalEveryStartRound χ col τ s o p q e f)
include R

theorem at' (j : Fin n) : q j = step5 χ n m col τ s p j := by rw [R.es]

theorem quiet (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) : q j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j)) := by
  rw [R.at' j]; exact sixGoalReturns_quiet R.ch R.inj R.old R.sg je jf so hv

theorem quietNear (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) : SixGoalInsideNear p j (q j) :=
  (R.quiet hv je jf so).imp id fun h => h.2.2.short

/-- An extreme robot where a dive ends rests, or goes to an irrational place of the circle. -/
theorem good (G : SixGoalReturnsLoose p e f j) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (nr : ¬ FiveQuietReason p j) :
    q j = p j ∨ (SixGoalCircleIrr q e f j ∧ SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j)) := by
  have := sixGoalEveryStart_loose (m := m) (col := col) (τ := τ) R.ch R.inj R.old R.sg G so nr
  rw [← R.at' j] at this
  by_cases h : q j = p j
  · exact Or.inl h
  · obtain ⟨h1, h2, h3⟩ := R.quiet G G.1.1 G.1.2 so |>.resolve_left h
    exact Or.inr ⟨(this.at R.ee R.ef).resolve_left h, h1, h2, h3⟩

theorem strip (m2 : 2 ≤ m) (lj : SixGoalReturnsLoose p e f j) (so : SeesOpaque p j e ∨ SeesOpaque p j f)
    (S : SixGoalEveryStartStrip m p e f j) (hv : p v 0 ≠ p j 0) (Sv : |p v 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f)) : SixGoalEveryStartStrip m q e f j := by
  unfold SixGoalEveryStartStrip
  rw [R.ee, R.ef, R.at' j]
  exact sixGoalEveryStart_inStrip R.ch R.inj R.old R.sg m2 lj so S hv Sv

end SixGoalEveryStartRound

/-- The next state from the two extreme robots. -/
theorem sixGoalEveryStart_put (F : SixGoalEveryStartFour o q e f k x y g) (Cx : SixGoalEveryStartCol q k x g) (Cy : SixGoalEveryStartCol q k y g)
    (hk : SixGoalEveryStartGood m q e f k ∨ (SixGoalCircleIrr q e f k ∧ SixGoalEveryStartStrip m q e f k)) (hg : SixGoalEveryStartGood m q e f g ∨ (SixGoalCircleIrr q e f g ∧ SixGoalEveryStartStrip m q e f g)) :
    SixGoalEveryStartAny m o q e f := by
  rcases hk with hk | ⟨hk, sk⟩ <;> rcases hg with hg | ⟨hg, sg⟩
  · exact ⟨k, x, y, g, Or.inr (Or.inl ⟨F, Cx, Cy, hk, hg⟩)⟩
  · exact ⟨g, x, y, k, Or.inr (Or.inr (Or.inl ⟨F.flip, Cx.symm, Cy.symm, hg, Or.inr ⟨hk, Or.inl sg⟩⟩))⟩
  · exact ⟨k, x, y, g, Or.inr (Or.inr (Or.inl ⟨F, Cx, Cy, hk, Or.inr ⟨hg, Or.inl sk⟩⟩))⟩
  · exact ⟨k, x, y, g, Or.inr (Or.inr (Or.inl ⟨F, Cx, Cy, hk, Or.inl hg⟩))⟩

/-- At a long step the other robot `y` of the small circle sees an end and has no reason to sink. -/
theorem sixGoalEveryStart_weirdY {X : P} (F : SixGoalEveryStartFour o p e f k x y g) (hp : Function.Injective p) (Cy : SixGoalEveryStartCol p k y g) (W : SixGoalEveryStartWeird p e f k x y g X) :
    (SeesOpaque p y e ∨ SeesOpaque p y f) ∧ ¬ FiveQuietReason p y := by
  have ly := F.pair.low y F.yi.1 F.yi.2
  have lev := F.pair.lev
  obtain ⟨x1, x2⟩ := F.pair.strict F.yi.1 F.yi.2
  have l1 := W.lev; have l2 := W.yg; have l3 := W.xy
  obtain ⟨n1, n2, -⟩ := Cy.ne
  constructor
  · by_contra h
    obtain ⟨na, nb⟩ := not_or.1 h
    obtain ⟨a, b, la, lb, aj, bj, ab, -, -, B, B'⟩ := sixGoalReturns_blind hp F.pair F.yi.1 F.yi.2 na nb W.ly.2.1
    have ha : p y 1 < p a 1 := by obtain ⟨t, t0, -, -, e1⟩ := B; rw [e1]; nlinarith
    have hb : p y 1 < p b 1 := by obtain ⟨t, t0, -, -, e1⟩ := B'; rw [e1, lev]; nlinarith
    have ma : a = k ∨ a = g := by
      rcases F.all a la.1.1 la.1.2 with d | d | d | d
      exacts [Or.inl d, by rw [d] at ha; linarith, absurd d aj, Or.inr d]
    have mb : b = k ∨ b = g := by
      rcases F.all b lb.1.1 lb.1.2 with d | d | d | d
      exacts [Or.inl d, by rw [d] at hb; linarith, absurd d bj, Or.inr d]
    rcases ma with d | d <;> rcases mb with d' | d'
    · exact ab (d.trans d'.symm)
    · rw [d] at B; rw [d'] at B'
      exact W.ly.2.2 (sixGoalEveryStart_sameHid F.pair F.yi.1 F.yi.2 B B' W.lev W.cy)
    · rw [d] at B; rw [d'] at B'
      exact W.ly.2.2 (sixGoalEveryStart_sameHid F.pair F.yi.1 F.yi.2 B B' W.lev.symm ((fiveEndlessRun_circ_swap W.lev).1 W.cy))
    · exact ab (d.trans d'.symm)
  · rintro (⟨v, vj, -, h0, h1⟩ | ⟨v, l, -, -, h1, h2, h3, h4⟩)
    · have ke : v ≠ e := fun h => by rw [h] at h0; rw [h0] at x2; exact lt_irrefl _ x2
      have kf : v ≠ f := fun h => by rw [h] at h0; rw [h0] at x1; exact lt_irrefl _ x1
      rcases F.all v ke kf with d | d | d | d <;> rw [d] at h0
      exacts [n1 h0, W.ne h0, vj d, n2 h0]
    · have ve : v ≠ e := fun h' => by rw [h'] at h1; linarith
      have vf : v ≠ f := fun h' => by rw [h'] at h1; linarith
      rcases F.all v ve vf with d | d | d | d <;> rw [d] at h1 h3 <;> linarith

namespace SixGoalEveryStartTwo

variable (S : SixGoalEveryStartTwo m o p e f k x y g)
include S

theorem flip : SixGoalEveryStartTwo m o p e f g x y k := ⟨S.four.flip, S.cx.symm, S.cy.symm, S.gg, S.gk⟩

theorem other : SixGoalEveryStartTwo m o p e f k y x g := ⟨S.four.other, S.cy, S.cx, S.gk, S.gg⟩

/-- The extreme robot `g`. -/
theorem moveG (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) :
    (q g = p g ∨ (SixGoalCircleIrr q e f g ∧ SixGoalEveryStartStrip m q e f g ∧ FiveQuietMove p e f g (q g) ∧ SeesOpaque p g e ∧ SeesOpaque p g f)) := by
  obtain ⟨-, h⟩ := sixGoalEveryStart_exts S.four R.inj S.cx S.cy
  obtain ⟨so, nr⟩ := h S.gg.loose.2.1
  exact (R.good S.gg.loose so nr).imp id fun h => ⟨h.1, R.strip m2 S.gg.loose so S.gg.strip (v := k) S.cx.ne.2.2 (S.gk.strip.wide m2 S.four.pair), h.2.2.2, h.2.1, h.2.2.1⟩

theorem nearG (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) : SixGoalInsideNear p g (q g) := (S.moveG R m2).imp id fun h => h.2.2.1.short

theorem stateG (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) : SixGoalEveryStartGood m q e f g ∨ (SixGoalCircleIrr q e f g ∧ SixGoalEveryStartStrip m q e f g) :=
  (S.moveG R m2).imp (fun h => S.gg.at R.ee R.ef h) fun h => ⟨h.1, h.2.1⟩

theorem moveX (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) : SixGoalInsideNear p x (q x) ∨ SixGoalEveryStartWeird p e f k x y g (q x) := by
  by_cases D : InDisc (p e) (p f) (p x)
  · by_cases so : SeesOpaque p x e ∨ SeesOpaque p x f
    · exact Or.inl (R.quietNear S.gg.loose S.four.xi.1 S.four.xi.2 so)
    · obtain ⟨na, nb⟩ := not_or.1 so
      rw [R.at' x]
      exact sixGoalEveryStart_blindIn S.four R.ch R.inj R.sg m2 S.cx S.cy S.gk S.gg D na nb
  · left
    by_cases hm : q x = p x
    · exact Or.inl hm
    rw [R.at' x] at hm ⊢
    exact (sixGoalEveryStart_outMover S.four R.ch R.inj R.sg S.cx S.cy D hm).2.1 x S.four.xi.1 S.four.xi.2

/-- At a long step of `x` the extreme robots see `y`. -/
theorem seesY {X : P} (hp : Function.Injective p) (W : SixGoalEveryStartWeird p e f k x y g X) : SeesOpaque p g y := by
  have F := S.four
  by_contra hn
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp hn
  have ll := sixGoalReturns_between hp F.pair S.gg.loose.2.1 W.ly.2.1 F.yg.symm B
  rcases F.all l ll.1.1 ll.1.2 with d | d | d | d
  · rw [d] at B
    rcases S.cy.side (o := 1) (Or.inl rfl) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (sixGoalCircle_betweenCol (o := -1) B (by linarith)).2; linarith
    · have := (sixGoalCircle_betweenCol (o := 1) B (by linarith)).2; linarith
  · rw [d] at B
    have cg := (circ_ends (q := p) W.lev).2
    obtain ⟨t, t0, t1, a0, a1⟩ := B
    have cx := W.cx; have cy := W.cy
    unfold OnCirc at cx cy cg
    rw [a0, a1] at cx
    have k1 : t * (1 - t) * ((p y 0 - p g 0) ^ 2 + (p y 1 - p g 1) ^ 2) = 0 := by linear_combination (1 - t) * cg + t * cy - cx
    have k2 := (mul_eq_zero.1 k1).resolve_left (mul_pos t0 (by linarith)).ne'
    have := W.yg
    nlinarith [sq_nonneg (p y 0 - p g 0), mul_pos (sub_pos.2 W.yg) (sub_pos.2 W.yg)]
  · exact l2 d
  · exact l1 d

/-- `x` lands in the column of the new place of `k` or beyond it. -/
theorem past (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (W : SixGoalEveryStartWeird p e f k x y g (q x)) (hx : (q x 0 - q k 0) * (q g 0 - q k 0) ≤ 0) (Cy : SixGoalEveryStartCol q k y g)
    (gy : q y = p y ∨ (SixGoalCircleIrr q e f y ∧ SeesOpaque p y e ∧ SeesOpaque p y f ∧ FiveQuietMove p e f y (q y))) : SixGoalEveryStartPast m o q e f k x y g := by
  have F := S.four
  have w := sixGoalEveryStart_w m2
  have small := sixGoalEveryStart_overGood F.pair S.gk S.gg (le_of_eq W.on)
  rw [← R.ee, ← R.ef] at small
  have lx : SixGoalReturnsLoose q e f x := sixGoalEveryStart_strict R.new F.xi (by linarith) (by linarith) small
  have kk := (S.flip.moveG R m2)
  obtain ⟨ik, sk, Mk, se, sf⟩ : SixGoalCircleIrr q e f k ∧ SixGoalEveryStartStrip m q e f k ∧ FiveQuietMove p e f k (q k) ∧ SeesOpaque p k e ∧ SeesOpaque p k f := by
    refine kk.resolve_left fun e1 => ?_
    have ng := S.nearG R m2
    have hC := W.on; have hl := W.low; have lev := W.lev
    rcases lt_or_gt_of_ne S.cx.ne.2.2 with h | h
    · have c1 := (RevisedThree.circ_between h hC (by rw [lev]; exact hl)).1
      have c2 := sixGoalInside_order (q := q) (Or.inl rfl) (S.flip.nearG R m2) ng (by linarith : (1 : ℝ) * p k 0 < 1 * p g 0)
      rw [e1] at hx c2; nlinarith
    · have c1 := (RevisedThree.circ_between h ((fiveEndlessRun_circ_swap lev).1 hC) hl).2
      have c2 := sixGoalInside_order (q := q) (Or.inl rfl) ng (S.flip.nearG R m2) (by linarith : (1 : ℝ) * p g 0 < 1 * p k 0)
      rw [e1] at hx c2; nlinarith
  have dy : InDisc (q e) (q f) (q y) := by
    rcases gy with h | ⟨h, -⟩
    · rw [R.ee, R.ef, h]; exact W.ly.2.1
    · exact le_of_eq h.1
  have fy : SixGoalEveryStartFirm q e f y := by
    rcases gy with h | ⟨h, -⟩
    · unfold SixGoalEveryStartFirm; rw [R.ee, R.ef, h]; exact fun h => W.ly.2.2 h.1
    · exact fun h' => h.2 h'.2
  have dg : InDisc (q e) (q f) (q g) ∧ SixGoalEveryStartStrip m q e f g := by
    rcases S.stateG R m2 with h | h
    exacts [⟨h.loose.2.1, h.strip⟩, ⟨le_of_eq h.1.1, h.2⟩]
  have ry : SixGoalReturnsLoose q e f y → q y = p y := fun ly => gy.resolve_right fun h => ly.2.2 h.1.1
  refine ⟨F.at' R.new, Cy, hx, fun j h1 h2 => ?_, ik, sk, dg.2, fun h => lx.2.2 h.1, fy, ?_, fun ly => ?_, fun _ _ => small⟩
  · rcases F.all j h1 h2 with d | d | d | d <;> rw [d]
    exacts [le_of_eq ik.1, lx.2.1, dy, dg.1]
  · rcases S.moveG R m2 with h | ⟨h1, -, M, -, -⟩
    · exact Or.inl ⟨S.gg.at R.ee R.ef h, by rw [h]; exact W.low⟩
    · refine Or.inr ⟨h1, fun ly => ?_⟩
      rw [ry ly]
      exact M.lev y F.yg (S.seesY R.inj W)
  · have sy := S.flip.seesY R.inj W.flip
    rw [R.ee, R.ef, ry ly]
    exact ⟨Mk.off e y F.ki.1.symm F.ky.symm F.yi.1.symm se sy, Mk.off f y F.ki.2.symm F.ky.symm F.yi.2.symm sf sy⟩

/-- **The next state**, for every choice. -/
theorem next (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) : SixGoalEveryStartAny m o q e f := by
  have nk := S.flip.nearG R m2
  have ng := S.nearG R m2
  have go : ∀ {x y : Fin n}, SixGoalEveryStartTwo m o p e f k x y g → SixGoalEveryStartWeird p e f k x y g (q x) → SixGoalEveryStartAny m o q e f := fun {x y} S W => by
    obtain ⟨so, nr⟩ := sixGoalEveryStart_weirdY S.four R.inj S.cy W
    have gy := R.good W.ly so nr
    have Cy : SixGoalEveryStartCol q k y g := S.cy.next nk (gy.imp id fun h => h.2.2.2.short) ng
    by_cases h1 : (q x 0 - q k 0) * (q g 0 - q k 0) ≤ 0
    · exact ⟨k, x, y, g, Or.inr (Or.inr (Or.inr (S.past R m2 W h1 Cy gy)))⟩
    by_cases h2 : (q x 0 - q g 0) * (q k 0 - q g 0) ≤ 0
    · exact ⟨g, x, y, k, Or.inr (Or.inr (Or.inr (S.flip.past R m2 W.flip h2 Cy.symm gy)))⟩
    refine sixGoalEveryStart_put (S.four.at' R.new) ?_ Cy (S.flip.stateG R m2) (S.stateG R m2)
    unfold SixGoalEveryStartCol
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 h1) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 h2) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> nlinarith
  rcases S.moveX R m2 with nx | W
  · rcases S.other.moveX R m2 with ny | W
    · exact sixGoalEveryStart_put (S.four.at' R.new) (S.cx.next nk nx ng) (S.cy.next nk ny ng) (S.flip.stateG R m2) (S.stateG R m2)
    · exact go S.other W
  · exact go S W

/-- **Nobody comes in.** -/
theorem noIn (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (out : ¬ InDisc (p e) (p f) (p x)) : ¬ InDisc (q e) (q f) (q x) := fun D => by
  rw [R.ee, R.ef, R.at' x] at D
  have hm : step5 χ n m col τ s p x ≠ p x := fun h => out (by rw [h] at D; exact D)
  obtain ⟨-, -, h⟩ := sixGoalEveryStart_outMover S.four R.ch R.inj R.sg S.cx S.cy out hm
  have w := sixGoalEveryStart_w m2
  exact out (sixGoalEveryStart_strict S.four.pair S.four.xi (by linarith) (by linarith) (sixGoalEveryStart_overGood S.four.pair S.gk S.gg (le_of_eq (h D).1))).2.1

end SixGoalEveryStartTwo

end States

section Next

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {a b e f g h i j k l r u v w x y z : Fin n}

/-- On an irrational place of the circle a robot rests, or it goes to another one off a line on which somebody outside hid an end from it. -/
theorem SixGoalEveryStartRound.irr (R : SixGoalEveryStartRound χ col τ s o p q e f) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (I : SixGoalCircleIrr p e f j) (so : SeesOpaque p j e ∨ SeesOpaque p j f) :
    q j = p j ∨ (SixGoalCircleIrr q e f j ∧ SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j) ∧
      ∃ u, u ≠ j ∧ (u ≠ e ∧ u ≠ f) ∧ SeesOpaque p j u ∧ ¬ InDisc (p e) (p f) (p u) ∧ (turn (p e) (p u) (p j) = 0 ∨ turn (p f) (p u) (p j) = 0)) := by
  refine (R.quiet hv je jf so).imp id fun ⟨h1, h2, M⟩ => ?_
  obtain ⟨ce, cf⟩ := circ_ends R.old.lev.symm
  rcases M.kind with ⟨h, -⟩ | ⟨-, -, F, h | ⟨u, uj, su, ou, K⟩⟩
  · exact absurd I.1 h
  · exact absurd h I.2
  · have ui : u ≠ e ∧ u ≠ f := ⟨fun h => ou (by rw [h]; exact le_of_eq ce), fun h => ou (by rw [h]; exact le_of_eq cf)⟩
    have C : OnCirc (p e) (p f) (q j) := F.resolve_right fun h => ou (h u uj su ui.1 ui.2)
    exact ⟨by unfold SixGoalCircleIrr; rw [R.ee, R.ef]; exact ⟨C, M.rat C⟩, h1, h2, M, u, uj, ui, su, ou, K⟩

/-- A sink above a robot of the circle that crosses the middle column stays in the disc. -/
theorem sixGoalEveryStart_tieNum {W r a K X Q z : ℝ} (w0 : 0 < W) (w1 : W ≤ 2 / 5) (r0 : 0 < r) (hk : a ^ 2 + K ^ 2 = r ^ 2) (hx : a ^ 2 + X ^ 2 ≤ ((1 - 3 / 32 * W) * r) ^ 2) (q0 : 0 ≤ Q) (hq : Q ≤ X + (K - X) / 3)
    (hz : |z| ≤ 37 / 32 * (W) * r / 3) : z ^ 2 + Q ^ 2 ≤ r ^ 2 := by
  have a0 := sq_nonneg a
  have a1 : X ≤ (1 - 3 / 32 * W) * r := (le_abs_self X).trans (abs_le_of_sq_le_sq (by linarith) (mul_nonneg (by linarith) r0.le))
  have a2 : K ≤ r := (le_abs_self K).trans (abs_le_of_sq_le_sq (by linarith) r0.le)
  have a3 : Q ≤ (1 - W / 16) * r := by linarith
  have a4 := pow_le_pow_left₀ q0 a3 2
  have a5 := sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2
  have a6 : (37 / 32 * W * r / 3) ^ 2 + ((1 - W / 16) * r) ^ 2 = r ^ 2 - r ^ 2 * (W * (1 / 8 - (1 / 256 + 1369 / 9216) * W)) := by ring
  have a7 : 0 ≤ r ^ 2 * (W * (1 / 8 - (1 / 256 + 1369 / 9216) * W)) := mul_nonneg (sq_nonneg r) (mul_nonneg w0.le (by linarith))
  linarith

namespace SixGoalEveryStartSide

variable (S : SixGoalEveryStartSide m o p e f k x y g)
include S

theorem other : SixGoalEveryStartSide m o p e f k y x g := ⟨S.four.other, S.cy, S.cx, S.ik, S.gg.imp id fun h => ⟨h.1, h.2.imp id fun ⟨h1, u, h2, h3⟩ => ⟨h1, u, h2.symm, h3⟩⟩⟩

theorem dg : InDisc (p e) (p f) (p g) := by
  rcases S.gg with h | h
  exacts [le_of_eq h.1, h.1.loose.2.1]

/-- The extreme robots are level only if both are on the circle. -/
theorem offLev (m2 : 2 ≤ m) (h : SixGoalReturnsLoose p e f g) : p k 1 ≠ p g 1 := by
  rcases S.gg with h1 | ⟨G, h1 | ⟨h1, -⟩⟩
  · exact absurd h1.1 h.2.2
  · exact (sixGoalEveryStart_offLevel S.four.pair m2 S.four.ki S.ik.1 (h1.wide m2 S.four.pair) G).ne
  · exact h1

theorem nearX (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) :
    SixGoalInsideNear p x (q x) ∧ (¬ InDisc (p e) (p f) (p x) → SixGoalReturnsLoose p e f g → q x = p x) := by
  by_cases D : InDisc (p e) (p f) (p x)
  · refine ⟨?_, fun h => absurd D h⟩
    by_cases so : SeesOpaque p x e ∨ SeesOpaque p x f
    · exact R.quietNear hv S.four.xi.1 S.four.xi.2 so
    · obtain ⟨na, nb⟩ := not_or.1 so
      by_cases hm : q x = p x
      · exact Or.inl hm
      rw [R.at' x] at hm
      obtain ⟨-, h⟩ := sixGoalEveryStart_noBlind S.four R.ch R.inj R.sg S.cx S.cy D na nb hm
      obtain ⟨h1, h2⟩ := h S.ik.1
      exact absurd h1 (S.offLev m2 h2)
  · by_cases hm : q x = p x
    · exact ⟨Or.inl hm, fun _ _ => hm⟩
    rw [R.at' x] at hm ⊢
    obtain ⟨h1, h2, -⟩ := sixGoalEveryStart_outMover S.four R.ch R.inj R.sg S.cx S.cy D hm
    exact ⟨h2 x S.four.xi.1 S.four.xi.2, fun _ h => absurd h1 (S.offLev m2 h)⟩

/-- **Nobody comes in.** -/
theorem noIn (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (out : ¬ InDisc (p e) (p f) (p x)) : ¬ InDisc (q e) (q f) (q x) := fun D => by
  rw [R.ee, R.ef, R.at' x] at D
  have hm : step5 χ n m col τ s p x ≠ p x := fun h => out (by rw [h] at D; exact D)
  obtain ⟨h1, -, h⟩ := sixGoalEveryStart_outMover S.four R.ch R.inj R.sg S.cx S.cy out hm
  rcases S.gg with h2 | h2
  · exact (h D).2 ⟨S.ik.1, h2.1⟩
  · exact S.offLev m2 h2.1.loose h1

/-- **The next state**, for every choice. -/
theorem next (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) : SixGoalEveryStartAny m o q e f := by
  have F := S.four
  obtain ⟨xk, xg⟩ := sixGoalEveryStart_exts F R.inj S.cx S.cy
  obtain ⟨sk, -⟩ := xk (le_of_eq S.ik.1)
  obtain ⟨sg, ng⟩ := xg S.dg
  have mk := R.irr hv F.ki.1 F.ki.2 S.ik sk
  have ik : SixGoalCircleIrr q e f k := by
    rcases mk with h | h
    exacts [sixGoalEveryStart_irrAt S.ik R.ee R.ef h, h.1]
  have nk := R.quietNear hv F.ki.1 F.ki.2 sk
  have nG := R.quietNear hv F.gi.1 F.gi.2 sg
  obtain ⟨nx, rx⟩ := S.nearX R m2 hv
  obtain ⟨ny, ry⟩ := S.other.nearX R m2 hv
  refine ⟨k, x, y, g, Or.inr (Or.inr (Or.inl ⟨F.at' R.new, S.cx.next nk nx nG, S.cy.next nk ny nG, ik, ?_⟩))⟩
  rcases S.gg with h | ⟨G, K⟩
  · left
    rcases R.irr hv F.gi.1 F.gi.2 h sg with h' | h'
    exacts [sixGoalEveryStart_irrAt h R.ee R.ef h', h'.1]
  rcases R.good G.loose sg ng with hg | hg
  swap
  · exact Or.inl hg.1
  refine Or.inr ⟨G.at R.ee R.ef hg, ?_⟩
  have rest : ∀ u, (u = x ∨ u = y) → ¬ InDisc (p e) (p f) (p u) → q u = p u := fun u hu ou => by
    rcases hu with d | d <;> rw [d] at ou ⊢
    exacts [rx ou G.loose, ry ou G.loose]
  rcases mk with hk | ⟨-, se, sf, M, u, uk, ui, su, ou, T⟩
  · refine K.imp (fun h => h.at R.ee R.ef hk) fun ⟨h1, u, h2, h3, h4⟩ => ⟨by rw [hk, hg]; exact h1, u, h2, ?_⟩
    rw [R.ee, R.ef, hk, rest u h2 h3]; exact ⟨h3, h4⟩
  right
  have ux : u = x ∨ u = y := by
    rcases F.all u ui.1 ui.2 with d | d | d | d
    exacts [absurd d uk, Or.inl d, Or.inr d, absurd (d ▸ G.loose.2.1) ou]
  obtain ⟨ce, cf⟩ := circ_ends R.old.lev.symm
  refine ⟨?_, u, ux, by rw [R.ee, R.ef, rest u ux ou]; exact ou, by rw [R.ee, rest u ux ou]; exact M.off e u F.ki.1.symm uk ui.1.symm se su,
    by rw [R.ef, rest u ux ou]; exact M.off f u F.ki.2.symm uk ui.2.symm sf su⟩
  rw [hg]
  by_cases sg' : SeesOpaque p k g
  · exact (M.lev g F.kg.symm sg').symm
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest R.inj sg'
  have ll := sixGoalReturns_between R.inj F.pair (le_of_eq S.ik.1) G.loose.2.1 F.kg B
  have lx : l = x ∨ l = y := by
    rcases F.all l ll.1.1 ll.1.2 with d | d | d | d
    exacts [absurd d l1, Or.inl d, Or.inr d, absurd d l2]
  have lu : l ≠ u := fun h => ou (h ▸ ll.2.1)
  have Sk : SixGoalEveryStartStrip m p e f k := by
    refine K.resolve_right fun hK => ?_
    obtain ⟨-, u', h2, h3, h4, h5⟩ := hK
    have : u' = u := by
      have : l ≠ u' := fun h => h3 (h ▸ ll.2.1)
      rcases lx with d | d <;> rcases ux with d' | d' <;> rcases h2 with d'' | d''
      · exact d''.trans d'.symm
      · exact absurd (d.trans d'.symm) lu
      · exact absurd (d.trans d''.symm) this
      · exact d''.trans d'.symm
      · exact d''.trans d'.symm
      · exact absurd (d.trans d''.symm) this
      · exact absurd (d.trans d'.symm) lu
      · exact d''.trans d'.symm
    rw [this] at h4 h5
    exact T.elim h4 h5
  have Cl : SixGoalEveryStartCol p k l g := by rcases lx with d | d <;> rw [d]; exacts [S.cx, S.cy]
  have wide : |q k 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f) := by
    have sh := M.short l Cl.ne.1.symm
    have h1 := Sk; have h2 := G.strip
    have w := mul_pos (sixGoalEveryStart_w m2).1 (sixGoalEveryStart_pos R.old)
    unfold SixGoalEveryStartStrip at h1 h2
    rw [abs_le] at h1 h2 ⊢
    rw [abs_lt] at sh
    have hl : |p l 0 - p k 0| ≤ 2 * (37 / 32 * (4 / 5 / m) * radius (p e) (p f)) := by
      rw [abs_le]
      rcases Cl.side (o := 1) (Or.inl rfl) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    constructor <;> linarith [h1.1, h1.2, sh.1, sh.2]
  have := sixGoalEveryStart_offLevel R.new m2 F.ki ik.1 (by rw [R.ee, R.ef]; exact wide) (G.at R.ee R.ef hg)
  rw [hg] at this
  exact this.ne

end SixGoalEveryStartSide

namespace SixGoalEveryStartPast

variable (S : SixGoalEveryStartPast m o p e f k x y g)
include S

/-- The columns in the order of one direction: `x`, `k` in this order or together, then `y`, then `g`. -/
theorem order : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * p x 0 ≤ t * p k 0 ∧ t * p k 0 < t * p y 0 ∧ t * p y 0 < t * p g 0 := by
  have h := S.px
  rcases S.cy.side (o := 1) (Or.inl rfl) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, Or.inl rfl, by nlinarith, h1, h2⟩
  · exact ⟨-1, Or.inr rfl, by nlinarith, by linarith, by linarith⟩

theorem kg (m2 : 2 ≤ m) (G : SixGoalEveryStartGood m p e f g) : p k 1 < p g 1 := sixGoalEveryStart_offLevel S.four.pair m2 S.four.ki S.ik.1 (S.sk.wide m2 S.four.pair) G

/-- `k` sees an end or rests. -/
theorem kSees (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p k ≠ p k) : SeesOpaque p k e ∨ SeesOpaque p k f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  have F := S.four
  have F' : SixGoalEveryStartFour o p e f x k y g := ⟨F.pair, F.xi, F.ki, F.yi, F.gi, fun j h1 h2 => by rcases F.all j h1 h2 with h | h | h | h <;> simp [h], F.kx.symm, F.xy, F.xg, F.ky, F.kg, F.yg⟩
  obtain ⟨K, L, h, h', T, lh, lh', mem, -⟩ := sixGoalEveryStart_blind F' hχ hp hs (le_of_eq S.ik.1) na nb hm
  obtain ⟨t, ht, h1, h2, h3⟩ := S.order
  have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'; have l1 := T.lev
  have hy : h ≠ y := fun d => (S.off (d ▸ lh)).1 (by
    have B := fiveQuiet_between_turn T.B
    rw [d] at B; unfold turn at B ⊢; linarith)
  have hy' : h' ≠ y := fun d => (S.off (d ▸ lh')).2 (by
    have B := fiveQuiet_between_turn T.B'
    rw [d] at B; unfold turn at B ⊢; linarith)
  have hh : h ≠ h' := fun d => by rw [d] at c3; linarith
  have lvl : ∀ G : SixGoalReturnsLoose p e f g, p x 1 = p g 1 → False := fun G e1 => by
    rcases S.gg with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.ne e1
    · exact G.2.2 h.1
  have so : t = o ∨ t = -o := by rcases ht with a | a <;> rcases F.pair.ho with b | b <;> rw [a, b] <;> norm_num
  rcases mem h T.nh.1 T.sh with d | d | d
  · rcases mem h' T.nh'.1 T.sh' with d' | d' | d'
    · exact hh (d.trans d'.symm)
    · exact hy' d'
    · rw [d] at c3; rw [d'] at c4
      have hL : L = g := by
        rcases mem L T.nr T.sr with b | b | b
        · rw [b] at c2; linarith
        · rcases T.outr g F.kg.symm (d' ▸ T.sh') with a | ⟨a, -⟩ <;> rw [b] at a
          · rcases so with b' | b' <;> rw [b'] at h1 h2 h3 <;> linarith
          · rw [a] at h3; exact absurd h3 (lt_irrefl _)
        · exact b
      have hK : K = x := by
        rcases mem K T.nk T.sk with b | b | b
        · exact b
        · rw [b] at c1; rcases so with b' | b' <;> rw [b'] at h1 h2 h3 <;> linarith
        · rw [b] at c1; linarith
      rw [hK, hL] at l1
      exact lvl (d' ▸ lh') l1
  · exact hy d
  · rcases mem h' T.nh'.1 T.sh' with d' | d' | d'
    · rw [d] at c3; rw [d'] at c4
      have hK : K = g := by
        rcases mem K T.nk T.sk with b | b | b
        · rw [b] at c1; linarith
        · rcases T.outk g F.kg.symm (d ▸ T.sh) with a | ⟨a, -⟩ <;> rw [b] at a
          · rcases so with b' | b' <;> rw [b'] at h1 h2 h3 <;> linarith
          · rw [a] at h3; exact absurd h3 (lt_irrefl _)
        · exact b
      have hL : L = x := by
        rcases mem L T.nr T.sr with b | b | b
        · exact b
        · rw [b] at c2; rcases so with b' | b' <;> rw [b'] at h1 h2 h3 <;> linarith
        · rw [b] at c2; linarith
      rw [hK, hL] at l1
      exact lvl (d ▸ lh) l1.symm
    · exact hy' d'
    · exact hh (d.trans d'.symm)

/-- `y` sees an end or rests, and it has no reason to sink. -/
theorem ySees (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (m2 : 2 ≤ m) (hm : step5 χ n m col τ s p y ≠ p y) : SeesOpaque p y e ∨ SeesOpaque p y f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  have F := S.four
  have F' : SixGoalEveryStartFour o p e f k y x g := F.other
  obtain ⟨K, L, h, h', T, lh, lh', mem, -⟩ := sixGoalEveryStart_blind F' hχ hp hs (S.disc y F.yi.1 F.yi.2) na nb hm
  obtain ⟨t, ht, h1, h2, h3⟩ := S.order
  have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'; have l1 := T.lev
  have so : t = o ∨ t = -o := by rcases ht with a | a <;> rcases F.pair.ho with b | b <;> rw [a, b] <;> norm_num
  have lvl : ∀ (v : Fin n) (G : SixGoalReturnsLoose p e f g), (v = k ∨ v = x) → p v 1 = p g 1 → False := fun v G hv e1 => by
    rcases S.gg with ⟨G', h⟩ | ⟨h, -⟩
    · rcases hv with d | d <;> rw [d] at e1
      exacts [(S.kg m2 G').ne e1, h.ne e1]
    · exact G.2.2 h.1
  rcases so with b' | b' <;> rw [b'] at h1 h2 h3
  · -- `g` is on the side of `e`
    have hg : h = g := by rcases mem h T.nh.1 T.sh with d | d | d; exacts [by rw [d] at c3; linarith, by rw [d] at c3; linarith, d]
    have hK : K = g := by
      rcases mem K T.nk T.sk with d | d | d
      exacts [by rw [d] at c1; linarith, by rw [d] at c1; linarith, d]
    have hL : L = k ∨ L = x := by rcases mem L T.nr T.sr with d | d | d; exacts [Or.inl d, Or.inr d, by rw [d] at c2; linarith]
    exact lvl L (hg ▸ lh) hL (by rw [← l1, hK])
  · have hg : h' = g := by rcases mem h' T.nh'.1 T.sh' with d | d | d; exacts [by rw [d] at c4; linarith, by rw [d] at c4; linarith, d]
    have hL : L = g := by
      rcases mem L T.nr T.sr with d | d | d
      exacts [by rw [d] at c2; linarith, by rw [d] at c2; linarith, d]
    have hK : K = k ∨ K = x := by rcases mem K T.nk T.sk with d | d | d; exacts [Or.inl d, Or.inr d, by rw [d] at c1; linarith]
    exact lvl K (hg ▸ lh') hK (by rw [l1, hL])

theorem yReason (m2 : 2 ≤ m) (ly : SixGoalReturnsLoose p e f y) : ¬ FiveQuietReason p y := by
  have F := S.four
  obtain ⟨t, ht, h1, h2, h3⟩ := S.order
  obtain ⟨x1, x2⟩ := F.pair.strict F.yi.1 F.yi.2
  have low := F.pair.low y F.yi.1 F.yi.2
  have lev := F.pair.lev
  have lvl : ∀ v : Fin n, (v = k ∨ v = x) → p g 1 = p y 1 → p v 1 = p y 1 → False := fun v hv e1 e2 => by
    rcases S.gg with ⟨G', h⟩ | ⟨-, h⟩
    · rcases hv with d | d <;> rw [d, ← e1] at e2
      exacts [(S.kg m2 G').ne e2, h.ne e2]
    · exact h ly e1.symm
  rintro (⟨v, vj, -, h0, -⟩ | ⟨v, l, -, -, e1, e2, e3, e4⟩)
  · have ke : v ≠ e := fun h => by rw [h] at h0; rw [h0] at x2; exact lt_irrefl _ x2
    have kf : v ≠ f := fun h => by rw [h] at h0; rw [h0] at x1; exact lt_irrefl _ x1
    rcases F.all v ke kf with d | d | d | d <;> rw [d] at h0
    exacts [by rw [h0] at h2; exact lt_irrefl _ h2, by rw [h0] at h1; linarith, vj d, by rw [h0] at h3; exact lt_irrefl _ h3]
  · have ne : ∀ v, p v 1 = p y 1 → v ≠ e ∧ v ≠ f := fun v h => ⟨fun h' => by rw [h'] at h; linarith, fun h' => by rw [h'] at h; linarith⟩
    rcases ht with b | b <;> rw [b] at h1 h2 h3
    · have hl : l = g := by rcases F.all l (ne l e2).1 (ne l e2).2 with d | d | d | d; exacts [by rw [d] at e4; linarith, by rw [d] at e4; linarith, by rw [d] at e4; linarith, d]
      have hv : v = k ∨ v = x := by rcases F.all v (ne v e1).1 (ne v e1).2 with d | d | d | d; exacts [Or.inl d, Or.inr d, by rw [d] at e3; linarith, by rw [d] at e3; linarith]
      exact lvl v hv (hl ▸ e2) e1
    · have hl : v = g := by rcases F.all v (ne v e1).1 (ne v e1).2 with d | d | d | d; exacts [by rw [d] at e3; linarith, by rw [d] at e3; linarith, by rw [d] at e3; linarith, d]
      have hv : l = k ∨ l = x := by rcases F.all l (ne l e2).1 (ne l e2).2 with d | d | d | d; exacts [Or.inl d, Or.inr d, by rw [d] at e4; linarith, by rw [d] at e4; linarith]
      exact lvl l hv (hl ▸ e1) e2

theorem gEnd (hp : Function.Injective p) : (SeesOpaque p g e ∨ SeesOpaque p g f) ∧ ¬ FiveQuietReason p g := by
  have F := S.four
  obtain ⟨t, ht, h1, h2, h3⟩ := S.order
  exact sixGoalEveryStart_ext F.pair hp (t := -t) (by rcases ht with h | h <;> rw [h] <;> norm_num) F.gi.1 F.gi.2 (fun v a b c => by
    rcases F.all v a b with d | d | d | d
    exacts [by rw [d]; linarith, by rw [d]; linarith, by rw [d]; linarith, absurd d c]) (S.disc g F.gi.1 F.gi.2)

theorem xSees (hp : Function.Injective p) : SeesOpaque p x e ∨ SeesOpaque p x f := by
  have F := S.four
  obtain ⟨t, ht, h1, h2, h3⟩ := S.order
  by_contra h
  obtain ⟨na, nb⟩ := not_or.1 h
  obtain ⟨a, b, la, lb, aj, bj, -, -, -, B, B'⟩ := sixGoalReturns_blind hp F.pair F.xi.1 F.xi.2 na nb (S.disc x F.xi.1 F.xi.2)
  obtain ⟨x1, x2⟩ := F.pair.strict F.xi.1 F.xi.2
  have c1 := (sixGoalCircle_betweenCol B x2).1
  have c2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
  have ge : ∀ v, v ≠ e → v ≠ f → t * p x 0 ≤ t * p v 0 := fun v a b => by rcases F.all v a b with d | d | d | d <;> rw [d] <;> linarith
  have e1 := ge a la.1.1 la.1.2
  have e2 := ge b lb.1.1 lb.1.2
  rcases ht with rfl | rfl <;> rcases F.pair.ho with rfl | rfl <;> linarith

/-- **The next state**, for every choice. -/
theorem next (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) : SixGoalEveryStartAny m o q e f := by
  have F := S.four
  obtain ⟨t, ht, o1, o2, o3⟩ := S.order
  have rk : q k = p k := by
    by_contra hm
    have hm' := hm
    rw [R.at' k] at hm'
    rw [R.at' k] at hm
    exact hm (sixGoalEveryStart_irrRest R.ch R.inj R.old R.sg hv F.ki.1 F.ki.2 S.ik (S.kSees R.ch R.inj R.sg hm') S.disc)
  have my : q y = p y ∨ (SixGoalCircleIrr q e f y ∧ SixGoalInsideNear p y (q y)) := by
    by_cases hm : q y = p y
    · exact Or.inl hm
    have so := S.ySees R.ch R.inj R.sg m2 (by rw [← R.at' y]; exact hm)
    by_cases C : OnCirc (p e) (p f) (p y)
    · exact absurd (by rw [R.at' y]; exact sixGoalEveryStart_irrRest R.ch R.inj R.old R.sg hv F.yi.1 F.yi.2 ⟨C, fun h => S.fy ⟨C, h⟩⟩ so S.disc) hm
    · have ly : SixGoalReturnsLoose p e f y := ⟨F.yi, S.disc y F.yi.1 F.yi.2, C⟩
      have := (R.good ly so (S.yReason m2 ly)).resolve_left hm
      exact Or.inr ⟨this.1, Or.inr this.2.2.2.short⟩
  have ry : SixGoalReturnsLoose q e f y → q y = p y := fun ly => my.resolve_right fun h => ly.2.2 h.1.1
  obtain ⟨sg, ng⟩ := S.gEnd R.inj
  have mg : (q g = p g ∨ (SixGoalEveryStartGood m p e f g ∧ SixGoalCircleIrr q e f g ∧ FiveQuietMove p e f g (q g))) ∧ SixGoalEveryStartStrip m q e f g := by
    rcases S.gg with ⟨G, -⟩ | ⟨I, -⟩
    · refine ⟨(R.good G.loose sg ng).imp id fun h => ⟨G, h.1, h.2.2.2⟩, R.strip m2 G.loose sg S.sg (v := k) ?_ (S.sk.wide m2 F.pair)⟩
      exact S.cy.ne.2.2
    · have : q g = p g := by rw [R.at' g]; exact sixGoalEveryStart_irrRest R.ch R.inj R.old R.sg hv F.gi.1 F.gi.2 I sg S.disc
      exact ⟨Or.inl this, S.sg.at R.ee R.ef this⟩
  have nk : SixGoalInsideNear p k (q k) := Or.inl rk
  have ny : SixGoalInsideNear p y (q y) := my.elim Or.inl fun h => h.2
  have nG : SixGoalInsideNear p g (q g) := mg.1.imp id fun h => h.2.2.short
  have Cy := S.cy.next nk ny nG
  have ik := sixGoalEveryStart_irrAt S.ik R.ee R.ef rk
  have sk := S.sk.at R.ee R.ef rk
  have dy : InDisc (q e) (q f) (q y) := by
    rcases my with h | h
    · rw [R.ee, R.ef, h]; exact S.disc y F.yi.1 F.yi.2
    · exact le_of_eq h.1.1
  have dg : InDisc (q e) (q f) (q g) := by
    rcases mg.1 with h | h
    · rw [R.ee, R.ef, h]; exact S.disc g F.gi.1 F.gi.2
    · exact le_of_eq h.2.1.1
  have fy : SixGoalEveryStartFirm q e f y := by
    rcases my with h | h
    · unfold SixGoalEveryStartFirm; rw [R.ee, R.ef, h]; exact S.fy
    · exact fun h' => h.1.2 h'.2
  have okg : t * q k 0 < t * q g 0 := sixGoalInside_order ht nk nG (o2.trans o3)
  -- `x` stays in the column of `k` or beyond it
  have close : t * q x 0 ≤ t * q k 0 → InDisc (q e) (q f) (q x) → SixGoalEveryStartFirm q e f x → q x 1 ≤ p x 1 →
      (q x 0 = q k 0 → SixGoalReturnsLoose q e f x → (q x 0 - midX (q e) (q f)) ^ 2 + (q x 1 - q e 1) ^ 2 ≤ ((1 - 3 / 32 * (4 / 5 / m)) * radius (q e) (q f)) ^ 2) → SixGoalEveryStartAny m o q e f := fun h1 dx fx lx tx => by
    refine ⟨k, x, y, g, Or.inr (Or.inr (Or.inr ⟨F.at' R.new, Cy, ?_, fun j a b => ?_, ik, sk, mg.2, fx, fy, ?_, fun ly => ?_, tx⟩))⟩
    · rcases ht with b | b <;> rw [b] at h1 okg <;> nlinarith
    · rcases F.all j a b with d | d | d | d <;> rw [d]
      exacts [le_of_eq ik.1, dx, dy, dg]
    · rcases mg.1 with hg | ⟨-, I, M⟩
      · rcases S.gg with ⟨G, h⟩ | ⟨I, h⟩
        · exact Or.inl ⟨G.at R.ee R.ef hg, by rw [hg]; linarith⟩
        · refine Or.inr ⟨sixGoalEveryStart_irrAt I R.ee R.ef hg, fun ly => ?_⟩
          have e1 := ry ly
          rw [hg, e1]
          exact h (sixGoalEveryStart_looseAt ly R.ee.symm R.ef.symm e1.symm)
      · refine Or.inr ⟨I, fun ly => ?_⟩
        rw [ry ly]
        refine M.lev y F.yg ?_
        by_contra hn
        obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest R.inj hn
        have ll := sixGoalReturns_between R.inj F.pair (S.disc g F.gi.1 F.gi.2) (S.disc y F.yi.1 F.yi.2) F.yg.symm B
        have := (sixGoalCircle_betweenCol (o := -t) B (by linarith)).2
        rcases F.all l ll.1.1 ll.1.2 with d | d | d | d
        exacts [by rw [d] at this; linarith, by rw [d] at this; linarith, l2 d, l1 d]
    · have e1 := ry ly
      rw [R.ee, R.ef, e1, rk]
      exact S.off (sixGoalEveryStart_looseAt ly R.ee.symm R.ef.symm e1.symm)
  have sx := S.xSees R.inj
  have dx := S.disc x F.xi.1 F.xi.2
  by_cases hm : q x = p x
  · refine close (by rw [hm, rk]; exact o1) (by rw [R.ee, R.ef, hm]; exact dx) (by unfold SixGoalEveryStartFirm; rw [R.ee, R.ef, hm]; exact S.fx) (by rw [hm]) fun h1 h2 => ?_
    rw [R.ee, R.ef, hm]
    rw [hm, rk] at h1
    exact S.tie h1 (sixGoalEveryStart_looseAt h2 R.ee.symm R.ef.symm hm.symm)
  have nC : ¬ OnCirc (p e) (p f) (p x) := fun C => hm (by rw [R.at' x]; exact sixGoalEveryStart_irrRest R.ch R.inj R.old R.sg hv F.xi.1 F.xi.2 ⟨C, fun h => S.fx ⟨C, h⟩⟩ sx S.disc)
  have lx : SixGoalReturnsLoose p e f x := ⟨F.xi, dx, nC⟩
  obtain ⟨se, sf, M⟩ := (R.quiet hv F.xi.1 F.xi.2 sx).resolve_left hm
  have down : q x 1 ≤ p x 1 := by
    rcases M.kind with ⟨-, h, -⟩ | ⟨h, -⟩
    exacts [h.le, absurd h nC]
  rcases o1.lt_or_eq with o1' | o1'
  · obtain ⟨-, nr⟩ := sixGoalEveryStart_ext F.pair R.inj ht F.xi.1 F.xi.2 (fun v a b c => by
      rcases F.all v a b with d | d | d | d
      exacts [by rw [d]; exact o1', absurd d c, by rw [d]; linarith, by rw [d]; linarith]) dx
    obtain ⟨I, -⟩ := (R.good lx sx nr).resolve_left hm
    have := sixGoalInside_order (q := q) ht (Or.inr M.short) nk o1'
    exact close this.le (le_of_eq I.1) (fun h => I.2 h.2) down fun h => absurd (by rw [h]) this.ne
  -- `x` was in the column of `k`
  have t0 : t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> norm_num
  have e0 : p x 0 = p k 0 := mul_left_cancel₀ t0 o1'
  have ne : q x 0 ≠ q k 0 := by rw [rk, ← e0]; exact M.ne
  have H := F.pair
  have T := S.tie e0 lx
  have w := sixGoalEveryStart_w m2
  have hR := sixGoalEveryStart_pos H
  have Dk : p k 1 < p x 1 := by
    have h1 := S.ik.1; have h2 := lx.2.1
    have l1 := H.low k F.ki.1 F.ki.2; have l2 := H.low x F.xi.1 F.xi.2
    unfold OnCirc at h1; unfold InDisc at h2
    rw [e0] at h2
    have : p k 1 ≠ p x 1 := fun h => F.kx (R.inj (P_ext e0.symm h))
    refine lt_of_le_of_ne ?_ this
    by_contra h
    nlinarith [not_le.1 h]
  have sk' : SeesOpaque p x k := by
    by_contra hn
    obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest R.inj hn
    have ll := sixGoalReturns_between R.inj H dx (le_of_eq S.ik.1) F.kx.symm B
    obtain ⟨c, -, -, a0, -⟩ := B
    have : p l 0 = p k 0 := by rw [a0, e0]; ring
    rcases F.all l ll.1.1 ll.1.2 with d | d | d | d
    exacts [l2 d, l1 d, by rw [← this, d] at o2; exact lt_irrefl _ o2, by rw [← this, d] at o2; linarith]
  have fx : InDisc (q e) (q f) (q x) ∧ SixGoalEveryStartFirm q e f x := by
    have K := sixGoalEveryStart_sink (m := m) (col := col) (τ := τ) R.ch R.inj H R.sg F.xi.1 F.xi.2 se sf nC (by rw [← R.at' x]; exact hm)
    rw [← R.at' x] at K
    unfold SixGoalEveryStartFirm
    rw [R.ee, R.ef]
    by_cases C : OnCirc (p e) (p f) (q x)
    · exact ⟨le_of_eq C, fun h => M.rat C h.2⟩
    refine ⟨?_, fun h => C h.1⟩
    have k1 := (K.1.resolve_left C).2 k F.kx sk' e0.symm
    have Sy : |p y 0 - midX (p e) (p f)| ≤ 37 / 32 * (4 / 5 / m) * radius (p e) (p f) := by
      have h1 := S.sk; have h2 := S.sg
      unfold SixGoalEveryStartStrip at h1 h2
      rw [abs_le] at h1 h2 ⊢
      rcases ht with b | b <;> rw [b] at o2 o3 <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have Sx : |p x 0 - midX (p e) (p f)| ≤ 37 / 32 * (4 / 5 / m) * radius (p e) (p f) := by rw [e0]; exact S.sk
    have wR := mul_pos w.1 hR
    have N := (sixGoalEveryStart_inNum (u := p x 0 - midX (p e) (p f)) (d := q x 0 - p x 0) (v := p y 0 - midX (p e) (p f)) Sx Sy (by linarith)
      (by rw [sub_sub_sub_cancel_right]; exact M.short y (by rw [e0]; exact S.cy.ne.1.symm)) (by
        have e1 : (p x 0 - midX (p e) (p f) = 0) = (p x 0 = midX (p e) (p f)) := propext sub_eq_zero
        simp only [e1]; linarith [K.2])).2
    rw [show p x 0 - midX (p e) (p f) + (q x 0 - p x 0) = q x 0 - midX (p e) (p f) by ring, e0] at N
    rw [abs_of_neg (by linarith)] at k1
    have h1 := S.ik.1
    have lq : q x 1 < p e 1 := M.low
    have l1 := H.low k F.ki.1 F.ki.2; have l2 := H.low x F.xi.1 F.xi.2
    unfold OnCirc at h1
    unfold InDisc
    rcases N with N | N
    · have := sq_le_sq.2 N
      have : (q x 1 - p e 1) ^ 2 ≤ (p k 1 - p e 1) ^ 2 := by nlinarith
      linarith
    · have := sixGoalEveryStart_tieNum (a := p k 0 - midX (p e) (p f)) (K := p e 1 - p k 1) (X := p e 1 - p x 1) (Q := p e 1 - q x 1) w.1 w.2 hR (by linear_combination h1) (by rw [e0] at T; linarith) (by linarith) (by linarith) N
      linarith
  rcases lt_or_gt_of_ne (fun h => ne (mul_left_cancel₀ t0 h) : t * q x 0 ≠ t * q k 0) with h | h
  · exact close h.le fx.1 fx.2 down fun h' => absurd h' ne
  · have h' : t * q x 0 < t * q g 0 := sixGoalInside_order ht (Or.inr M.short) nG (by linarith)
    refine ⟨k, x, y, g, Or.inr (Or.inr (Or.inl ⟨F.at' R.new, sixGoalEveryStart_colOf ht h h', Cy, ik, ?_⟩))⟩
    rcases mg.1 with hg | ⟨-, I, -⟩
    · rcases S.gg with ⟨G, -⟩ | ⟨I, -⟩
      exacts [Or.inr ⟨G.at R.ee R.ef hg, Or.inl sk⟩, Or.inl (sixGoalEveryStart_irrAt I R.ee R.ef hg)]
    · exact Or.inl I

end SixGoalEveryStartPast

end Next

section Start

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {a b e f g h i j k l r u v w x y z : Fin n}

theorem sixGoalEveryStart_deepNum {W r u D : ℝ} (w0 : 0 < W) (w1 : W ≤ 2 / 5) (r0 : 0 < r) (d0 : 0 < D) (hu : |u| ≤ 55 / 32 * W * r) (h : u ^ 2 + D ^ 2 = r ^ 2) : (1 - 83 / 96 * W) * r < D := by
  have a5 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
  by_contra hn
  have a4 := pow_le_pow_left₀ d0.le (not_lt.1 hn) 2
  have a6 : (55 / 32 * W * r) ^ 2 + ((1 - 83 / 96 * W) * r) ^ 2 = r ^ 2 - r ^ 2 * (W * (83 / 48 - (3025 / 1024 + 6889 / 9216) * W)) := by ring
  have a7 : 0 < r ^ 2 * (W * (83 / 48 - (3025 / 1024 + 6889 / 9216) * W)) := mul_pos (by positivity) (mul_pos w0 (by linarith))
  linarith

theorem sixGoalEveryStart_sinkNum {W r u D : ℝ} (w0 : 0 < W) (w1 : W ≤ 2 / 5) (r0 : 0 < r) (d0 : 0 < D) (hu : |u| ≤ 37 / 32 * W * r) (h : D ≤ (1 - 83 / 96 * W) * r) : u ^ 2 + D ^ 2 < r ^ 2 := by
  have a5 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
  have a4 := pow_le_pow_left₀ d0.le h 2
  have a6 : (37 / 32 * W * r) ^ 2 + ((1 - 83 / 96 * W) * r) ^ 2 = r ^ 2 - r ^ 2 * (W * (83 / 48 - (1369 / 1024 + 6889 / 9216) * W)) := by ring
  have a7 : 0 < r ^ 2 * (W * (83 / 48 - (1369 / 1024 + 6889 / 9216) * W)) := mul_pos (by positivity) (mul_pos w0 (by linarith))
  linarith

theorem sixGoalEveryStart_parts (m2 : 2 ≤ m) : (1 : ℝ) - 1 / m = 1 - 5 / 4 * (4 / 5 / m) ∧ ∀ r : ℝ, r / (8 * m) = 5 / 32 * (4 / 5 / m) * r := by
  have m0 : (m : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ m := by exact_mod_cast m2
                              linarith
  exact ⟨by field_simp, fun r => by field_simp; ring⟩

/-- A dive ends in a place of `SixGoalEveryStartGood`. -/
theorem sixGoalEveryStart_goodOf (H : Pair o q e f) (m2 : 2 ≤ m) (ji : j ≠ e ∧ j ≠ f) {u0 : ℝ} (h0 : |u0 - midX (q e) (q f)| ≤ 4 / 5 / m * radius (q e) (q f)) (h1 : |q j 0 - u0| ≤ radius (q e) (q f) / (8 * m))
    (h2 : (q j 0 - midX (q e) (q f)) ^ 2 + (q j 1 - q e 1) ^ 2 ≤ ((1 - 1 / m) * radius (q e) (q f)) ^ 2) : SixGoalEveryStartGood m q e f j := by
  obtain ⟨w0, w1⟩ := sixGoalEveryStart_w m2
  obtain ⟨e1, e2⟩ := sixGoalEveryStart_parts m2
  have hR := sixGoalEveryStart_pos H
  rw [e1] at h2
  rw [e2] at h1
  refine ⟨sixGoalEveryStart_strict H ji (by linarith) (by linarith) h2, ?_, ?_⟩
  · unfold SixGoalEveryStartStrip
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hR.le))
    linarith [sq_nonneg (q j 0 - midX (q e) (q f))]

namespace SixGoalEveryStartOne

variable (S : SixGoalEveryStartOne m o p e f k x y g)
include S

theorem flip : SixGoalEveryStartOne m o p e f g x y k := ⟨S.four.flip, S.cx.symm, S.cy.symm, S.xy, S.disc, S.ins, S.gg, S.gk, S.on⟩

theorem other : SixGoalEveryStartOne m o p e f k y x g := ⟨S.four.other, S.cy, S.cx, S.xy.symm, S.disc, S.ins, S.gk, S.gg, S.on⟩

theorem apart : SixGoalReturnsApart p e f := fun i j ie jf' je jf ij => by
  have a1 := S.cx.ne; have a2 := S.cy.ne; have a3 := S.xy
  rcases S.four.all i ie jf' with d | d | d | d <;> rcases S.four.all j je jf with d' | d' | d' | d' <;> rw [d, d']
  all_goals first
    | exact absurd (d.trans d'.symm) ij
    | exact a1.1 | exact a1.1.symm | exact a1.2.1 | exact a1.2.1.symm | exact a1.2.2 | exact a1.2.2.symm | exact a2.1 | exact a2.1.symm | exact a2.2.1 | exact a2.2.1.symm | exact a3 | exact a3.symm

theorem wide (m2 : 2 ≤ m) (je : j ≠ e) (jf : j ≠ f) : |p j 0 - midX (p e) (p f)| ≤ 2 * (4 / 5 / m) * radius (p e) (p f) := by
  have w := mul_pos (sixGoalEveryStart_w m2).1 (sixGoalEveryStart_pos S.four.pair)
  by_cases C : OnCirc (p e) (p f) (p j)
  · exact (S.on j je jf C).1.trans (by linarith)
  · exact (S.ins j ⟨⟨je, jf⟩, S.disc j je jf, C⟩).1.wide m2 S.four.pair

theorem xSees (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (on : OnCirc (p e) (p f) (p k) ∨ OnCirc (p e) (p f) (p g)) (hm : q x ≠ p x) : SeesOpaque p x e ∨ SeesOpaque p x f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  have F := S.four
  rw [R.at' x] at hm
  obtain ⟨h1, h2⟩ := sixGoalEveryStart_noBlind F R.ch R.inj R.sg S.cx S.cy (S.disc x F.xi.1 F.xi.2) na nb hm
  rcases on with C | C
  · obtain ⟨e1, l⟩ := h2 C
    exact (sixGoalEveryStart_offLevel F.pair m2 F.ki C (S.wide m2 F.ki.1 F.ki.2) (S.gg l)).ne e1
  · obtain ⟨e1, l⟩ := h1 C
    exact (sixGoalEveryStart_offLevel F.pair m2 F.gi C (S.wide m2 F.gi.1 F.gi.2) (S.gk l)).ne e1.symm

/-- **One step** of a robot that sees an end. -/
theorem step (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : q j ≠ p j) :
    (SixGoalCircleIrr q e f j ∧ |q j 0 - midX (q e) (q f)| ≤ 55 / 32 * (4 / 5 / m) * radius (q e) (q f)) ∨ SixGoalEveryStartGood m q e f j ∨
      (FiveQuietReason p j ∧ SixGoalReturnsLoose q e f j ∧ SixGoalEveryStartStrip m q e f j ∧ q e 1 - q j 1 ≤ (1 - 83 / 96 * (4 / 5 / m)) * radius (q e) (q f)) := by
  have H := R.old
  obtain ⟨w0, w1⟩ := sixGoalEveryStart_w m2
  have hR := sixGoalEveryStart_pos H
  have wR := mul_pos w0 hR
  obtain ⟨se, sf, M⟩ := (R.quiet hv je jf so).resolve_left hm
  have ap := S.apart
  have irr : OnCirc (p e) (p f) (q j) → SixGoalCircleIrr q e f j := fun C => by unfold SixGoalCircleIrr; rw [R.ee, R.ef]; exact ⟨C, M.rat C⟩
  by_cases C : OnCirc (p e) (p f) (p j)
  · have rat : FiveSingleBlindRat (p e) (p f) (p j) := by
      by_contra h
      exact hm (by rw [R.at' j]; exact sixGoalEveryStart_irrRest R.ch R.inj H R.sg hv je jf ⟨C, h⟩ so S.disc)
    have Uj := (S.on j je jf C).2 rat
    have vj : v ≠ j := fun h => hv.2.2 (h ▸ C)
    obtain ⟨u, lu, uj, su⟩ := sixGoalReturns_seesLoose R.inj H (le_of_eq C) hv vj
    have D := sixGoalEveryStart_diveTo (m := m) (col := col) (τ := τ) R.ch R.inj H R.sg je jf se sf C ⟨u, lu.1.1, lu.1.2, uj, su, lu.2.2⟩ (by rw [← R.at' j]; exact hm)
    rw [← R.at' j] at D
    rcases D with D | ⟨-, d1, d2, d3⟩
    · refine Or.inl ⟨irr D, ?_⟩
      have sh := M.short u (ap u j lu.1.1 lu.1.2 je jf uj)
      have Uu := (S.ins u lu).1
      unfold SixGoalEveryStartStrip at Uu
      rw [R.ee, R.ef]
      have : |p u 0 - p j 0| ≤ 37 / 32 * (4 / 5 / m) * radius (p e) (p f) + 4 / 5 / m * radius (p e) (p f) := by
        rw [abs_le] at Uu ⊢; rw [abs_lt] at Uj; constructor <;> linarith [Uu.1, Uu.2, Uj.1, Uj.2]
      rw [abs_lt] at sh Uj; rw [abs_le]
      constructor <;> linarith [sh.1, sh.2, Uj.1, Uj.2]
    · right; left
      rw [← R.ee, ← R.ef] at d1 d2 d3
      exact sixGoalEveryStart_goodOf R.new m2 ⟨je, jf⟩ d1.le d2 d3
  have lj : SixGoalReturnsLoose p e f j := ⟨⟨je, jf⟩, S.disc j je jf, C⟩
  obtain ⟨Sj, Dj⟩ := S.ins j lj
  obtain ⟨v', v1, v2⟩ : ∃ v', (v' ≠ e ∧ v' ≠ f) ∧ v' ≠ j := by
    by_cases h : k = j
    · exact ⟨x, S.four.xi, fun h' => S.four.kx (h.trans h'.symm)⟩
    · exact ⟨k, S.four.ki, h⟩
  have Sq := R.strip m2 lj so Sj (ap v' j v1.1 v1.2 je jf v2) (S.wide m2 v1.1 v1.2)
  have wide' : |q j 0 - midX (q e) (q f)| ≤ 55 / 32 * (4 / 5 / m) * radius (q e) (q f) := Sq.trans (by rw [R.ee, R.ef]; linarith)
  by_cases Re : FiveQuietReason p j
  swap
  · exact Or.inl ⟨((R.good lj so Re).resolve_left hm).1, wide'⟩
  by_cases C' : OnCirc (p e) (p f) (q j)
  · exact Or.inl ⟨irr C', wide'⟩
  right; right
  obtain ⟨k', l', ki, li, -, -, a1, a2, a3, a4⟩ := sixGoalReturns_reason H ap je jf Re
  have ls : ∀ u, u ≠ e → u ≠ f → p u 1 = p j 1 → SixGoalReturnsLoose p e f u := fun u ue uf h => by
    refine ⟨⟨ue, uf⟩, S.disc u ue uf, fun c => ?_⟩
    have := sixGoalEveryStart_deepNum w0 w1 hR (by linarith [H.low u ue uf]) (S.on u ue uf c).1 (D := p e 1 - p u 1) (by unfold OnCirc at c; linear_combination c)
    rw [h] at this; linarith
  have lk := ls k' ki.1 ki.2 a1
  have ll := ls l' li.1 li.2 a2
  have nk : k' ≠ j := fun h => by rw [h] at a3; exact lt_irrefl _ a3
  have nl : l' ≠ j := fun h => by rw [h] at a4; exact lt_irrefl _ a4
  have kl : k' ≠ l' := fun h => by rw [h] at a3; linarith
  have Dj' : p e 1 - p j 1 ≤ (1 - 5 / 4 * (4 / 5 / m)) * radius (p e) (p f) := by
    have key : ∀ u, SixGoalReturnsLoose p e f u → p u 1 = p j 1 → (u = k ∨ u = g) → p e 1 - p j 1 ≤ (1 - 5 / 4 * (4 / 5 / m)) * radius (p e) (p f) := fun u lu h hu => by
      rw [← h]
      rcases hu with d | d <;> rw [d] at lu ⊢
      exacts [(S.gk lu).deep, (S.gg lu).deep]
    obtain ⟨xk, xg⟩ := sixGoalEveryStart_exts S.four R.inj S.cx S.cy
    rcases S.four.all k' ki.1 ki.2 with d | d | d | d
    · exact key k' lk a1 (Or.inl d)
    · rcases S.four.all l' li.1 li.2 with d' | d' | d' | d'
      · exact key l' ll a2 (Or.inl d')
      · exact absurd (d.trans d'.symm) kl
      · rcases S.four.all j je jf with b | b | b | b
        · rw [b] at Re lj; exact absurd Re (xk lj.2.1).2
        · exact absurd (d.trans b.symm) nk
        · exact absurd (d'.trans b.symm) nl
        · rw [b] at Re lj; exact absurd Re (xg lj.2.1).2
      · exact key l' ll a2 (Or.inr d')
    · rcases S.four.all l' li.1 li.2 with d' | d' | d' | d'
      · exact key l' ll a2 (Or.inl d')
      · rcases S.four.all j je jf with b | b | b | b
        · rw [b] at Re lj; exact absurd Re (xk lj.2.1).2
        · exact absurd (d'.trans b.symm) nl
        · exact absurd (d.trans b.symm) nk
        · rw [b] at Re lj; exact absurd Re (xg lj.2.1).2
      · exact absurd (d.trans d'.symm) kl
      · exact key l' ll a2 (Or.inr d')
    · exact key k' lk a1 (Or.inr d)
  have K := (sixGoalEveryStart_sink (m := m) (col := col) (τ := τ) R.ch R.inj H R.sg je jf se sf C (by rw [← R.at' j]; exact hm)).1
  rw [← R.at' j] at K
  have K' := (K.resolve_left C').1
  have b1 := K' k' a3.ne
  have b2 := K' l' a4.ne'
  rw [abs_of_neg (by linarith)] at b1
  rw [abs_of_pos (by linarith)] at b2
  have Sk := abs_le.1 (S.ins k' lk).1
  have Sl := abs_le.1 (S.ins l' ll).1
  have Dq : p e 1 - q j 1 ≤ (1 - 83 / 96 * (4 / 5 / m)) * radius (p e) (p f) := by linarith [Sk.1, Sl.2]
  refine ⟨Re, ⟨⟨je, jf⟩, ?_, by rw [R.ee, R.ef]; exact C'⟩, Sq, by rw [R.ee, R.ef]; exact Dq⟩
  have Sq' := Sq
  unfold SixGoalEveryStartStrip at Sq'
  rw [R.ee, R.ef] at Sq' ⊢
  have := sixGoalEveryStart_sinkNum w0 w1 hR (by linarith [M.low]) Sq' Dq
  unfold InDisc; linarith

/-- **The next state**, for every choice. -/
theorem next (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) : SixGoalEveryStartAny m o q e f := by
  have F := S.four
  by_cases both : SixGoalReturnsLoose p e f k ∧ SixGoalReturnsLoose p e f g
  · exact SixGoalEveryStartTwo.next ⟨F, S.cx, S.cy, S.gk both.1, S.gg both.2⟩ R m2
  have on : OnCirc (p e) (p f) (p k) ∨ OnCirc (p e) (p f) (p g) := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact both ⟨⟨F.ki, S.disc k F.ki.1 F.ki.2, h1⟩, ⟨F.gi, S.disc g F.gi.1 F.gi.2, h2⟩⟩
  obtain ⟨xk, xg⟩ := sixGoalEveryStart_exts F R.inj S.cx S.cy
  have sees : ∀ j, j ≠ e → j ≠ f → q j ≠ p j → SeesOpaque p j e ∨ SeesOpaque p j f := fun j je jf hm => by
    rcases F.all j je jf with d | d | d | d
    · rw [d]; exact (xk (S.disc k F.ki.1 F.ki.2)).1
    · rw [d] at hm ⊢; exact S.xSees R m2 on hm
    · rw [d] at hm ⊢; exact S.other.xSees R m2 on hm
    · rw [d]; exact (xg (S.disc g F.gi.1 F.gi.2)).1
  have near : ∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (q j) := fun j je jf => by
    by_cases hm : q j = p j
    · exact Or.inl hm
    · exact R.quietNear hv je jf (sees j je jf hm)
  have out : ∀ j, j ≠ e → j ≠ f → q j = p j ∨ _ := fun j je jf => or_iff_not_imp_left.2 fun hm => S.step R m2 hv je jf (sees j je jf hm) hm
  have wR := mul_pos (sixGoalEveryStart_w m2).1 (sixGoalEveryStart_pos R.new)
  have nx := near x F.xi.1 F.xi.2
  have ny := near y F.yi.1 F.yi.2
  refine ⟨k, x, y, g, Or.inl ⟨F.at' R.new, S.cx.next (near k F.ki.1 F.ki.2) nx (near g F.gi.1 F.gi.2), S.cy.next (near k F.ki.1 F.ki.2) ny (near g F.gi.1 F.gi.2), ?_, fun j je jf => ?_, fun j lj => ?_, fun lj => ?_, fun lj => ?_, fun j je jf C => ?_⟩⟩
  · rcases lt_or_gt_of_ne S.xy with h | h
    · have := sixGoalInside_order (q := q) (o := 1) (Or.inl rfl) nx ny (by linarith)
      intro h'; rw [h'] at this; exact lt_irrefl _ this
    · have := sixGoalInside_order (q := q) (o := 1) (Or.inl rfl) ny nx (by linarith)
      intro h'; rw [h'] at this; exact lt_irrefl _ this
  · rcases out j je jf with h | h | h | h
    exacts [by rw [R.ee, R.ef, h]; exact S.disc j je jf, le_of_eq h.1.1, h.loose.2.1, h.2.1.2.1]
  · rcases out j lj.1.1 lj.1.2 with h | h | h | h
    · have := S.ins j (sixGoalEveryStart_looseAt lj R.ee.symm R.ef.symm h.symm)
      exact ⟨this.1.at R.ee R.ef h, by rw [R.ee, R.ef, h]; exact this.2⟩
    · exact absurd h.1.1 lj.2.2
    · exact ⟨h.strip, h.deep.trans (by linarith)⟩
    · exact h.2.2
  · rcases out k F.ki.1 F.ki.2 with h | h | h | h
    exacts [(S.gk (sixGoalEveryStart_looseAt lj R.ee.symm R.ef.symm h.symm)).at R.ee R.ef h, absurd h.1.1 lj.2.2, h, absurd h.1 (xk (S.disc k F.ki.1 F.ki.2)).2]
  · rcases out g F.gi.1 F.gi.2 with h | h | h | h
    exacts [(S.gg (sixGoalEveryStart_looseAt lj R.ee.symm R.ef.symm h.symm)).at R.ee R.ef h, absurd h.1.1 lj.2.2, h, absurd h.1 (xg (S.disc g F.gi.1 F.gi.2)).2]
  · rcases out j je jf with h | h | h | h
    · rw [R.ee, R.ef, h] at C ⊢; exact S.on j je jf C
    · exact ⟨h.2, fun h' => absurd h' h.1.2⟩
    · exact absurd C h.loose.2.2
    · exact absurd C h.2.1.2.2

end SixGoalEveryStartOne

/-- Four robots in four columns by name, in the order of the columns. -/
theorem sixGoalEveryStart_sorted (four : (fiveQuietInner e f).card = 4) (H : Pair o p e f) (A : SixGoalReturnsApart p e f) :
    ∃ k x y g, SixGoalEveryStartFour o p e f k x y g ∧ SixGoalEveryStartCol p k x g ∧ SixGoalEveryStartCol p k y g := by
  have ne : (fiveQuietInner e f).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨g, gm, gM⟩ := Finset.exists_max_image (fiveQuietInner e f) (fun j => p j 0) ne
  obtain ⟨k, km, kM⟩ := Finset.exists_min_image (fiveQuietInner e f) (fun j => p j 0) ne
  have kg : k ≠ g := fun h => by
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (by omega : 1 < (fiveQuietInner e f).card)
    have a1 := gM a ha; have a2 := kM a ha; have b1 := gM b hb; have b2 := kM b hb
    rw [h] at a2 b2
    exact A a b (fiveQuiet_inner.1 ha).1 (fiveQuiet_inner.1 ha).2 (fiveQuiet_inner.1 hb).1 (fiveQuiet_inner.1 hb).2 ab (by linarith)
  have c2 : (((fiveQuietInner e f).erase g).erase k).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨kg, km⟩), Finset.card_erase_of_mem gm, four]
  obtain ⟨x, y, xy, E⟩ := Finset.card_eq_two.1 c2
  have mem : ∀ j, j = x ∨ j = y ↔ j ≠ k ∧ j ≠ g ∧ j ∈ fiveQuietInner e f := fun j => by
    have : j ∈ ((fiveQuietInner e f).erase g).erase k ↔ j ∈ ({x, y} : Finset (Fin n)) := by rw [E]
    simpa using this.symm
  obtain ⟨x1, x2, x3⟩ := (mem x).1 (Or.inl rfl)
  obtain ⟨y1, y2, y3⟩ := (mem y).1 (Or.inr rfl)
  have ki := fiveQuiet_inner.1 km; have gi := fiveQuiet_inner.1 gm; have xi := fiveQuiet_inner.1 x3; have yi := fiveQuiet_inner.1 y3
  have col : ∀ z, z ∈ fiveQuietInner e f → z ≠ k → z ≠ g → SixGoalEveryStartCol p k z g := fun z hz zk zg => by
    have zi := fiveQuiet_inner.1 hz
    have a1 := lt_of_le_of_ne (gM z hz) (A z g zi.1 zi.2 gi.1 gi.2 zg)
    have a2 := lt_of_le_of_ne (kM z hz) (A k z ki.1 ki.2 zi.1 zi.2 zk.symm)
    exact sixGoalEveryStart_colOf (o := 1) (Or.inl rfl) (by linarith) (by linarith)
  refine ⟨k, x, y, g, ⟨H, ki, xi, yi, gi, fun j je jf => ?_, x1.symm, y1.symm, kg, xy, x2, y2⟩, col x x3 x1 x2, col y y3 y1 y2⟩
  by_cases h1 : j = k
  · exact Or.inl h1
  by_cases h2 : j = g
  · exact Or.inr (Or.inr (Or.inr h2))
  rcases (mem j).2 ⟨h1, h2, fiveQuiet_inner.2 ⟨je, jf⟩⟩ with h | h
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]

/-- **The round after a round with all four on the circle**, for every choice: all four are on the circle again, or it is the first state. -/
theorem sixGoalEveryStart_begin (four : (fiveQuietInner e f).card = 4) (R : SixGoalEveryStartRound χ col τ s o p q e f) (on : ∀ l, l ≠ e → l ≠ f → OnCirc (p e) (p f) (p l)) (hq : Function.Injective q) :
    (∀ l, l ≠ e → l ≠ f → OnCirc (q e) (q f) (q l)) ∨ (2 ≤ m ∧ SixGoalEveryStartAny m o q e f) := by
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  push Not at h1
  obtain ⟨j, je, jf, off⟩ := h1
  rw [R.ee, R.ef, R.at' j] at off
  obtain ⟨m2, near, all⟩ := sixGoalEveryStart_first (m := m) (col := col) (τ := τ) R.ch R.inj R.old R.sg on je jf off
  refine h2 ⟨m2, ?_⟩
  have H := R.old
  have low := H.low
  have wR := mul_pos (sixGoalEveryStart_w m2).1 (sixGoalEveryStart_pos R.new)
  simp only [← R.at'] at all
  have ap : ∀ a b, a ≠ e → a ≠ f → b ≠ e → b ≠ f → a ≠ b → p a 0 ≠ p b 0 := fun a b ae af be bf ab h =>
    ab (R.inj (sixGoalUnseen_column (on a ae af) (on b be bf) (low a ae af) (low b be bf) h))
  have ap' : ∀ a b, a ≠ e → a ≠ f → b ≠ e → b ≠ f → a ≠ b → OnCirc (p e) (p f) (q a) → OnCirc (p e) (p f) (q b) → q a 0 ≠ q b 0 := fun a b ae af be bf ab c1 c2 h =>
    ab (hq (sixGoalUnseen_column c1 c2 (by rw [← R.ee]; exact R.new.low a ae af) (by rw [← R.ee]; exact R.new.low b be bf) h))
  have long : ∀ a b, a ≠ e → a ≠ f → b ≠ e → b ≠ f → OnCirc (p e) (p f) (q a) → q a 1 ≤ p b 1 → (q a 0 - midX (p e) (p f)) ^ 2 ≤ (p b 0 - midX (p e) (p f)) ^ 2 := fun a b ae af be bf c h => by
    have c2 := on b be bf
    unfold OnCirc at c c2
    have l1 := low b be bf
    nlinarith
  have mix : ∀ a b, a ≠ e → a ≠ f → b ≠ e → b ≠ f → a ≠ b → ¬ OnCirc (p e) (p f) (q a) → OnCirc (p e) (p f) (q b) → q a 0 ≠ q b 0 := fun a b ae af be bf ab c1 c2 h => by
    rcases all a ae af with d | ⟨d, -⟩ | ⟨-, -, d1, -, d2⟩
    · exact c1 (by rw [d]; exact on a ae af)
    · exact c1 d
    · rcases all b be bf with d | ⟨-, d⟩ | ⟨d, -⟩
      · have := d2 b (ap b a be bf ae af ab.symm)
        rw [h, d] at this
        linarith [abs_nonneg (p b 0 - p a 0)]
      · have := long b a be bf ae af c2 (d a ae af)
        rw [h] at d1; linarith
      · exact d c2
  have A : SixGoalReturnsApart q e f := fun a b ae af be bf ab => by
    by_cases c1 : OnCirc (p e) (p f) (q a) <;> by_cases c2 : OnCirc (p e) (p f) (q b)
    · exact ap' a b ae af be bf ab c1 c2
    · exact (mix b a be bf ae af ab.symm c2 c1).symm
    · exact mix a b ae af be bf ab c1 c2
    · have n1 : SixGoalInsideNear p a (q a) := by
        rcases all a ae af with d | ⟨d, -⟩ | ⟨-, -, -, -, d⟩
        exacts [Or.inl d, absurd d c1, Or.inr d]
      have n2 : SixGoalInsideNear p b (q b) := by
        rcases all b be bf with d | ⟨d, -⟩ | ⟨-, -, -, -, d⟩
        exacts [Or.inl d, absurd d c2, Or.inr d]
      intro h
      rcases lt_or_gt_of_ne (ap a b ae af be bf ab) with h' | h'
      · have := sixGoalInside_order (q := q) (o := 1) (Or.inl rfl) n1 n2 (by linarith)
        rw [h] at this; exact lt_irrefl _ this
      · have := sixGoalInside_order (q := q) (o := 1) (Or.inl rfl) n2 n1 (by linarith)
        rw [h] at this; exact lt_irrefl _ this
  have good : ∀ a, SixGoalReturnsLoose q e f a → SixGoalEveryStartGood m q e f a := fun a la => by
    have la' := la.2.2
    rw [R.ee, R.ef] at la'
    rcases all a la.1.1 la.1.2 with d | ⟨d, -⟩ | ⟨-, d1, -, d2, -⟩
    · exact absurd (by rw [d]; exact on a la.1.1 la.1.2) la'
    · exact absurd d la'
    · have := near a la.1.1 la.1.2
      rw [← R.ee, ← R.ef] at d1 d2 this
      exact sixGoalEveryStart_goodOf R.new m2 la.1 this.le d2 d1
  obtain ⟨k, x, y, g, F, cx, cy⟩ := sixGoalEveryStart_sorted four R.new A
  refine ⟨k, x, y, g, Or.inl ⟨F, cx, cy, A x y F.xi.1 F.xi.2 F.yi.1 F.yi.2 F.xy, fun l le lf => ?_, fun l ll => ⟨(good l ll).strip, (good l ll).deep.trans (by linarith)⟩, good k, good g, fun l le lf C => ?_⟩⟩
  · rw [R.ee, R.ef, R.at' l]
    exact sixGoalReturns_noExit R.ch R.inj H R.sg le lf (le_of_eq (on l le lf)) fun v h => h.2.2 (on v h.1.1 h.1.2)
  · have : |q l 0 - midX (q e) (q f)| < 4 / 5 / m * radius (q e) (q f) := by
      rw [R.ee, R.ef] at C ⊢
      rcases all l le lf with d | ⟨-, d⟩ | ⟨d, -⟩
      · rw [d]; exact near l le lf
      · exact (sq_le_sq.1 (long l l le lf le lf C (d l le lf))).trans_lt (near l le lf)
      · exact absurd C d
    exact ⟨by linarith, fun _ => this⟩

/-- **One round from a state**, for every choice: the next round is in a state, and nobody comes in. -/
theorem SixGoalEveryStartAny.round (S : SixGoalEveryStartAny m o p e f) (R : SixGoalEveryStartRound χ col τ s o p q e f) (m2 : 2 ≤ m) (hv : SixGoalReturnsLoose p e f v) :
    SixGoalEveryStartAny m o q e f ∧ ∀ z, z ≠ e → z ≠ f → ¬ InDisc (p e) (p f) (p z) → ¬ InDisc (q e) (q f) (q z) := by
  obtain ⟨k, x, y, g, S | S | S | S⟩ := S
  · exact ⟨S.next R m2 hv, fun z ze zf out => absurd (S.disc z ze zf) out⟩
  · refine ⟨S.next R m2, fun z ze zf out => ?_⟩
    rcases S.four.all z ze zf with d | d | d | d <;> rw [d] at out ⊢
    exacts [absurd S.gk.loose.2.1 out, S.noIn R m2 out, S.other.noIn R m2 out, absurd S.gg.loose.2.1 out]
  · refine ⟨S.next R m2 hv, fun z ze zf out => ?_⟩
    rcases S.four.all z ze zf with d | d | d | d <;> rw [d] at out ⊢
    exacts [absurd (le_of_eq S.ik.1) out, S.noIn R m2 out, S.other.noIn R m2 out, absurd S.dg out]
  · exact ⟨S.next R m2 hv, fun z ze zf out => absurd (S.disc z ze zf) out⟩

end Start

section Run

variable {n m : ℕ} {c : ℕ → Config n} {col : Fin n → Fin m} {χ : Choice} {σ : ℕ → Set (Fin n)} {a b j z : Fin n} {t u v T : ℕ}

/-- **No way in before somebody is outside with nobody strictly inside**, for every choice: from a round with all four on the circle, as long as no round before `t` has nobody strictly inside and somebody outside. -/
theorem sixGoalEveryStart_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (on : ∀ l, l ≠ a → l ≠ b → OnCirc (c u a) (c u b) (c u l)) (hj : j ∈ fiveQuietInner a b) (ut : u ≤ t) (tT : t ≤ T)
    (ok : ∀ r, u ≤ r → r < t → (∃ v, SixGoalReturnsLoose (c r) a b v) ∨ ∀ l, l ≠ a → l ≠ b → InDisc (c r a) (c r b) (c r l)) :
    ((∀ l, l ≠ a → l ≠ b → OnCirc (c t a) (c t b) (c t l)) ∨ (2 ≤ m ∧ SixGoalEveryStartAny m (-1) (c t) a b)) ∧ (sixGoalComeBackIns c a b j u t).card = 0 := by
  obtain ⟨pr, still⟩ := sixGoalComeBack_window hχ hr H rest
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  induction t, ut using Nat.le_induction with
  | base => exact ⟨Or.inl on, by simp [sixGoalComeBackIns]⟩
  | succ t ut ih =>
    obtain ⟨S, h0⟩ := ih (by omega) fun r a1 a2 => ok r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step t
    obtain ⟨ee, ef⟩ := still t ut (by omega)
    have R : SixGoalEveryStartRound χ col (σ t) s (-1) (c t) (c (t + 1)) a b := ⟨hχ, hr.inj t, hs, es, pr t ut (by omega), pr (t + 1) (by omega) tT, ee, ef⟩
    have add := sixGoalEveryStart_insAdd c a b j u t (t + 1)
    have none : (∀ l, l ≠ a → l ≠ b → OnCirc (c t a) (c t b) (c t l)) → ((∀ l, l ≠ a → l ≠ b → OnCirc (c (t + 1) a) (c (t + 1) b) (c (t + 1) l)) ∨ (2 ≤ m ∧ SixGoalEveryStartAny m (-1) (c (t + 1)) a b)) ∧
        (sixGoalComeBackIns c a b j u (t + 1)).card = 0 := fun on => by
      refine ⟨sixGoalEveryStart_begin four R on (hr.inj (t + 1)), ?_⟩
      have := sixGoalEveryStart_insNone (c := c) (e := a) (f := b) (j := j) (t := t) fun h => absurd (le_of_eq (on j ja jb)) h
      omega
    rcases S with on | ⟨m2, S⟩
    · exact none on
    by_cases hv : ∃ v, SixGoalReturnsLoose (c t) a b v
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨h1, h2⟩ := S.round R m2 hv
      have := sixGoalEveryStart_insNone (c := c) (e := a) (f := b) (j := j) (t := t) (h2 j ja jb)
      exact ⟨Or.inr ⟨m2, h1⟩, by omega⟩
    · have D := (ok t ut (by omega)).resolve_left hv
      exact none fun l la lb => by
        by_contra C
        exact hv ⟨l, ⟨la, lb⟩, D l la lb, C⟩

/-- **At most one way in for each robot, from every start with all four on the circle**, for every choice and all colours: six robots or more with four between the ends, which rest from `u` to `T`. -/
theorem sixGoalEveryStart_circleIns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (on : ∀ l, l ≠ a → l ≠ b → OnCirc (c u a) (c u b) (c u l)) (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 1 := by
  rcases Nat.lt_or_ge T u with h | uT
  · have : sixGoalComeBackIns c a b j u T = ∅ := by unfold sixGoalComeBackIns; rw [Finset.Ico_eq_empty (by omega)]; rfl
    rw [this]; simp
  by_cases hb : ∃ r, u ≤ r ∧ r < T ∧ ¬ ((∃ v, SixGoalReturnsLoose (c r) a b v) ∨ ∀ l, l ≠ a → l ≠ b → InDisc (c r a) (c r b) (c r l))
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hb
    have hmin := fun r (h : r < Nat.find hb) => Nat.find_min hb h
    generalize Nat.find hb = x at *
    obtain ⟨n1, n2⟩ := not_or.1 h3
    push Not at n2
    obtain ⟨z, za, zb, oz⟩ := n2
    have C := (sixGoalEveryStart_calm (T := T) (t := x) hχ hr four H rest on hj h1 h2.le fun r a1 a2 => by
      by_contra h
      exact hmin r a2 ⟨a1, by omega, h⟩).2
    obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
    have rx := rest x h1 h2.le
    have one := sixGoalAnyStart_oneIn (T := T) hχ hr four (pr x h1 h2.le) (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans rx.1.symm, (rest r (by omega) a2).2.trans rx.2.symm⟩) (fun v hv => n1 ⟨v, hv⟩) ⟨z, ⟨za, zb⟩, oz⟩ hj
    have add := sixGoalEveryStart_insAdd c a b j u x T
    omega
  · push Not at hb
    have := (sixGoalEveryStart_calm (T := T) (t := T) hχ hr four H rest on hj uT le_rfl fun r a1 a2 => by
      by_contra h
      obtain ⟨n1, n2⟩ := not_or.1 h
      exact n2 ((hb r a1 a2).resolve_left n1)).2
    omega

/-- **At most five ways in for each robot, from any start**, for every choice and all colours: six robots or more with four between the ends, which rest from `u` to `T`.  Nothing is asked of the places of the four robots, of the colours, or of the
run after the start, except that the ends rest. -/
theorem sixGoalEveryStart_ins (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hj : j ∈ fiveQuietInner a b) : (sixGoalComeBackIns c a b j u T).card ≤ 5 := by
  by_cases hb : ∃ r, u ≤ r ∧ r < T ∧ ∀ v, ¬ SixGoalReturnsLoose (c r) a b v
  swap
  · push Not at hb
    exact (sixGoalEveryStart_insideIns hχ hr four H rest hb hj).trans (by omega)
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hb
  have hmin := fun r (h : r < Nat.find hb) => Nat.find_min hb h
  generalize Nat.find hb = x at *
  have first := sixGoalEveryStart_insideIns (T := x) hχ hr four H (fun r a1 a2 => rest r a1 (by omega)) (fun r a1 a2 => by
    by_contra h
    push Not at h
    exact hmin r a2 ⟨a1, by omega, h⟩) hj
  have add := sixGoalEveryStart_insAdd c a b j u x T
  obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
  have rx := rest x h1 h2.le
  have rest' : ∀ r, x ≤ r → r ≤ T → c r a = c x a ∧ c r b = c x b := fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans rx.1.symm, (rest r (by omega) a2).2.trans rx.2.symm⟩
  suffices (sixGoalComeBackIns c a b j x T).card ≤ 1 by omega
  by_cases D : ∀ l, l ≠ a → l ≠ b → InDisc (c x a) (c x b) (c x l)
  · exact sixGoalEveryStart_circleIns hχ hr four (pr x h1 h2.le) rest' (fun l la lb => by
      by_contra C
      exact h3 l ⟨⟨la, lb⟩, D l la lb, C⟩) hj
  · push Not at D
    obtain ⟨z, za, zb, oz⟩ := D
    exact sixGoalAnyStart_oneIn hχ hr four (pr x h1 h2.le) rest' h3 ⟨z, ⟨za, zb⟩, oz⟩ hj

/-- **At most ninety-six rounds in which one robot moves while it is outside the disc, from any start**, for every choice and all colours. -/
theorem sixGoalEveryStart_outMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hj : j ∈ fiveQuietInner a b) (uT : u ≤ T) : (sixGoalComeBackOut c a b j u T).card ≤ 96 := by
  have h1 := sixGoalComeBack_outByIns hχ hr four H rest hj uT
  have h2 := sixGoalEveryStart_ins hχ hr four H rest hj
  omega

end Run

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
