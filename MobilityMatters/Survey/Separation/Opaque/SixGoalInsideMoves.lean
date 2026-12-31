module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, epochs without `Goal3` while the ends rest

Hub task #7658 (continues #7652, `Opaque/SixGoalEveryStart.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23).

**PARTIAL.  While the ends rest, from every start, for every choice and all colours: the number of epochs in a row without `Goal3` is at most 384 plus the number of moves of the four robots that start in the disc; and at most 384 epochs begin
with three or four robots outside the disc; at most 14314 epochs without `Goal3` begin with two or more robots outside; and at most 14314 rounds that start with exactly two robots outside have a move of a robot between the ends.**  The moves
in the disc with at most ONE robot outside are NOT bounded here, except the blind ones with nobody outside, so the first statement is an account and no bound on the epochs.  A second account needs only the ODD moves: **the number of epochs in a row without `Goal3` is at most 73618 plus
145 times the number of those epochs that contain an odd move.**  This is no bound on the epochs either, since the epochs with an odd move are not bounded.
**With NOBODY outside the odd moves are bounded: before `Goal3` at most 38973609 rounds start with nobody outside and have a move of a robot that sees neither end.**  So only the odd moves with exactly ONE robot outside are left: **the number of
epochs in a row without `Goal3` is at most 5651246923 plus 145 times the number of those epochs that contain an odd move in a round that starts with exactly one robot outside.**  This is again an account.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Between the ends": every robot but the ends `a`, `b`.  "The disc" is the closed disc over the ends.  "Loose": strictly inside it.  `Goal3`: all robots are on one full semicircle,
or there are two colours and it is the end phase.  "Window" from `u` to `T`: `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `u` (the ends are level, all others strictly lower and between their columns), and
the ends rest from `u` to `T`.  "Odd move", in a round that starts with at most one robot outside: a robot of the disc moves and sees neither end; or it is on the circle, one robot is outside,
and all that it sees between the ends is on the circle.  "Epochs window": Window from `t 0` to `t N`, and the rounds from `t i` to before `t (i + 1)` are an epoch for every `i < N`.

## Status

| source | Lean name | status |
|---|---|---|
| **epochs without `Goal3` are at most 384 plus the moves that start in the disc** | `sixGoalInsideMoves_epochs` | PROVED, hypotheses: Epochs window; no `Goal3` in the rounds from `t 0` to before `t N` |
| **at most 384 epochs begin with three or four robots outside** | `sixGoalInsideMoves_manyOut` | PROVED, hypotheses: Epochs window |
| **at most 14314 epochs without `Goal3` begin with two or more robots outside** | `sixGoalInsideMoves_twoOut` | PROVED, hypotheses: Epochs window |
| **epochs without `Goal3` are at most 73618 plus 145 times the epochs with an odd move** | `sixGoalInsideMoves_oddAccount` | PROVED, an account and no bound; hypotheses: Epochs window; no `Goal3` in the rounds from `t 0` to before `t N` |
| **at most 38973609 rounds start with nobody outside and have a blind move (a move of a robot that sees neither end)** | `sixGoalInsideMovesBlindRounds`, `sixGoalInsideMoves_blindRounds` | DEFINED, PROVED, hypotheses: Window, `u ≤ T`, no `Goal3` in the rounds from `u` to before `T` |
| **epochs without `Goal3` are at most 5651246923 plus 145 times the epochs with an odd move while exactly one robot is outside** | `sixGoalInsideMoves_oneAccount` | PROVED, an account and no bound; hypotheses: Epochs window; no `Goal3` in the rounds from `t 0` to before `t N` |
| the potential for the blind moves is at most 95289, never goes up with nobody outside, and goes down in a round with a blind move | `sixGoalInsideMovesTurns`, `sixGoalInsideMoves_turnsLe`, `sixGoalInsideMoves_turnsStep` | DEFINED, PROVED, hypotheses: four robots between the ends; for `_turnsStep` `SixGoalEveryStartRound` (`Chooser χ`, one round, distinct positions, the ends level and at rest), distinct positions after it, all four in the disc before and after it, somebody strictly inside before it |
| a blind move in one round: the view, the landing place, short or along the circle over the ends of the view | `SixGoalInsideMovesBlind`, `sixGoalInsideMoves_blind`, `sixGoalInsideMoves_view`, `sixGoalInsideMoves_viewAll` | DEFINED, PROVED, hypotheses: `Chooser χ`, distinct positions, the frames have the signs `1`, `-1`; for `_blind` also a `Pair`, at most four robots between the ends, the robot is in the disc, sees neither end, moves and lands lower than the ends; for `_view`, `_viewAll` the robot is not outermost, sees somebody on its left, on its right and above it, and moves |
| a long blind move lands strictly inside the disc | `sixGoalInsideMoves_strict`, `SixGoalInsideMovesLong.inside` | PROVED, hypotheses: for `_strict` the places as in the statement; for `.inside` `SixGoalInsideMovesLong`, a `Pair`, four robots between the ends, the robot is in the disc |
| after a long blind move with nobody outside every robot sees an end | `SixGoalInsideMovesLong`, `SixGoalInsideMovesDead`, `SixGoalInsideMovesClean.long`, `.longSeen`, `.longHidden`, `sixGoalInsideMoves_cross` | DEFINED, PROVED, hypotheses: `SixGoalInsideMovesClean` (one round with the ends at rest, distinct positions, four robots between the ends, all in the disc before and after it, somebody strictly inside, nobody leaves a rational place of the circle) and `SixGoalInsideMovesLong`; for `_cross` the places as in the statement |
| this state lasts until a robot leaves a rational place of the circle | `SixGoalInsideMovesClean.dead`, `.noBlind`, `.flankMoved` | PROVED, hypotheses: `SixGoalInsideMovesClean`, `SixGoalInsideMovesDead` before the round, and as in the statements |
| while all steps are short and the order of the columns stays, the lines go down in a round with a blind move and never go up | `sixGoalInsideMovesLine`, `sixGoalInsideMovesLines`, `sixGoalInsideMovesOrder`, `SixGoalInsideMovesClean.line`, `.lines`, `.markLt`, `.high` | DEFINED, PROVED, hypotheses: `SixGoalInsideMovesClean`, short steps, the same order of the columns after the round, and as in the statements |
| odd moves, the rounds with one | `SixGoalInsideMovesOdd`, `sixGoalInsideMovesOddRounds` | DEFINED |
| the potential with at most one robot outside is at most 144 and goes down in every calm round with a move | `sixGoalInsideMovesLight`, `sixGoalInsideMovesFlanked`, `sixGoalInsideMovesSum`, `SixGoalInsideMovesCalm`, `sixGoalInsideMoves_sumLe`, `SixGoalInsideMovesCalm.sum` | DEFINED, PROVED, hypotheses: four robots between the ends; for `.sum` also `SixGoalInsideMovesCalm` (one round, distinct positions, `Pair (-1)`, the ends rest, at most one outside, nobody leaves the disc, every move is of the kind `SixGoalInsideMovesQuiet`) and a move |
| a round without an odd move is calm | `sixGoalInsideMoves_calm` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair (-1)`, the ends rest in the round, no `Goal3` before it, at most one robot outside, no odd move, no move outside, no way out |
| an epoch without an odd move lowers the potential | `sixGoalInsideMoves_epochDrop` | PROVED, hypotheses: Window, the rounds from `u` to before `T` are an epoch without `Goal3`, at most one robot outside in the round `u`, in no round of it an odd move, a move outside or a way out |
| if nobody gets lighter, fewer robots are flanked | `SixGoalInsideMovesCalm.flanked`, `.light_move`, `.light_rest` | PROVED, hypotheses: `SixGoalInsideMovesCalm`, and as in the statements |
| **at most 14314 rounds start with exactly two robots outside and have a move of a robot between the ends, or have a move outside or a way out** | `sixGoalInsideMovesTwoRounds`, `sixGoalInsideMovesEvents`, `sixGoalInsideMoves_twoRounds` | DEFINED, PROVED, hypotheses: Window, `u ≤ T` |
| at most 408 rounds with a move outside or a way out | `sixGoalInsideMoves_events`, `sixGoalInsideMoves_leaves` | PROVED, hypotheses: Window, `u ≤ T`; for `_leaves` only `u ≤ T` |
| the potential with exactly two robots outside is at most 34 and goes down in every round with a move | `sixGoalInsideMovesPot`, `SixGoalInsideMovesStep.pot`, `sixGoalInsideMoves_potStep`, `sixGoalInsideMoves_potLe` | DEFINED, PROVED, hypotheses: for `_potLe` distinct positions, four robots between the ends, `Pair (-1)`; for `_potStep` `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` before and after the round, the ends rest, nobody outside moves, nobody leaves the disc; for `.pot` `SixGoalInsideMovesStep` and a move |
| the kinds of moves of a robot of the disc with exactly two robots outside | `SixGoalInsideMovesQuiet`, `SixGoalInsideMovesFull`, `SixGoalInsideMovesTwo.kind` | DEFINED, PROVED, hypotheses: `Chooser χ`, `SixGoalInsideMovesTwo` (distinct positions, `Pair (-1)`, the four robots by name), the frames have the signs `1`, `-1` |
| once the four robots are not on one line, they never are again, with two outside | `SixGoalInsideMovesStep.row`, `SixGoalInsideMovesStep.full` | PROVED, hypotheses: `SixGoalInsideMovesStep` (one round, the two outside and the ends rest, the other two stay in the disc); for `.full` a move with a full view along the circle |
| an epoch that starts with three robots outside has a move of a robot that is outside | `sixGoalInsideMoves_three` | PROVED, hypotheses: Window with at most four robots between the ends, the rounds from `u` to before `T` are an epoch, three different robots between the ends are outside in the round `u` |
| the moves outside of all four robots: at most 384 = 4 · 96 | `sixGoalInsideMoves_outAll` | PROVED, hypotheses: Window, `u ≤ T` |
| an epoch that does not start in `Goal3` has a move, for every number of robots | `sixGoalInsideMoves_busy` | PROVED, hypotheses: `Chooser χ`, `Run`, two different robots, the epoch, no `Goal3` in its first round |
| an end that sees nobody outside is on one line with any two of three robots outside | `sixGoalInsideMoves_line` | PROVED, hypotheses: distinct positions, `Pair (-1)`, at most four robots between the ends, three different ones outside, the end sees nobody outside |
| the moves of one robot are those that start in the disc and those that start outside | `sixGoalInsideMovesIn`, `sixGoalInsideMoves_split` | DEFINED, PROVED, no hypotheses |
| a round in each epoch: at most as many epochs as rounds; the robots outside | `sixGoalInsideMoves_count`, `sixGoalInsideMovesOutside` | PROVED, hypotheses: the times `t i` do not go down, a round of `S` in each epoch of `A`; DEFINED |
| (1) a bound on the moves of each robot in the disc while the ends rest | no name | NOT STATED, OPEN with one, three or four robots outside, and with nobody outside for the moves of robots that see an end; with exactly two it is in `sixGoalInsideMoves_twoRounds`, for blind moves with nobody outside in `sixGoalInsideMoves_blindRounds` |
| (2) `Goal3` or a move of an end within a bounded number of epochs | no name | NOT STATED, OPEN; by `sixGoalInsideMoves_oneAccount` a bound on the epochs with an odd move while exactly one robot is outside is enough |
| (3) a bound on the rounds in which the ends move; `FiveCircleFlagGoal χ 6 K` | no name | OPEN for every `K` |

`FiveCircleFlagGoal χ 6 K` has `K` before the number `m` of colours; so a bound that depends on `m` would not give it.

## The mirrored case

All is stated for `Pair (-1)`, the end `a` on the left.  A `Pair 1` with the ends `a`, `b` is a `Pair (-1)` with the ends `b`, `a` (`Pair.swap`), and the disc is the same.

## The argument

*An epoch has a move.*  If nobody moves in an epoch, every robot rests when it is active, so the state is `Done` (`waiting_step5`), and then it is `Goal3` (`fiveFourAfter_last`).  The ends rest, so a robot between them moves, from the disc or
from outside; there are at most 96 moves outside for each robot (`sixGoalEveryStart_outMoves`).

*Three robots outside.*  An end that is active and rests sees nobody outside (`fiveQuiet_end_sees`).  So the first robot on its way to each of the three is in the disc, and this is the fourth robot.  Thus the three are on one line with this
end.  If the three do not move in the epoch, this holds for both ends, and two of the three would be on the line of the ends, which is above them.

*Two robots outside, `d` and `d'`, two in the disc, `x` and `y`.*  Each of `x`, `y` sees an end (only the other one could hide one from it), so a move of `x` is of one of two kinds.  *Quiet*: `x` sees somebody off the circle.  From strictly
inside it goes down, to an irrational place of the circle or by a sink; a sink leaves the column of a lower robot, or the level of `d` or `d'`.  From the circle it starts at a rational place, or on a line through an end and one of `d`, `d'`;
then it goes up along the circle, and each such line meets the lower half of the circle in one place only.  So the weight of `x` goes down.  *Full view*: then `y` is between `x` and `d` and between `x` and `d'`, so all four are on one line.
A quiet move of a robot that sees two robots of this line does not end on it; so once the four are not on one line they never are again, and a move along the circle with a full view ends the line.  The line is worth 12, the most that a weight
can rise is 11.  There are at most 408 rounds with a move outside or a way out, and the potential is at most 34: `34 · 409 + 408 = 14314`.

*At most one robot outside.*  Without odd moves every move of a robot of the disc is quiet: before `Goal3` with nobody outside somebody is strictly inside, and a robot of the circle sees such a one.  The light weight is `7` at a rational place,
`3` and the others in the column strictly inside, and at most `2` at an irrational place of the circle.  It never goes up, and it goes down unless the robot sinks because of a lower robot of its column that moves too, or because it is flanked.
If no weight goes down, the lowest robot that moves is flanked; the outermost robots of its level rest, and with four robots nobody else can be flanked after the round who was not before.  So five times the weights plus the number of flanked
robots goes down, and it is at most `144`.  There are at most 408 epochs with a move outside or a way out and 14314 that begin with two or more robots outside: `144 + 145 · 408 + 14314 = 73618`.

*Nobody outside, a robot `x` moves that sees neither end* (a blind move).  Its view ends in two level robots `k`, `r`, higher than `x`; the two robots that hide the ends are strictly inside.  With four robots there is a side of `x` with only one
robot `g` (if another robot is in the column of `x`, both sides have only one); then `g` hides the end of this side, and `x` is on the line through this end and `g`.
Four numbers go down one after the other.  (i) The robots at rational places of the big circle: no move ends at such a place, since a short step never does, and a step along the circle over `k`, `r` ends strictly inside the big circle.
(ii) A long step, along the circle over `k`, `r`, ends the blind moves: after it every robot sees an end, and this lasts until a robot leaves a rational place of the big circle.  If the fourth robot is in sight, then all four were on the circle
over `k`, `r`, so everybody saw everybody, and who moved in the same round left all lines; the only other danger is that `x` lands on the line through the other end, and then the fourth robot would be the lowest place of this circle, but it is
higher than `x` was.  (iii) Short steps keep the order of the columns, so only ties can break.  (iv) With the same order `g` rests until it is on the big circle.  A step by sight takes `x` off the line for ever.  A blind step of `x` that stays on
the line goes to the circle over `g` and `r`, or leaves it from a rational place; and a robot that moves goes down or lands lower than `g`, so `r` changes a bounded number of times.  If another robot is in the column of `x`, the two lines meet in
`x` only, and `x` leaves one of them.  The potential is at most `95289`, it is set back only in the at most 408 rounds with a move outside or a way out: `95289 + 95290 · 408 = 38973609`.  With the account of the odd moves:
`73618 + 145 · 38973609 = 5651246923`.  So the roles of the robots do not rotate for ever.

## What is not covered

* Any bound on the moves that start in the disc while one or three robots are outside, and with nobody outside on the moves of robots that see an end: sinks, ways down to the circle, small shifts along the circle, dives; with one outside also
  the moves of robots that see neither end.  With exactly two outside, and for the blind moves with nobody outside, the rounds are counted, not the moves of each robot.
* A bound on the epochs with an odd move while exactly ONE robot is outside, and so on the epochs that begin with at most one robot outside.  `sixGoalInsideMoves_oneAccount` only reduces the second to the first.
* Blind moves after `Goal3` holds, or in rounds in which an end moves.
* `Goal3` within a bounded time; every round in which the ends move; `FiveCircleFlagGoal χ 6 K` for every `K`.
* Other numbers of robots between the ends than four, except in `sixGoalInsideMoves_busy`, and at most four in `sixGoalInsideMoves_three` and `sixGoalInsideMoves_line`.
* That 384, 14314 or 38973609 is reached; they are not meant to be sharp.
* The algorithm as printed.

Nothing here rests on a computation; all rows marked PROVED are proofs.  Before the proof one inequality (a long blind move lands strictly inside) was tried in floating point on 56360 random placements; `sixGoalInsideMoves_strict` proves it, and
the test is not used.  No runs were simulated and no search was made.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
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

noncomputable section

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b d h i j k l : Fin n} {u T r N : ℕ}

/-- **An epoch without a move does not occur before `Goal3`**, for every number of robots and every choice. -/
theorem sixGoalInsideMoves_busy (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ab : a ≠ b) (hE : RoundEpoch σ u T) (hG : ¬ Goal3 n m col (c u)) :
    ∃ r, u ≤ r ∧ r < T ∧ ∃ j, c (r + 1) j ≠ c r j := by
  by_contra h
  push Not at h
  have hs : ∀ r, u ≤ r → r ≤ T → c r = c u := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h1 ih => exact fun h2 => (funext (h r h1 (by omega))).trans (ih (by omega))
  have ht : ¬ Done (step5 χ) n m col (c u) := fun hD => hG (by
    by_cases hC : Circle (c u)
    · exact Or.inl hC
    · exact Or.inr (fiveFourAfter_last hχ (hr.inj u) hr.twice ⟨a, b, ab⟩ hD hC))
  obtain ⟨i, hi⟩ := waiting_step5 hχ n m col (c u) hr.twice (hr.inj u) ht
  obtain ⟨r, r1, r2, hσ⟩ := hE.2 i
  obtain ⟨f, hf, ef⟩ := hr.step r
  refine hi (σ r) f hf hσ ?_
  have h' : c (r + 1) i = c u i := by rw [hs (r + 1) (by omega) (by omega)]
  rwa [ef, hs r r1 r2.le] at h'

/-- The rounds from `u` to before `T` in which `j` moves and is in the closed disc over the ends before its move. -/
def sixGoalInsideMovesIn (c : ℕ → Config n) (a b j : Fin n) (u T : ℕ) : Finset ℕ := (sixGoalCircleSteps c j u T).filter fun r => InDisc (c r a) (c r b) (c r j)

/-- Every move of `j` starts in the disc or outside. -/
theorem sixGoalInsideMoves_split (c : ℕ → Config n) (a b j : Fin n) (u T : ℕ) :
    (sixGoalInsideMovesIn c a b j u T).card + (sixGoalComeBackOut c a b j u T).card = (sixGoalCircleSteps c j u T).card :=
  Finset.card_filter_add_card_filter_not _

/-- **One round for each epoch**: rounds in different epochs are different. -/
theorem sixGoalInsideMoves_count {t : ℕ → ℕ} {S : Finset ℕ} {A : Finset ℕ} (hA : ∀ i ∈ A, i < N) (mono : ∀ i, i < N → t i ≤ t (i + 1)) (h : ∀ i ∈ A, ∃ r ∈ S, t i ≤ r ∧ r < t (i + 1)) :
    A.card ≤ S.card := by
  choose! f f1 f2 f3 using h
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (mono j (by omega))
  refine Finset.card_le_card_of_injOn f f1 fun i hi j hj e => ?_
  by_contra ne
  have hi' := hA i hi; have hj' := hA j hj
  rcases lt_or_gt_of_ne ne with h1 | h1
  · have := mn (i + 1) j h1 hj'.le; have := f3 i hi; have := f2 j hj; omega
  · have := mn (j + 1) i h1 hi'.le; have := f3 j hj; have := f2 i hi; omega

/-- **The moves outside, all four robots together**: at most 384 while the ends rest, from any start. -/
theorem sixGoalInsideMoves_outAll (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (uT : u ≤ T) : ∑ j ∈ fiveQuietInner a b, (sixGoalComeBackOut c a b j u T).card ≤ 384 := by
  have := Finset.sum_le_card_nsmul (fiveQuietInner a b) (fun j => (sixGoalComeBackOut c a b j u T).card) 96 fun j hj => sixGoalEveryStart_outMoves hχ hr four H rest hj uT
  rw [four] at this
  simpa using this

/-- **The epochs before `Goal3` are paid by the moves in the disc**, from any start, for every choice and all colours: if the ends rest in `N` epochs in a row and `Goal3` does not hold in them, then `N` is at most 384 plus the number of moves
of the four robots that start in the disc. -/
theorem sixGoalInsideMoves_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) :
    N ≤ 384 + ∑ j ∈ fiveQuietInner a b, (sixGoalInsideMovesIn c a b j (t 0) (t N)).card := by
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt H; rw [h] at this; exact lt_irrefl _ this
  have key := sixGoalInsideMoves_count (N := N) (t := t) (A := Finset.range N) (S := (fiveQuietInner a b).biUnion fun j => sixGoalCircleSteps c j (t 0) (t N)) (fun i hi => Finset.mem_range.1 hi)
    (fun i hi => (hE i hi).1) fun i hi => by
      have hi := Finset.mem_range.1 hi
      have t0 := mn 0 i (Nat.zero_le _) hi.le
      have t1 := mn (i + 1) N hi le_rfl
      have t2 : t i < t (i + 1) := by obtain ⟨x, x1, x2, -⟩ := (hE i hi).2 a; omega
      obtain ⟨r, r1, r2, j, hj⟩ := sixGoalInsideMoves_busy hχ hr ab (hE i hi) (hG _ t0 (by omega))
      have e0 := rest r (by omega) (by omega)
      have e1 := rest (r + 1) (by omega) (by omega)
      refine ⟨r, Finset.mem_biUnion.2 ⟨j, fiveQuiet_inner.2 ⟨fun h => hj ?_, fun h => hj ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hj⟩⟩, r1, r2⟩
      · rw [h, e0.1, e1.1]
      · rw [h, e0.2, e1.2]
  rw [Finset.card_range] at key
  have h1 := key.trans Finset.card_biUnion_le
  rw [← Finset.sum_congr rfl fun j _ => sixGoalInsideMoves_split c a b j (t 0) (t N), Finset.sum_add_distrib] at h1
  have := sixGoalInsideMoves_outAll hχ hr four H rest (mn 0 N (Nat.zero_le _) le_rfl)
  omega

/-- **An end that sees nobody outside is on one line with any two of three robots outside**, with at most four robots between the ends. -/
theorem sixGoalInsideMoves_line {p : Config n} {e : Fin n} (he : e = a ∨ e = b) (hp : Function.Injective p) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4) (hj : j ∈ fiveQuietInner a b) (hd : d ∈ fiveQuietInner a b)
    (hh : h ∈ fiveQuietInner a b) (jd : j ≠ d) (jh : j ≠ h) (dh : d ≠ h) (blind : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p z) → ¬ SeesOpaque p e z)
    (oj : ¬ InDisc (p a) (p b) (p j)) (od : ¬ InDisc (p a) (p b) (p d)) (oh : ¬ InDisc (p a) (p b) (p h)) : turn (p e) (p j) (p d) = 0 := by
  have key : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p z) → ∃ l ∈ fiveQuietInner a b, l ≠ j ∧ l ≠ d ∧ l ≠ h ∧ turn (p e) (p l) (p z) = 0 := fun z hz oz => by
    obtain ⟨l, hl, -, -, hb, sl⟩ := fiveQuiet_hider hp H (Or.inr (fiveQuiet_low H hz)) (blind z hz oz)
    have hD : InDisc (p a) (p b) (p l) := by by_contra h'; exact blind l hl h' sl
    exact ⟨l, hl, fun h => oj (h ▸ hD), fun h => od (h ▸ hD), fun h => oh (h ▸ hD), fiveQuiet_between_turn hb⟩
  obtain ⟨l, hl, lj, ld, lh, h1⟩ := key j hj oj
  obtain ⟨l', hl', lj', ld', lh', h2⟩ := key d hd od
  have : l' = l := by
    by_contra ne
    exact sixGoalCircle_five four hj hd hh hl hl' jd jh lj.symm lj'.symm dh ld.symm ld'.symm lh.symm lh'.symm (Ne.symm ne)
  rw [this] at h2
  have le : p l ≠ p e := hp.ne fun h => by
    rcases he with h' | h'
    · exact (fiveQuiet_inner.1 hl).1 (h.trans h')
    · exact (fiveQuiet_inner.1 hl).2 (h.trans h')
  have h6 := fiveQuiet_turn_trans (x := p j) (y := p l) (z := p e) (w := p d) le (by unfold turn at h1 ⊢; linarith) (by unfold turn at h2 ⊢; linarith)
  unfold turn at h6 ⊢; linarith

/-- **Three robots outside do not stay there for an epoch without a move of one of them**, while the ends rest: four robots between the ends, every choice, all colours. -/
theorem sixGoalInsideMoves_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hE : RoundEpoch σ u T) (hj : j ∈ fiveQuietInner a b) (hd : d ∈ fiveQuietInner a b) (hh : h ∈ fiveQuietInner a b) (jd : j ≠ d) (jh : j ≠ h) (dh : d ≠ h) (oj : ¬ InDisc (c u a) (c u b) (c u j))
    (od : ¬ InDisc (c u a) (c u b) (c u d)) (oh : ¬ InDisc (c u a) (c u b) (c u h)) :
    ∃ r, u ≤ r ∧ r < T ∧ ∃ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r z) ∧ c (r + 1) z ≠ c r z := by
  by_contra no
  push Not at no
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  have still : ∀ {z}, z ∈ fiveQuietInner a b → ¬ InDisc (c u a) (c u b) (c u z) → ∀ r, u ≤ r → r ≤ T → c r z = c u z ∧ ¬ InDisc (c r a) (c r b) (c r z) := fun {z} hz oz r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, oz⟩
    | succ r h1 ih =>
      intro h2
      obtain ⟨e1, o1⟩ := ih (by omega)
      have e2 := (no r h1 (by omega) z hz o1).trans e1
      obtain ⟨ea, eb⟩ := rest (r + 1) (by omega) h2
      exact ⟨e2, by rw [e2, ea, eb]; exact oz⟩
  have line : ∀ e, (e = a ∨ e = b) → turn (c u e) (c u j) (c u d) = 0 := by
    intro e he
    obtain ⟨r, r1, r2, hσ⟩ := hE.2 e
    obtain ⟨f, hf, ef⟩ := hr.step r
    obtain ⟨ra, rb⟩ := rs r r1 r2
    rw [ef] at ra rb
    obtain ⟨ea, eb⟩ := rest r r1 r2.le
    obtain ⟨e1, o1⟩ := still hj oj r r1 r2.le
    obtain ⟨e2, o2⟩ := still hd od r r1 r2.le
    obtain ⟨-, o3⟩ := still hh oh r r1 r2.le
    have blind : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r z) → ¬ SeesOpaque (c r) e z := fun z hz oz => by
      have h := fiveQuiet_end_sees (χ := χ) (col := col) (τ := σ r) (hr.inj r) (pr r r1 r2.le) hf hz oz
      rcases he with h' | h' <;> rw [h'] at hσ ⊢
      · exact h.1 hσ ra
      · exact h.2 hσ rb
    have h := sixGoalInsideMoves_line he (hr.inj r) (pr r r1 r2.le) four hj hd hh jd jh dh blind o1 o2 o3
    have ee : c r e = c u e := by
      rcases he with h' | h' <;> rw [h']
      · exact ea
      · exact eb
    rwa [e1, e2, ee] at h
  have h := fiveQuiet_turn_trans ((hr.inj u).ne jd) (line a (Or.inl rfl)) (line b (Or.inr rfl))
  have lo := fiveQuiet_low H hd
  have lt := fiveQuiet_lt H
  unfold turn at h
  rw [H.lev, sub_self, zero_mul, sub_zero] at h
  rcases mul_eq_zero.1 h with h | h <;> linarith

/-- The robots between the ends that are outside the disc. -/
def sixGoalInsideMovesOutside (p : Config n) (a b : Fin n) : Finset (Fin n) := (fiveQuietInner a b).filter fun j => ¬ InDisc (p a) (p b) (p j)

/-- **At most 384 epochs begin with three or four robots outside**, from any start, for every choice and all colours, while the ends rest; `Goal3` plays no part. -/
theorem sixGoalInsideMoves_manyOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) :
    ((Finset.range N).filter fun i => 3 ≤ (sixGoalInsideMovesOutside (c (t i)) a b).card).card ≤ 384 := by
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
  refine (sixGoalInsideMoves_count (N := N) (t := t) (S := (fiveQuietInner a b).biUnion fun j => sixGoalComeBackOut c a b j (t 0) (t N)) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    (fun i hi => (hE i hi).1) fun i hi => ?_).trans (Finset.card_biUnion_le.trans (sixGoalInsideMoves_outAll hχ hr four H rest (mn 0 N (Nat.zero_le _) le_rfl)))
  obtain ⟨hi, h3⟩ := Finset.mem_filter.1 hi
  have hi := Finset.mem_range.1 hi
  have t0 := mn 0 i (Nat.zero_le _) hi.le
  have t1 := mn (i + 1) N hi le_rfl
  have t2 := (hE i hi).1
  obtain ⟨j, hj, d, hd, h, hh, jd, jh, dh⟩ := Finset.two_lt_card.1 h3
  obtain ⟨hj, oj⟩ := Finset.mem_filter.1 hj
  obtain ⟨hd, od⟩ := Finset.mem_filter.1 hd
  obtain ⟨hh, oh⟩ := Finset.mem_filter.1 hh
  have ri := rest (t i) t0 (by omega)
  obtain ⟨r, r1, r2, z, hz, oz, mz⟩ := sixGoalInsideMoves_three hχ hr four.le (pr _ t0 (by omega)) (fun r a1 a2 => ⟨(rest r (by omega) (by omega)).1.trans ri.1.symm, (rest r (by omega) (by omega)).2.trans ri.2.symm⟩)
    (hE i hi) hj hd hh jd jh dh oj od oh
  exact ⟨r, Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, mz⟩, oz⟩⟩, r1, r2⟩

/-! ## Exactly two robots outside -/

section Two

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {e v x y z d' : Fin n}

/-- Three places on one line through two different places are on one line. -/
theorem sixGoalInsideMoves_line3 {A B X Y Z : P} (h : A ≠ B) (h1 : turn A B X = 0) (h2 : turn A B Y = 0) (h3 : turn A B Z = 0) : turn X Y Z = 0 := by
  unfold turn at *
  have k0 : (B 0 - A 0) * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) = 0 := by linear_combination (Y 0 - X 0) * (h3 - h1) - (Z 0 - X 0) * (h2 - h1)
  have k1 : (B 1 - A 1) * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) = 0 := by linear_combination (Y 1 - X 1) * (h3 - h1) - (Z 1 - X 1) * (h2 - h1)
  by_contra hn
  exact h (P_ext (by linarith [(mul_eq_zero.1 k0).resolve_right hn]) (by linarith [(mul_eq_zero.1 k1).resolve_right hn]))

/-- Of two robots on one ray from the third place only one is the nearer one. -/
theorem sixGoalInsideMoves_near (hp : Function.Injective p) (xd : x ≠ d) (h1 : StageInside.Between p x y d) (h2 : StageInside.Between p y x d) : False := by
  obtain ⟨t, t0, t1, e0, e1⟩ := h1
  obtain ⟨r, r0, r1, f0, f1⟩ := h2
  have k : 0 < t + r - t * r := by nlinarith
  refine hp.ne xd (P_ext ?_ ?_)
  · have : (t + r - t * r) * (p d 0 - p x 0) = 0 := by rw [e0] at f0; linear_combination -f0
    linarith [(mul_eq_zero.1 this).resolve_left k.ne']
  · have : (t + r - t * r) * (p d 1 - p x 1) = 0 := by rw [e1] at f1; linear_combination -f1
    linarith [(mul_eq_zero.1 this).resolve_left k.ne']

/-- The pairs of a robot outside and an end whose line meets the lower half of the circle at the height of `x` or higher. -/
def sixGoalInsideMovesRays (p : Config n) (a b x : Fin n) : Finset (Fin n × Fin n) :=
  (sixGoalInsideMovesOutside p a b ×ˢ {a, b}).filter fun v => ∃ y, OnCirc (p a) (p b) y ∧ y 1 < p a 1 ∧ turn (p v.1) (p v.2) y = 0 ∧ p x 1 ≤ y 1

/-- The robots outside that are not higher than `x`. -/
def sixGoalInsideMovesLevels (p : Config n) (a b x : Fin n) : Finset (Fin n) := (sixGoalInsideMovesOutside p a b).filter fun v => p v 1 ≤ p x 1

/-- The other robots between the ends in the column of `x`. -/
def sixGoalInsideMovesShared (p : Config n) (a b x : Fin n) : Finset (Fin n) := ((fiveQuietInner a b).erase x).filter fun v => p v 0 = p x 0

/-- No new robot comes to the column of `x`, if all steps are short against the columns. -/
theorem sixGoalInsideMoves_sharedSub (hx : x ∈ fiveQuietInner a b) (short : ∀ z ∈ fiveQuietInner a b, ∀ r, p r 0 ≠ p z 0 → |q z 0 - p z 0| < |p r 0 - p z 0| / 3) :
    sixGoalInsideMovesShared q a b x ⊆ sixGoalInsideMovesShared p a b x := by
  intro v hv
  obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
  refine Finset.mem_filter.2 ⟨hv, ?_⟩
  by_contra hne
  have h1 := short v (Finset.mem_of_mem_erase hv) x (Ne.symm hne)
  have h2 := short x hx v hne
  rw [abs_sub_comm (p x 0)] at h1
  have h3 : |p v 0 - p x 0| ≤ |q v 0 - p v 0| + |q x 0 - p x 0| := by
    have : p v 0 - p x 0 = -(q v 0 - p v 0) + (q x 0 - p x 0) := by rw [h0]; ring
    rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
  have := abs_nonneg (q v 0 - p v 0)
  have := abs_pos.2 (sub_ne_zero.2 hne)
  linarith

/-- **A step up along the circle from a line through an end and a robot outside loses this line**, while the robots outside and the ends rest. -/
theorem sixGoalInsideMoves_raysLt (H : Pair (-1) p a b) (hx : x ∈ fiveQuietInner a b) (ea : q a = p a) (eb : q b = p b) (hO : sixGoalInsideMovesOutside q a b = sixGoalInsideMovesOutside p a b)
    (still : ∀ v ∈ sixGoalInsideMovesOutside p a b, q v = p v) (h1 : OnCirc (p a) (p b) (p x)) (up : p x 1 < q x 1) (hvO : v ∈ sixGoalInsideMovesOutside p a b)
    (ht : turn (p a) (p v) (p x) = 0 ∨ turn (p b) (p v) (p x) = 0) : (sixGoalInsideMovesRays q a b x).card < (sixGoalInsideMovesRays p a b x).card := by
  have eqs : ∀ w ∈ sixGoalInsideMovesOutside p a b ×ˢ ({a, b} : Finset (Fin n)), q w.1 = p w.1 ∧ q w.2 = p w.2 := fun w hw => by
    obtain ⟨g1, g2⟩ := Finset.mem_product.1 hw
    refine ⟨still _ g1, ?_⟩
    rcases Finset.mem_insert.1 g2 with h | h
    · rw [h, ea]
    · rw [Finset.mem_singleton.1 h, eb]
  have sub : sixGoalInsideMovesRays q a b x ⊆ sixGoalInsideMovesRays p a b x := fun w hw => by
    obtain ⟨g1, Y, g2, g3, g4, g5⟩ := Finset.mem_filter.1 hw
    rw [hO] at g1
    rw [(eqs w g1).1, (eqs w g1).2] at g4
    rw [ea, eb] at g2; rw [ea] at g3
    exact Finset.mem_filter.2 ⟨g1, Y, g2, g3, g4, up.le.trans g5⟩
  have lo := fiveQuiet_low H hx
  have lov := fiveQuiet_low H (Finset.mem_filter.1 hvO).1
  have lev := H.lev
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun h => ?_⟩)
  have key : ∀ e, e ∈ ({a, b} : Finset (Fin n)) → turn (p v) (p e) (p x) = 0 → (∀ Y, OnCirc (p a) (p b) Y → Y 1 < p a 1 → turn (p v) (p e) Y = 0 → Y = p x) → False := fun e he t0 un => by
    have h5 : (v, e) ∈ sixGoalInsideMovesRays q a b x := by
      rw [h]; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hvO, he⟩, p x, h1, lo, t0, le_rfl⟩
    obtain ⟨g1, Y, g2, g3, g4, g5⟩ := Finset.mem_filter.1 h5
    rw [hO] at g1
    have E := eqs _ g1
    rw [E.1, E.2] at g4
    rw [ea, eb] at g2; rw [ea] at g3
    rw [un Y g2 g3 g4] at g5
    exact absurd up (not_lt.2 g5)
  rcases ht with ht | ht
  · refine key a (by simp) (by unfold turn at ht ⊢; linarith) fun Y g2 g3 g4 => ?_
    exact sixGoalInside_second (A := p b) (B := p a) lev lov.ne ((fiveEndlessRun_circ_swap lev.symm).1 g2) ((fiveEndlessRun_circ_swap lev.symm).1 h1) (by rw [lev]; exact g3) (by rw [lev]; exact lo) g4
      (by unfold turn at ht ⊢; linarith)
  · refine key b (by simp) (by unfold turn at ht ⊢; linarith) fun Y g2 g3 g4 => ?_
    exact sixGoalInside_second (A := p a) (B := p b) lev.symm (by rw [lev]; exact lov.ne) g2 h1 g3 lo g4 (by unfold turn at ht ⊢; linarith)

/-- **The weight of a robot of the disc**: strictly inside `5`, the robots outside that are not higher, and the others in its column; at a rational place of the circle `11`; at another place of the circle the lines that it can still meet on its way up. -/
def sixGoalInsideMovesWeight (p : Config n) (a b x : Fin n) : ℕ :=
  if ¬ OnCirc (p a) (p b) (p x) then 5 + (sixGoalInsideMovesLevels p a b x).card + (sixGoalInsideMovesShared p a b x).card
  else if FiveSingleBlindRat (p a) (p b) (p x) then 11 else (sixGoalInsideMovesRays p a b x).card

/-- All robots between the ends are on one line. -/
def SixGoalInsideMovesRow (p : Config n) (a b : Fin n) : Prop := ∀ x ∈ fiveQuietInner a b, ∀ y ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, turn (p x) (p y) (p z) = 0

/-- **The potential** with exactly two robots outside: the weights of the two robots of the disc, and `12` while all four are on one line. -/
def sixGoalInsideMovesPot (p : Config n) (a b : Fin n) : ℕ :=
  if (sixGoalInsideMovesOutside p a b).card = 2 then
    (∑ x ∈ fiveQuietInner a b, if InDisc (p a) (p b) (p x) then sixGoalInsideMovesWeight p a b x else 0) + if SixGoalInsideMovesRow p a b then 12 else 0
  else 0

/-- **The four robots between the ends by name**: `x`, `y` in the disc, `d`, `d'` outside. -/
structure SixGoalInsideMovesTwo (p : Config n) (a b x y d d' : Fin n) : Prop where
  inj : Function.Injective p
  pair : Pair (-1) p a b
  hx : x ∈ fiveQuietInner a b
  hy : y ∈ fiveQuietInner a b
  hd : d ∈ fiveQuietInner a b
  hd' : d' ∈ fiveQuietInner a b
  xy : x ≠ y
  dd : d ≠ d'
  dx : InDisc (p a) (p b) (p x)
  dy : InDisc (p a) (p b) (p y)
  od : ¬ InDisc (p a) (p b) (p d)
  od' : ¬ InDisc (p a) (p b) (p d')
  all : ∀ z ∈ fiveQuietInner a b, z = x ∨ z = y ∨ z = d ∨ z = d'

namespace SixGoalInsideMovesTwo

variable (S : SixGoalInsideMovesTwo p a b x y d d')

include S

theorem other : SixGoalInsideMovesTwo p a b y x d d' :=
  ⟨S.inj, S.pair, S.hy, S.hx, S.hd, S.hd', S.xy.symm, S.dd, S.dy, S.dx, S.od, S.od', fun z hz => by rcases S.all z hz with h | h | h | h <;> simp [h]⟩

theorem flip : SixGoalInsideMovesTwo p a b x y d' d :=
  ⟨S.inj, S.pair, S.hx, S.hy, S.hd', S.hd, S.xy, S.dd.symm, S.dx, S.dy, S.od', S.od, fun z hz => by rcases S.all z hz with h | h | h | h <;> simp [h]⟩

theorem xd : x ≠ d := fun h => S.od (h ▸ S.dx)

theorem out_iff : v ∈ sixGoalInsideMovesOutside p a b ↔ v = d ∨ v = d' := by
  unfold sixGoalInsideMovesOutside
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rcases S.all v h1 with h | h | h | h
    · exact absurd (h ▸ S.dx) h2
    · exact absurd (h ▸ S.dy) h2
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h) <;> rw [h]
    exacts [⟨S.hd, S.od⟩, ⟨S.hd', S.od'⟩]

theorem outside : sixGoalInsideMovesOutside p a b = {d, d'} := by
  ext v; rw [S.out_iff, Finset.mem_insert, Finset.mem_singleton]

theorem card : (sixGoalInsideMovesOutside p a b).card = 2 := by rw [S.outside, Finset.card_pair S.dd]

theorem inner : fiveQuietInner a b = {x, y, d, d'} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨S.all v, ?_⟩
  rintro (h | h | h | h) <;> rw [h]
  exacts [S.hx, S.hy, S.hd, S.hd']

theorem rays_le : (sixGoalInsideMovesRays p a b x).card ≤ 4 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, S.card]
  have := Finset.card_le_two (a := a) (b := b); omega

theorem levels_le : (sixGoalInsideMovesLevels p a b x).card ≤ 2 := (Finset.card_filter_le _ _).trans S.card.le

theorem shared_le : (sixGoalInsideMovesShared p a b x).card ≤ 3 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_erase_of_mem S.hx, S.inner]
  have := Finset.card_le_four (a := x) (b := y) (c := d) (d := d'); omega

theorem weight_le : sixGoalInsideMovesWeight p a b x ≤ 11 ∧ (¬ OnCirc (p a) (p b) (p x) → sixGoalInsideMovesWeight p a b x ≤ 10) ∧
    (OnCirc (p a) (p b) (p x) → ¬ FiveSingleBlindRat (p a) (p b) (p x) → sixGoalInsideMovesWeight p a b x ≤ 4) := by
  have h1 := S.rays_le; have h2 := S.levels_le; have h3 := S.shared_le
  unfold sixGoalInsideMovesWeight
  refine ⟨by split_ifs <;> omega, fun h => by rw [ite_eq_left h]; omega, fun h h' => by rw [ite_eq_right (not_not.2 h), ite_eq_right h']; exact h1⟩

theorem pot : sixGoalInsideMovesPot p a b = sixGoalInsideMovesWeight p a b x + sixGoalInsideMovesWeight p a b y + if SixGoalInsideMovesRow p a b then 12 else 0 := by
  have h1 := S.xd; have h2 := S.flip.xd; have h3 := S.other.xd; have h4 := S.other.flip.xd
  unfold sixGoalInsideMovesPot
  rw [ite_eq_left S.card, S.inner, Finset.sum_insert (by simp [S.xy, h1, h2]), Finset.sum_insert (by simp [h3, h4]), Finset.sum_pair S.dd,
    ite_eq_left S.dx, ite_eq_left S.dy, ite_eq_right S.od, ite_eq_right S.od']
  rfl

theorem pot_le : sixGoalInsideMovesPot p a b ≤ 34 := by
  rw [S.pot]; have := S.weight_le.1; have := S.other.weight_le.1; split_ifs <;> omega

theorem row_iff : SixGoalInsideMovesRow p a b ↔ turn (p d) (p d') (p x) = 0 ∧ turn (p d) (p d') (p y) = 0 := by
  refine ⟨fun h => ⟨h d S.hd d' S.hd' x S.hx, h d S.hd d' S.hd' y S.hy⟩, fun ⟨h1, h2⟩ => ?_⟩
  have key : ∀ z ∈ fiveQuietInner a b, turn (p d) (p d') (p z) = 0 := fun z hz => by
    rcases S.all z hz with h | h | h | h <;> rw [h]
    · exact h1
    · exact h2
    · unfold turn; ring
    · unfold turn; ring
  exact fun u hu v hv w hw => sixGoalInsideMoves_line3 (S.inj.ne S.dd) (key u hu) (key v hv) (key w hw)

/-- A robot of the disc sees an end: only the other one can hide an end from it, and not both. -/
theorem seesEnd : SeesOpaque p x a ∨ SeesOpaque p x b := by
  by_contra h
  push Not at h
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds S.pair.lev.symm
  obtain ⟨xa, xb⟩ := fiveQuiet_inner.1 S.hx
  have key : ∀ e, OnCirc (p a) (p b) (p e) → x ≠ e → ¬ SeesOpaque p x e → turn (p x) (p y) (p e) = 0 := fun e ce xe ns => by
    obtain ⟨l, hl, lx, -, hb, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair S.hx)) ns
    have L := sixGoalReturns_between S.inj S.pair S.dx (le_of_eq ce) xe hb
    rcases S.all l hl with h | h | h | h
    · exact absurd h lx
    · rw [← h]; exact fiveQuiet_between_turn hb
    · exact absurd (h ▸ L.2.1) S.od
    · exact absurd (h ▸ L.2.1) S.od'
  have h1 := key a ca xa h.1
  have h2 := key b cb xb h.2
  have h3 := sixGoalInsideMoves_line3 (S.inj.ne S.xy) (by unfold turn; ring : turn (p x) (p y) (p x) = 0) h1 h2
  have lo := fiveQuiet_low S.pair S.hx
  have lt := fiveQuiet_lt S.pair
  have lev := S.pair.lev
  unfold turn at h3
  rw [lev] at h3
  have : (p a 1 - p x 1) * (p b 0 - p a 0) = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Who hides a robot outside from `x`: the other robot outside, or `y`. -/
theorem hides (h : ¬ SeesOpaque p x d) : turn (p d) (p d') (p x) = 0 ∧ StageInside.Between p x d' d ∧ SeesOpaque p x d' ∨ (StageInside.Between p x y d ∧ SeesOpaque p x y) := by
  obtain ⟨l, hl, lx, ld, hb, sl⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair S.hx)) h
  rcases S.all l hl with h | h | h | h
  · exact absurd h lx
  · exact Or.inr (h ▸ ⟨hb, sl⟩)
  · exact absurd h ld
  · left; rw [← h]; exact ⟨by have := fiveQuiet_between_turn hb; unfold turn at this ⊢; linarith, hb, sl⟩

end SixGoalInsideMovesTwo

/-- **A move of a robot that sees somebody off the circle**; from the circle it goes up. -/
structure SixGoalInsideMovesQuiet (p : Config n) (a b x : Fin n) (X : P) : Prop where
  sa : SeesOpaque p x a
  sb : SeesOpaque p x b
  move : FiveQuietMove p a b x X
  up : OnCirc (p a) (p b) (p x) → p x 1 < X 1

/-- **A move of a robot of the circle that sees nobody off it**: with two robots outside all four are on one line, `y` between `x` and the two. -/
structure SixGoalInsideMovesFull (p : Config n) (a b x y d d' : Fin n) (X : P) : Prop where
  cx : OnCirc (p a) (p b) (p x)
  cy : OnCirc (p a) (p b) (p y)
  bd : StageInside.Between p x y d
  bd' : StageInside.Between p x y d'
  sees : SeesOpaque p x y
  land : OnCirc (p a) (p b) X ∨ FiveSingleBlindRat (p a) (p b) (p x)

/-- **One round with exactly two robots outside**, which rest, while the ends rest and the other two stay in the disc. -/
structure SixGoalInsideMovesStep (p q : Config n) (a b x y d d' : Fin n) : Prop where
  old : SixGoalInsideMovesTwo p a b x y d d'
  new : SixGoalInsideMovesTwo q a b x y d d'
  ea : q a = p a
  eb : q b = p b
  ed : q d = p d
  ed' : q d' = p d'
  kx : q x = p x ∨ SixGoalInsideMovesQuiet p a b x (q x) ∨ SixGoalInsideMovesFull p a b x y d d' (q x)
  ky : q y = p y ∨ SixGoalInsideMovesQuiet p a b y (q y) ∨ SixGoalInsideMovesFull p a b y x d d' (q y)

/-- The kinds of moves of a robot of the disc, with two robots outside. -/
theorem SixGoalInsideMovesTwo.kind (S : SixGoalInsideMovesTwo p a b x y d d') (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p x = p x ∨ SixGoalInsideMovesQuiet p a b x (step5 χ n m col τ s p x) ∨ SixGoalInsideMovesFull p a b x y d d' (step5 χ n m col τ s p x) := by
  by_cases hm : step5 χ n m col τ s p x = p x
  · exact Or.inl hm
  right
  obtain ⟨xa, xb⟩ := fiveQuiet_inner.1 S.hx
  obtain ⟨sa, sb, -, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ S.inj S.pair hs xa xb S.seesEnd).resolve_left hm
  by_cases h : OnCirc (p a) (p b) (p x) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ x → SeesOpaque p x k → OnCirc (p a) (p b) (p k)
  · obtain ⟨hC, hall⟩ := h
    have F := fiveQuiet_circle S.inj S.pair hs S.hx sa sb hC hall hm
    have nd : ¬ SeesOpaque p x d := fun h => S.od (le_of_eq (hall d S.hd S.xd.symm h))
    have nd' : ¬ SeesOpaque p x d' := fun h => S.od' (le_of_eq (hall d' S.hd' S.flip.xd.symm h))
    obtain ⟨b1, s1⟩ := (S.hides nd).resolve_left fun h => nd' h.2.2
    obtain ⟨b2, -⟩ := (S.flip.hides nd').resolve_left fun h => nd h.2.2
    exact Or.inr ⟨hC, hall y S.hy S.xy.symm s1, b1, b2, s1, F.land.imp id And.left⟩
  · left
    have hw : OnCirc (p a) (p b) (p x) → ∃ k ∈ fiveQuietInner a b, k ≠ x ∧ SeesOpaque p x k ∧ ¬ OnCirc (p a) (p b) (p k) := fun hC => by
      by_contra h'
      push Not at h'
      exact h ⟨hC, h'⟩
    refine ⟨sa, sb, (fiveQuiet_move hχ S.inj S.pair hs xa xb (Or.inl sa) (fun hC => ?_) hm).2.2, fun hC => fiveHidden_up hχ S.inj S.pair hs S.hx sa sb hC hm (hw hC)⟩
    obtain ⟨k, k1, k2, k3, k4⟩ := hw hC
    exact ⟨k, k2, (fiveQuiet_inner.1 k1).1, (fiveQuiet_inner.1 k1).2, k3, k4⟩

namespace SixGoalInsideMovesStep

variable (R : SixGoalInsideMovesStep p q a b x y d d')

include R

theorem other : SixGoalInsideMovesStep p q a b y x d d' := ⟨R.old.other, R.new.other, R.ea, R.eb, R.ed, R.ed', R.ky, R.kx⟩

theorem full_row (F : SixGoalInsideMovesFull p a b x y d d' (q x)) : SixGoalInsideMovesRow p a b := by
  have S := R.old
  have h0 : turn (p x) (p y) (p x) = 0 := by unfold turn; ring
  have h0' : turn (p x) (p y) (p y) = 0 := by unfold turn; ring
  have h1 := fiveQuiet_between_turn F.bd
  have h2 := fiveQuiet_between_turn F.bd'
  exact S.row_iff.2 ⟨sixGoalInsideMoves_line3 (S.inj.ne S.xy) h1 h2 h0, sixGoalInsideMoves_line3 (S.inj.ne S.xy) h1 h2 h0'⟩

/-- Who comes to the line of the two robots outside from off it: one of the two is behind the other robot of the disc. -/
theorem comes (hn : ¬ SixGoalInsideMovesRow p a b) (h : turn (q d) (q d') (q x) = 0) :
    turn (p d) (p d') (p x) = 0 ∨ StageInside.Between p x y d ∨ StageInside.Between p x y d' := by
  have S := R.old
  rw [R.ed, R.ed'] at h
  rcases R.kx with e | Q | F
  · left; rwa [e] at h
  · by_cases h1 : SeesOpaque p x d
    · by_cases h2 : SeesOpaque p x d'
      · exact absurd h (Q.move.off d d' S.xd.symm S.flip.xd.symm S.dd h1 h2)
      · rcases S.flip.hides h2 with h | h
        · left; have := h.1; unfold turn at this ⊢; linarith
        · exact Or.inr (Or.inr h.1)
    · rcases S.hides h1 with h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.1)
  · exact absurd (R.full_row F) hn

/-- **Once the four are not on one line, they never are again.** -/
theorem row (hn : ¬ SixGoalInsideMovesRow p a b) : ¬ SixGoalInsideMovesRow q a b := by
  intro h
  have S := R.old
  obtain ⟨h1, h2⟩ := R.new.row_iff.1 h
  have hd := S.inj.ne S.dd
  -- from a robot behind and one on the line, both are on it
  have T : ∀ {u v w : P}, u ≠ v → turn (p d) (p d') u = 0 → turn (p d) (p d') v = 0 → turn w u v = 0 → turn (p d) (p d') w = 0 := fun {u v w} uv hu hv hw => by
    have k1 : turn u v w = 0 := by unfold turn at hw ⊢; linarith
    exact sixGoalInsideMoves_line3 uv (sixGoalInsideMoves_line3 hd hu hv (by unfold turn; ring)) (sixGoalInsideMoves_line3 hd hu hv (by unfold turn; ring)) k1
  have t1 : turn (p d) (p d') (p d) = 0 := by unfold turn; ring
  have t2 : turn (p d) (p d') (p d') = 0 := by unfold turn; ring
  have one : ∀ {x y : Fin n}, SixGoalInsideMovesTwo p a b x y d d' → turn (p d) (p d') (p y) = 0 → (StageInside.Between p x y d ∨ StageInside.Between p x y d') → turn (p d) (p d') (p x) = 0 := fun {x y} S' hy hb => by
    rcases hb with hb | hb
    · exact T (S.inj.ne S'.other.xd) hy t1 (fiveQuiet_between_turn hb)
    · exact T (S.inj.ne S'.other.flip.xd) hy t2 (fiveQuiet_between_turn hb)
  have two : ∀ {x y : Fin n}, SixGoalInsideMovesTwo p a b x y d d' → StageInside.Between p x y d → StageInside.Between p y x d' → turn (p d) (p d') (p x) = 0 ∧ turn (p d) (p d') (p y) = 0 := fun {x y} S' b1 b2 => by
    have k1 := fiveQuiet_between_turn b1
    have k2 : turn (p x) (p y) (p d') = 0 := by have := fiveQuiet_between_turn b2; unfold turn at this ⊢; linarith
    exact ⟨sixGoalInsideMoves_line3 (S.inj.ne S'.xy) k1 k2 (by unfold turn; ring), sixGoalInsideMoves_line3 (S.inj.ne S'.xy) k1 k2 (by unfold turn; ring)⟩
  refine hn (S.row_iff.2 ?_)
  rcases R.comes hn h1 with k1 | k1 <;> rcases R.other.comes hn h2 with k2 | k2
  · exact ⟨k1, k2⟩
  · exact ⟨k1, one S.other k1 k2⟩
  · exact ⟨one S k2 k1, k2⟩
  · rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
    · exact (sixGoalInsideMoves_near S.inj S.xd k1 k2).elim
    · exact two S k1 k2
    · exact (two S.other k2 k1).symm
    · exact (sixGoalInsideMoves_near S.inj S.flip.xd k1 k2).elim

theorem not_both (F : SixGoalInsideMovesFull p a b x y d d' (q x)) (G : SixGoalInsideMovesFull p a b y x d d' (q y)) : False :=
  sixGoalInsideMoves_near R.old.inj R.old.xd F.bd G.bd

/-- **A move with a full view along the circle ends the line.** -/
theorem full (F : SixGoalInsideMovesFull p a b x y d d' (q x)) (hm : q x ≠ p x) (hC : OnCirc (p a) (p b) (q x)) : ¬ SixGoalInsideMovesRow q a b := by
  intro h
  have S := R.old
  obtain ⟨h1, h2⟩ := R.new.row_iff.1 h
  obtain ⟨k1, k2⟩ := S.row_iff.1 (R.full_row F)
  rw [R.ed, R.ed'] at h1 h2
  have hd := S.inj.ne S.dd
  have e : q x = p y := by
    by_contra e
    exact fiveQuiet_three F.cx F.cy hC (S.inj.ne S.xy) (Ne.symm hm) (Ne.symm e) (sixGoalInsideMoves_line3 hd k1 k2 h1)
  rcases R.ky with e' | Q | G
  · exact R.new.inj.ne S.xy (e.trans e'.symm)
  · have syx := StageInside.sees_symm F.sees
    have t1 : turn (p d) (p d') (p d) = 0 := by unfold turn; ring
    have t2 : turn (p d) (p d') (p d') = 0 := by unfold turn; ring
    by_cases sd : SeesOpaque p y d
    · exact Q.move.off x d S.xy S.other.xd.symm S.xd syx sd (sixGoalInsideMoves_line3 hd k1 t1 h2)
    · rcases S.other.hides sd with h | h
      · exact Q.move.off x d' S.xy S.other.flip.xd.symm S.flip.xd syx h.2.2 (sixGoalInsideMoves_line3 hd k1 t2 h2)
      · exact sixGoalInsideMoves_near S.inj S.xd F.bd h.1
  · exact R.not_both F G

theorem outEq : sixGoalInsideMovesOutside q a b = sixGoalInsideMovesOutside p a b := by rw [R.old.outside, R.new.outside]

/-- No new robot comes to the column of `x`, unless somebody has a full view. -/
theorem shared (hx : ¬ OnCirc (p a) (p b) (p x)) : sixGoalInsideMovesShared q a b x ⊆ sixGoalInsideMovesShared p a b x := by
  have S := R.old
  have short : ∀ {z}, (q z = p z ∨ SixGoalInsideMovesQuiet p a b z (q z)) → ∀ r, p r 0 ≠ p z 0 → |q z 0 - p z 0| < |p r 0 - p z 0| / 3 := fun {z} hz r hr => by
    rcases hz with e | Q
    · rw [e, sub_self, abs_zero]; have := abs_pos.2 (sub_ne_zero.2 hr); linarith
    · exact Q.move.short r hr
  have mx : q x = p x ∨ SixGoalInsideMovesQuiet p a b x (q x) := R.kx.imp id fun h => h.resolve_right fun F => hx F.cx
  have mv : ∀ v ∈ fiveQuietInner a b, q v = p v ∨ SixGoalInsideMovesQuiet p a b v (q v) := fun v hv => by
    rcases S.all v hv with h | h | h | h <;> rw [h]
    · exact mx
    · exact R.ky.imp id fun h => h.resolve_right fun F => hx F.cy
    · exact Or.inl R.ed
    · exact Or.inl R.ed'
  exact sixGoalInsideMoves_sharedSub S.hx fun z hz => short (mv z hz)

/-- The weight of a robot that rests does not go up. -/
theorem weight_rest (e : q x = p x) : sixGoalInsideMovesWeight q a b x ≤ sixGoalInsideMovesWeight p a b x := by
  have hr : sixGoalInsideMovesRays q a b x = sixGoalInsideMovesRays p a b x := by
    unfold sixGoalInsideMovesRays
    rw [R.outEq]
    refine Finset.filter_congr fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hv
    have e1 : q v.1 = p v.1 := by rcases R.old.out_iff.1 h1 with h | h <;> rw [h]; exacts [R.ed, R.ed']
    have e2 : q v.2 = p v.2 := by
      rcases Finset.mem_insert.1 h2 with h | h
      · rw [h, R.ea]
      · rw [Finset.mem_singleton.1 h, R.eb]
    rw [e1, e2, e, R.ea, R.eb]
  have hl : sixGoalInsideMovesLevels q a b x = sixGoalInsideMovesLevels p a b x := by
    unfold sixGoalInsideMovesLevels
    rw [R.outEq]
    refine Finset.filter_congr fun v hv => ?_
    have e1 : q v = p v := by rcases R.old.out_iff.1 hv with h | h <;> rw [h]; exacts [R.ed, R.ed']
    rw [e1, e]
  unfold sixGoalInsideMovesWeight
  rw [hr, hl, e, R.ea, R.eb]
  by_cases hC : OnCirc (p a) (p b) (p x)
  · rw [ite_eq_right (not_not.2 hC), ite_eq_right (not_not.2 hC)]
  · rw [ite_eq_left hC, ite_eq_left hC]
    have := Finset.card_le_card (R.shared hC); omega

/-- **The weight goes down in a move with somebody in sight off the circle**, unless `y` moves too and is lower; it never goes up. -/
theorem weight_quiet (Q : SixGoalInsideMovesQuiet p a b x (q x)) :
    sixGoalInsideMovesWeight q a b x ≤ sixGoalInsideMovesWeight p a b x ∧ (sixGoalInsideMovesWeight q a b x < sixGoalInsideMovesWeight p a b x ∨ (q y ≠ p y ∧ p y 1 < p x 1)) := by
  have S := R.old
  have W := R.new.weight_le
  rw [R.ea, R.eb] at W
  have M := Q.move
  suffices h : sixGoalInsideMovesWeight q a b x < sixGoalInsideMovesWeight p a b x ∨ (sixGoalInsideMovesWeight q a b x ≤ sixGoalInsideMovesWeight p a b x ∧ (q y ≠ p y ∧ p y 1 < p x 1)) from
    h.elim (fun h => ⟨h.le, Or.inl h⟩) fun h => ⟨h.1, Or.inr h.2⟩
  have irr : OnCirc (p a) (p b) (q x) → sixGoalInsideMovesWeight q a b x ≤ 4 := fun h => W.2.2 h (M.rat h)
  rcases M.kind with ⟨h1, h2, h3⟩ | ⟨h1, -, h3, h4⟩
  · have wp : sixGoalInsideMovesWeight p a b x = 5 + (sixGoalInsideMovesLevels p a b x).card + (sixGoalInsideMovesShared p a b x).card := by
      unfold sixGoalInsideMovesWeight; exact ite_eq_left h1
    by_cases hC : OnCirc (p a) (p b) (q x)
    · left; have := irr hC; omega
    have wq : sixGoalInsideMovesWeight q a b x = 5 + (sixGoalInsideMovesLevels q a b x).card + (sixGoalInsideMovesShared q a b x).card := by
      unfold sixGoalInsideMovesWeight; rw [R.ea, R.eb]; exact ite_eq_left hC
    have sh := R.shared h1
    have still : ∀ {v}, v ∈ sixGoalInsideMovesOutside p a b → q v = p v := fun {v} hv => by
      rcases S.out_iff.1 hv with h | h <;> rw [h]; exacts [R.ed, R.ed']
    have lv : sixGoalInsideMovesLevels q a b x ⊆ sixGoalInsideMovesLevels p a b x := fun v hv => by
      obtain ⟨hv, h⟩ := Finset.mem_filter.1 hv
      rw [R.outEq] at hv
      rw [still hv] at h
      exact Finset.mem_filter.2 ⟨hv, h.trans h2.le⟩
    have c1 := Finset.card_le_card sh
    have c2 := Finset.card_le_card lv
    rcases fiveQuiet_reason S.pair S.hx (h3.resolve_left hC).1 with ⟨k, hk, kx, -, k0, k1⟩ | ⟨k, hk, l, hl, -, -, k1, l1, k0, l0⟩
    · by_cases ek : q k = p k
      · left
        have : (sixGoalInsideMovesShared q a b x).card < (sixGoalInsideMovesShared p a b x).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sh, fun h => by
          have : k ∈ sixGoalInsideMovesShared q a b x := by rw [h]; exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨kx, hk⟩, k0⟩
          have := (Finset.mem_filter.1 this).2
          rw [ek, k0] at this
          exact M.ne this.symm⟩)
        omega
      · right
        rcases S.all k hk with h | h | h | h
        · exact absurd h kx
        · rw [h] at ek k1; exact ⟨by omega, ek, k1⟩
        · rw [h] at ek; exact absurd R.ed ek
        · rw [h] at ek; exact absurd R.ed' ek
    · left
      obtain ⟨u, hu, u1⟩ : ∃ u ∈ sixGoalInsideMovesOutside p a b, p u 1 = p x 1 := by
        have kx : k ≠ x := fun h => by rw [h] at k0; exact lt_irrefl _ k0
        have lx : l ≠ x := fun h => by rw [h] at l0; exact lt_irrefl _ l0
        rcases S.all k hk with h | h | h | h
        · exact absurd h kx
        · rcases S.all l hl with h' | h' | h' | h'
          · exact absurd h' lx
          · rw [h] at k0; rw [h'] at l0; exact absurd k0 (not_lt.2 l0.le)
          · exact ⟨l, S.out_iff.2 (Or.inl h'), l1⟩
          · exact ⟨l, S.out_iff.2 (Or.inr h'), l1⟩
        · exact ⟨k, S.out_iff.2 (Or.inl h), k1⟩
        · exact ⟨k, S.out_iff.2 (Or.inr h), k1⟩
      have : (sixGoalInsideMovesLevels q a b x).card < (sixGoalInsideMovesLevels p a b x).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨lv, fun h => by
        have : u ∈ sixGoalInsideMovesLevels q a b x := by rw [h]; exact Finset.mem_filter.2 ⟨hu, u1.le⟩
        have := (Finset.mem_filter.1 this).2
        rw [still hu, u1] at this
        exact absurd h2 (not_lt.2 this)⟩)
      omega
  · left
    by_cases hR : FiveSingleBlindRat (p a) (p b) (p x)
    · have wp : sixGoalInsideMovesWeight p a b x = 11 := by
        unfold sixGoalInsideMovesWeight; rw [ite_eq_right (not_not.2 h1)]; exact ite_eq_left hR
      by_cases hC : OnCirc (p a) (p b) (q x)
      · have := irr hC; omega
      · have := W.2.1 hC; omega
    · obtain ⟨v, vx, sv, hv, ht⟩ := h4.resolve_left hR
      obtain ⟨ca, cb⟩ := fiveQuiet_onEnds S.pair.lev.symm
      have va : v ≠ a := fun h => hv (by rw [h]; exact le_of_eq ca)
      have vb : v ≠ b := fun h => hv (by rw [h]; exact le_of_eq cb)
      have hvI : v ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨va, vb⟩
      have hC : OnCirc (p a) (p b) (q x) := h3.resolve_right fun h => hv (h v vx sv va vb)
      have up := Q.up h1
      have hvO : v ∈ sixGoalInsideMovesOutside p a b := Finset.mem_filter.2 ⟨hvI, hv⟩
      have wp : sixGoalInsideMovesWeight p a b x = (sixGoalInsideMovesRays p a b x).card := by
        unfold sixGoalInsideMovesWeight; rw [ite_eq_right (not_not.2 h1)]; exact ite_eq_right hR
      have wq : sixGoalInsideMovesWeight q a b x = (sixGoalInsideMovesRays q a b x).card := by
        unfold sixGoalInsideMovesWeight; rw [R.ea, R.eb, ite_eq_right (not_not.2 hC)]; exact ite_eq_right (M.rat hC)
      rw [wp, wq]
      exact sixGoalInsideMoves_raysLt S.pair S.hx R.ea R.eb R.outEq (fun w hw => by rcases S.out_iff.1 hw with h | h <;> rw [h]; exacts [R.ed, R.ed']) h1 up hvO ht

/-- The potential after a round in which `x` moves with a full view. -/
theorem pot_full (F : SixGoalInsideMovesFull p a b x y d d' (q x)) (hm : q x ≠ p x) : sixGoalInsideMovesPot q a b < sixGoalInsideMovesPot p a b := by
  have W := R.new.weight_le
  rw [R.ea, R.eb] at W
  have wy : sixGoalInsideMovesWeight q a b y ≤ sixGoalInsideMovesWeight p a b y := by
    rcases R.ky with e | Q | G
    · exact R.other.weight_rest e
    · exact (R.other.weight_quiet Q).1
    · exact (R.not_both F G).elim
  rw [R.old.pot, R.new.pot, ite_eq_left (R.full_row F)]
  by_cases hC : OnCirc (p a) (p b) (q x)
  · rw [ite_eq_right (R.full F hm hC)]; have := W.1; omega
  · have h1 := W.2.1 hC
    have h2 : sixGoalInsideMovesWeight p a b x = 11 := by
      unfold sixGoalInsideMovesWeight; rw [ite_eq_right (not_not.2 F.cx)]; exact ite_eq_left (F.land.resolve_left hC)
    split_ifs <;> omega

/-- **The potential goes down in every round with a move**, with exactly two robots outside. -/
theorem pot (hm : q x ≠ p x ∨ q y ≠ p y) : sixGoalInsideMovesPot q a b < sixGoalInsideMovesPot p a b := by
  have pe := R.old.other.pot
  have qe := R.new.other.pot
  by_cases fx : q x ≠ p x ∧ SixGoalInsideMovesFull p a b x y d d' (q x)
  · exact R.pot_full fx.2 fx.1
  by_cases fy : q y ≠ p y ∧ SixGoalInsideMovesFull p a b y x d d' (q y)
  · exact R.other.pot_full fy.2 fy.1
  have kx : q x = p x ∨ SixGoalInsideMovesQuiet p a b x (q x) := or_iff_not_imp_left.2 fun h => (R.kx.resolve_left h).resolve_right fun F => fx ⟨h, F⟩
  have ky : q y = p y ∨ SixGoalInsideMovesQuiet p a b y (q y) := or_iff_not_imp_left.2 fun h => (R.ky.resolve_left h).resolve_right fun F => fy ⟨h, F⟩
  have wx : sixGoalInsideMovesWeight q a b x ≤ sixGoalInsideMovesWeight p a b x := kx.elim R.weight_rest fun Q => (R.weight_quiet Q).1
  have wy : sixGoalInsideMovesWeight q a b y ≤ sixGoalInsideMovesWeight p a b y := ky.elim R.other.weight_rest fun Q => (R.other.weight_quiet Q).1
  have key : sixGoalInsideMovesWeight q a b x < sixGoalInsideMovesWeight p a b x ∨ sixGoalInsideMovesWeight q a b y < sixGoalInsideMovesWeight p a b y := by
    by_contra h
    push Not at h
    have ix : q x ≠ p x → q y ≠ p y ∧ p y 1 < p x 1 := fun hm => ((R.weight_quiet (kx.resolve_left hm)).2).resolve_left (not_lt.2 h.1)
    have iy : q y ≠ p y → q x ≠ p x ∧ p x 1 < p y 1 := fun hm => ((R.other.weight_quiet (ky.resolve_left hm)).2).resolve_left (not_lt.2 h.2)
    rcases hm with hm | hm
    · exact lt_asymm (ix hm).2 (iy (ix hm).1).2
    · exact lt_asymm (iy hm).2 (ix (iy hm).1).2
  have hr : (if SixGoalInsideMovesRow q a b then 12 else 0) ≤ if SixGoalInsideMovesRow p a b then 12 else 0 := by
    by_cases h : SixGoalInsideMovesRow p a b
    · rw [ite_eq_left h]; split_ifs <;> omega
    · rw [ite_eq_right (R.row h), ite_eq_right h]
  omega

end SixGoalInsideMovesStep

end Two


/-! ## Runs with exactly two robots outside -/

section TwoRun

variable {t : ℕ → ℕ}

/-- The rounds in which a robot between the ends moves outside, or leaves the disc. -/
def sixGoalInsideMovesEvents (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => ∃ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) ∧ c (r + 1) j ≠ c r j) ∨ (InDisc (c r a) (c r b) (c r j) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j))

/-- The rounds that start with exactly two robots outside and in which a robot between the ends moves. -/
def sixGoalInsideMovesTwoRounds (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => (sixGoalInsideMovesOutside (c r) a b).card = 2 ∧ ∃ j ∈ fiveQuietInner a b, c (r + 1) j ≠ c r j

theorem sixGoalInsideMoves_countSucc (P : ℕ → Prop) [DecidablePred P] (h : u ≤ T) : ((Finset.Ico u (T + 1)).filter P).card = ((Finset.Ico u T).filter P).card + if P T then 1 else 0 := by
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem fun h => by have := Finset.mem_Ico.1 (Finset.mem_filter.1 h).1; omega
  · rfl

/-- A robot leaves the disc at most once more than it comes in. -/
theorem sixGoalInsideMoves_leaves (c : ℕ → Config n) (a b j : Fin n) (u : ℕ) : ∀ T, u ≤ T →
    ((Finset.Ico u T).filter fun r => InDisc (c r a) (c r b) (c r j) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j)).card + (if InDisc (c T a) (c T b) (c T j) then 1 else 0) ≤
      (sixGoalComeBackIns c a b j u T).card + 1 := by
  intro T hT
  unfold sixGoalComeBackIns
  induction T, hT using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]; split_ifs <;> omega
  | succ T hT ih =>
    rw [sixGoalInsideMoves_countSucc _ hT, sixGoalInsideMoves_countSucc _ hT]
    by_cases h1 : InDisc (c T a) (c T b) (c T j) <;> by_cases h2 : InDisc (c (T + 1) a) (c (T + 1) b) (c (T + 1) j) <;>
      simp only [h1, h2, not_true, not_false_eq_true, and_true, and_false, ite_true, ite_false] at ih ⊢ <;> omega

/-- **At most 408 rounds with a move outside or a way out**, from any start, while the ends rest. -/
theorem sixGoalInsideMoves_events (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (uT : u ≤ T) : (sixGoalInsideMovesEvents c a b u T).card ≤ 408 := by
  have sub : sixGoalInsideMovesEvents c a b u T ⊆ (fiveQuietInner a b).biUnion (fun j => sixGoalComeBackOut c a b j u T) ∪
      (fiveQuietInner a b).biUnion fun j => (Finset.Ico u T).filter fun r => InDisc (c r a) (c r b) (c r j) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j) := fun r h => by
    obtain ⟨h1, j, hj, h2 | h2⟩ := Finset.mem_filter.1 h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, h2.2⟩, h2.1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_biUnion_le.trans (sixGoalInsideMoves_outAll hχ hr four H rest uT)
  have h3 := Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul (fiveQuietInner a b)
    (fun j => ((Finset.Ico u T).filter fun r => InDisc (c r a) (c r b) (c r j) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j)).card) 6 fun j hj => by
      have k1 := sixGoalInsideMoves_leaves c a b j u T uT
      have k2 := sixGoalEveryStart_ins hχ hr four H rest hj
      show Finset.card _ ≤ 6
      omega)
  rw [four] at h3
  simp only [smul_eq_mul] at h3
  omega

/-- The potential is at most `34`. -/
theorem sixGoalInsideMoves_potLe {p : Config n} (hp : Function.Injective p) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) p a b) : sixGoalInsideMovesPot p a b ≤ 34 ∧
    ((sixGoalInsideMovesOutside p a b).card = 2 → ∃ x y d d', SixGoalInsideMovesTwo p a b x y d d') := by
  have key : (sixGoalInsideMovesOutside p a b).card = 2 → ∃ x y d d', SixGoalInsideMovesTwo p a b x y d d' := fun h => by
    obtain ⟨d, d', dd, hO⟩ := Finset.card_eq_two.1 h
    have hD : ((fiveQuietInner a b).filter fun j => InDisc (p a) (p b) (p j)).card = 2 := by
      have := Finset.card_filter_add_card_filter_not (s := fiveQuietInner a b) fun j => InDisc (p a) (p b) (p j)
      rw [four] at this
      unfold sixGoalInsideMovesOutside at h
      omega
    obtain ⟨x, y, xy, hI⟩ := Finset.card_eq_two.1 hD
    have mI : ∀ v, v ∈ ({x, y} : Finset (Fin n)) → v ∈ fiveQuietInner a b ∧ InDisc (p a) (p b) (p v) := fun v hv => by rw [← hI] at hv; exact Finset.mem_filter.1 hv
    have mO : ∀ v, v ∈ ({d, d'} : Finset (Fin n)) → v ∈ fiveQuietInner a b ∧ ¬ InDisc (p a) (p b) (p v) := fun v hv => by rw [← hO] at hv; exact Finset.mem_filter.1 hv
    refine ⟨x, y, d, d', hp, H, (mI x (by simp)).1, (mI y (by simp)).1, (mO d (by simp)).1, (mO d' (by simp)).1, xy, dd, (mI x (by simp)).2, (mI y (by simp)).2, (mO d (by simp)).2, (mO d' (by simp)).2, fun z hz => ?_⟩
    by_cases hz' : InDisc (p a) (p b) (p z)
    · have : z ∈ ({x, y} : Finset (Fin n)) := by rw [← hI]; exact Finset.mem_filter.2 ⟨hz, hz'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    · have : z ∈ ({d, d'} : Finset (Fin n)) := by rw [← hO]; exact Finset.mem_filter.2 ⟨hz, hz'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  refine ⟨?_, key⟩
  by_cases h : (sixGoalInsideMovesOutside p a b).card = 2
  · obtain ⟨x, y, d, d', S⟩ := key h
    exact S.pot_le
  · unfold sixGoalInsideMovesPot; rw [ite_eq_right h]; omega

/-- One round without a move outside and without a way out: the potential does not go up, and it goes down if a robot between the ends moves with exactly two outside. -/
theorem sixGoalInsideMoves_potStep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c r) a b) (H' : Pair (-1) (c (r + 1)) a b)
    (ra : c (r + 1) a = c r a) (rb : c (r + 1) b = c r b) (calm : ∀ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) → c (r + 1) j = c r j) ∧
      (InDisc (c r a) (c r b) (c r j) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j))) :
    sixGoalInsideMovesPot (c (r + 1)) a b ≤ sixGoalInsideMovesPot (c r) a b ∧
      ((sixGoalInsideMovesOutside (c r) a b).card = 2 → (∃ j ∈ fiveQuietInner a b, c (r + 1) j ≠ c r j) → sixGoalInsideMovesPot (c (r + 1)) a b < sixGoalInsideMovesPot (c r) a b) := by
  have hO : sixGoalInsideMovesOutside (c (r + 1)) a b = sixGoalInsideMovesOutside (c r) a b := by
    refine Finset.filter_congr fun j hj => not_congr ⟨fun h => ?_, (calm j hj).2⟩
    by_contra h'
    rw [(calm j hj).1 h', ra, rb] at h
    exact h' h
  by_cases h2 : (sixGoalInsideMovesOutside (c r) a b).card = 2
  swap
  · refine ⟨?_, fun h => absurd h h2⟩
    unfold sixGoalInsideMovesPot; rw [ite_eq_right h2, ite_eq_right (by rw [hO]; exact h2)]
  obtain ⟨x, y, d, d', S⟩ := (sixGoalInsideMoves_potLe (hr.inj r) four H).2 h2
  have e1 := (calm d S.hd).1 S.od
  have e2 := (calm d' S.hd').1 S.od'
  obtain ⟨f, hf, ef⟩ := hr.step r
  have kx := S.kind (col := col) (τ := σ r) hχ hf
  have ky := S.other.kind (col := col) (τ := σ r) hχ hf
  rw [← ef] at kx ky
  have S' : SixGoalInsideMovesTwo (c (r + 1)) a b x y d d' := ⟨hr.inj (r + 1), H', S.hx, S.hy, S.hd, S.hd', S.xy, S.dd, (calm x S.hx).2 S.dx, (calm y S.hy).2 S.dy,
    by rw [e1, ra, rb]; exact S.od, by rw [e2, ra, rb]; exact S.od', S.all⟩
  have R : SixGoalInsideMovesStep (c r) (c (r + 1)) a b x y d d' := ⟨S, S', ra, rb, e1, e2, kx, ky⟩
  by_cases hm : c (r + 1) x ≠ c r x ∨ c (r + 1) y ≠ c r y
  · exact ⟨(R.pot hm).le, fun _ _ => R.pot hm⟩
  · push Not at hm
    have same : c (r + 1) = c r := funext fun j => by
      by_cases ja : j = a
      · rw [ja, ra]
      by_cases jb : j = b
      · rw [jb, rb]
      rcases S.all j (fiveQuiet_inner.2 ⟨ja, jb⟩) with h | h | h | h <;> rw [h]
      exacts [hm.1, hm.2, e1, e2]
    rw [same]
    exact ⟨le_rfl, fun _ ⟨j, _, hj⟩ => absurd rfl hj⟩

/-- **At most 14314 rounds with a move start with exactly two robots outside, or have a move outside or a way out**, from any start, for every choice and all colours, while the ends rest. -/
theorem sixGoalInsideMoves_twoRounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (uT : u ≤ T) : (sixGoalInsideMovesTwoRounds c a b u T ∪ sixGoalInsideMovesEvents c a b u T).card ≤ 14314 := by
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  have key : ∀ t, u ≤ t → t ≤ T → (sixGoalInsideMovesTwoRounds c a b u t \ sixGoalInsideMovesEvents c a b u t).card + sixGoalInsideMovesPot (c t) a b ≤ 34 + 34 * (sixGoalInsideMovesEvents c a b u t).card := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := (sixGoalInsideMoves_potLe (hr.inj u) four H).1
      unfold sixGoalInsideMovesTwoRounds sixGoalInsideMovesEvents
      simp only [Finset.Ico_self, Finset.filter_empty, Finset.sdiff_self, Finset.card_empty]
      omega
    | succ t ht ih =>
      intro tT
      have ih := ih (by omega)
      have p1 := (sixGoalInsideMoves_potLe (hr.inj (t + 1)) four (pr (t + 1) (by omega) tT)).1
      have nI : ∀ P : ℕ → Prop, t ∉ (Finset.Ico u t).filter P := fun P h => by have := Finset.mem_Ico.1 (Finset.mem_filter.1 h).1; omega
      by_cases hE : ∃ j ∈ fiveQuietInner a b, (¬ InDisc (c t a) (c t b) (c t j) ∧ c (t + 1) j ≠ c t j) ∨ (InDisc (c t a) (c t b) (c t j) ∧ ¬ InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j))
      · have e1 : sixGoalInsideMovesEvents c a b u (t + 1) = insert t (sixGoalInsideMovesEvents c a b u t) := by
          unfold sixGoalInsideMovesEvents; rw [← Finset.insert_Ico_right_eq_Ico_add_one ht, Finset.filter_insert, ite_eq_left hE]
        have e2 : sixGoalInsideMovesTwoRounds c a b u (t + 1) \ sixGoalInsideMovesEvents c a b u (t + 1) ⊆ sixGoalInsideMovesTwoRounds c a b u t \ sixGoalInsideMovesEvents c a b u t := fun r h => by
          rw [e1] at h
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
          rw [Finset.mem_insert, not_or] at h2
          obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
          have h5 := Finset.mem_Ico.1 h3
          have h6 := h2.1
          exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h5.1, by omega⟩, h4⟩, h2.2⟩
        have e3 : (sixGoalInsideMovesEvents c a b u (t + 1)).card = (sixGoalInsideMovesEvents c a b u t).card + 1 := by rw [e1]; exact Finset.card_insert_of_notMem (fun h => by have := Finset.mem_Ico.1 (Finset.mem_filter.1 h).1; omega)
        have := Finset.card_le_card e2
        omega
      · have e1 : sixGoalInsideMovesEvents c a b u (t + 1) = sixGoalInsideMovesEvents c a b u t := by
          unfold sixGoalInsideMovesEvents; rw [← Finset.insert_Ico_right_eq_Ico_add_one ht, Finset.filter_insert, ite_eq_right hE]
        push Not at hE
        obtain ⟨ra, rb⟩ := rs t ht (by omega)
        have P := sixGoalInsideMoves_potStep hχ hr four (pr t ht (by omega)) (pr (t + 1) (by omega) tT) ra rb fun j hj => hE j hj
        rw [e1]
        by_cases h2 : (sixGoalInsideMovesOutside (c t) a b).card = 2 ∧ ∃ j ∈ fiveQuietInner a b, c (t + 1) j ≠ c t j
        · have e2 : sixGoalInsideMovesTwoRounds c a b u (t + 1) = insert t (sixGoalInsideMovesTwoRounds c a b u t) := by
            unfold sixGoalInsideMovesTwoRounds; rw [← Finset.insert_Ico_right_eq_Ico_add_one ht, Finset.filter_insert, ite_eq_left h2]
          have e3 : (sixGoalInsideMovesTwoRounds c a b u (t + 1) \ sixGoalInsideMovesEvents c a b u t).card ≤ (sixGoalInsideMovesTwoRounds c a b u t \ sixGoalInsideMovesEvents c a b u t).card + 1 := by
            rw [e2]
            refine (Finset.card_le_card (t := insert t (sixGoalInsideMovesTwoRounds c a b u t \ sixGoalInsideMovesEvents c a b u t)) fun r h => ?_).trans (Finset.card_insert_le _ _)
            obtain ⟨h1, h3⟩ := Finset.mem_sdiff.1 h
            rcases Finset.mem_insert.1 h1 with h | h
            · exact Finset.mem_insert.2 (Or.inl h)
            · exact Finset.mem_insert.2 (Or.inr (Finset.mem_sdiff.2 ⟨h, h3⟩))
          have := P.2 h2.1 h2.2
          omega
        · have e2 : sixGoalInsideMovesTwoRounds c a b u (t + 1) = sixGoalInsideMovesTwoRounds c a b u t := by
            unfold sixGoalInsideMovesTwoRounds; rw [← Finset.insert_Ico_right_eq_Ico_add_one ht, Finset.filter_insert, ite_eq_right h2]
          rw [e2]
          have := P.1
          omega
  have h1 := key T uT le_rfl
  have h2 := sixGoalInsideMoves_events hχ hr four H rest uT
  rw [← Finset.sdiff_union_self_eq_union]
  have h3 := Finset.card_union_le (sixGoalInsideMovesTwoRounds c a b u T \ sixGoalInsideMovesEvents c a b u T) (sixGoalInsideMovesEvents c a b u T)
  omega

/-- **At most 14314 epochs without `Goal3` begin with two or more robots outside**, from any start, for every choice and all colours, while the ends rest. -/
theorem sixGoalInsideMoves_twoOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) :
    ((Finset.range N).filter fun i => ¬ Goal3 n m col (c (t i)) ∧ 2 ≤ (sixGoalInsideMovesOutside (c (t i)) a b).card).card ≤ 14314 := by
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt H; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  refine (sixGoalInsideMoves_count (N := N) (t := t) (S := sixGoalInsideMovesTwoRounds c a b (t 0) (t N) ∪ sixGoalInsideMovesEvents c a b (t 0) (t N)) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    (fun i hi => (hE i hi).1) fun i hi => ?_).trans (sixGoalInsideMoves_twoRounds hχ hr four H rest (mn 0 N (Nat.zero_le _) le_rfl))
  obtain ⟨hi, hG, h2⟩ := Finset.mem_filter.1 hi
  have hi := Finset.mem_range.1 hi
  have t0 := mn 0 i (Nat.zero_le _) hi.le
  have t1 := mn (i + 1) N hi le_rfl
  have t2 := (hE i hi).1
  by_cases h3 : 3 ≤ (sixGoalInsideMovesOutside (c (t i)) a b).card
  · obtain ⟨j, hj, d, hd, h, hh, jd, jh, dh⟩ := Finset.two_lt_card.1 h3
    obtain ⟨hj, oj⟩ := Finset.mem_filter.1 hj
    obtain ⟨hd, od⟩ := Finset.mem_filter.1 hd
    obtain ⟨hh, oh⟩ := Finset.mem_filter.1 hh
    have ri := rest (t i) t0 (by omega)
    obtain ⟨r, r1, r2, z, hz, oz, mz⟩ := sixGoalInsideMoves_three hχ hr four.le (pr _ t0 (by omega)) (fun r a1 a2 => ⟨(rest r (by omega) (by omega)).1.trans ri.1.symm, (rest r (by omega) (by omega)).2.trans ri.2.symm⟩)
      (hE i hi) hj hd hh jd jh dh oj od oh
    exact ⟨r, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, z, hz, Or.inl ⟨oz, mz⟩⟩), r1, r2⟩
  have ex : ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ ∃ j, c (r + 1) j ≠ c r j := sixGoalInsideMoves_busy hχ hr ab (hE i hi) hG
  obtain ⟨r1, r2, j, hj⟩ := Nat.find_spec ex
  have mi := fun r => Nat.find_min ex (m := r)
  generalize Nat.find ex = r at r1 r2 hj mi
  have same : ∀ x, t i ≤ x → x ≤ r → c x = c (t i) := fun x h1 => by
    induction x, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ x h1 ih =>
      intro hx
      have h5 := mi x (by omega)
      push Not at h5
      exact (funext (h5 h1 (by omega))).trans (ih (by omega))
  obtain ⟨ra, rb⟩ := rs r (by omega) (by omega)
  exact ⟨r, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rw [same r r1 le_rfl]; omega, j,
    fiveQuiet_inner.2 ⟨fun h => hj (by rw [h, ra]), fun h => hj (by rw [h, rb])⟩, hj⟩), r1, r2⟩

end TwoRun

/-! ## At most one robot outside: rounds in which every move is quiet -/

section Calm

variable {p q : Config n} {v x y z : Fin n} {t : ℕ → ℕ}

/-- **The light weight of a robot of the disc**: strictly inside `3` and the others in its column; at a rational place of the circle `7`; at another place of the circle the lines that it can still meet on its way up. -/
def sixGoalInsideMovesLight (p : Config n) (a b x : Fin n) : ℕ :=
  if ¬ OnCirc (p a) (p b) (p x) then 3 + (sixGoalInsideMovesShared p a b x).card else if FiveSingleBlindRat (p a) (p b) (p x) then 7 else (sixGoalInsideMovesRays p a b x).card

/-- The robots between the ends that have others between the ends on their level on both sides. -/
def sixGoalInsideMovesFlanked (p : Config n) (a b : Fin n) : Finset (Fin n) :=
  (fiveQuietInner a b).filter fun j => ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0

/-- **The potential with at most one robot outside**: five times the light weights of the robots of the disc, and the flanked robots. -/
def sixGoalInsideMovesSum (p : Config n) (a b : Fin n) : ℕ :=
  if (sixGoalInsideMovesOutside p a b).card ≤ 1 then
    5 * (∑ x ∈ fiveQuietInner a b, if InDisc (p a) (p b) (p x) then sixGoalInsideMovesLight p a b x else 0) + (sixGoalInsideMovesFlanked p a b).card
  else 0

/-- **A calm round**: the ends rest, at most one robot is outside, nobody leaves the disc, and every move is quiet; so nobody outside moves. -/
structure SixGoalInsideMovesCalm (p q : Config n) (a b : Fin n) : Prop where
  inj : Function.Injective p
  pair : Pair (-1) p a b
  ea : q a = p a
  eb : q b = p b
  few : (sixGoalInsideMovesOutside p a b).card ≤ 1
  stay : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j) → InDisc (p a) (p b) (q j)
  move : ∀ j ∈ fiveQuietInner a b, q j = p j ∨ SixGoalInsideMovesQuiet p a b j (q j)

theorem sixGoalInsideMoves_raysLe (p : Config n) (a b x : Fin n) (h : (sixGoalInsideMovesOutside p a b).card ≤ 1) : (sixGoalInsideMovesRays p a b x).card ≤ 2 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product]
  have := Finset.card_le_two (a := a) (b := b); nlinarith

theorem sixGoalInsideMoves_lightLe (four : (fiveQuietInner a b).card = 4) (hx : x ∈ fiveQuietInner a b) (h : (sixGoalInsideMovesOutside p a b).card ≤ 1) : sixGoalInsideMovesLight p a b x ≤ 7 := by
  have h1 := sixGoalInsideMoves_raysLe p a b x h
  have h2 : (sixGoalInsideMovesShared p a b x).card ≤ 3 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_erase_of_mem hx, four])
  unfold sixGoalInsideMovesLight
  split_ifs <;> omega

/-- The potential is at most `144`. -/
theorem sixGoalInsideMoves_sumLe (p : Config n) (four : (fiveQuietInner a b).card = 4) : sixGoalInsideMovesSum p a b ≤ 144 := by
  unfold sixGoalInsideMovesSum
  split_ifs with h
  · have h1 := Finset.sum_le_card_nsmul (fiveQuietInner a b) (fun x => if InDisc (p a) (p b) (p x) then sixGoalInsideMovesLight p a b x else 0) 7 fun x hx => by
      show (if _ then _ else _) ≤ 7
      split_ifs
      · exact sixGoalInsideMoves_lightLe four hx h
      · omega
    have h2 : (sixGoalInsideMovesFlanked p a b).card ≤ 4 := (Finset.card_filter_le _ _).trans four.le
    rw [four, smul_eq_mul] at h1
    omega
  · omega

namespace SixGoalInsideMovesCalm

variable (S : SixGoalInsideMovesCalm p q a b)

include S

theorem still (hj : j ∈ fiveQuietInner a b) (h : ¬ InDisc (p a) (p b) (p j)) : q j = p j := (S.move j hj).resolve_right fun Q => h Q.move.disc

theorem outEq : sixGoalInsideMovesOutside q a b = sixGoalInsideMovesOutside p a b := by
  refine Finset.filter_congr fun j hj => not_congr ?_
  rw [S.ea, S.eb]
  refine ⟨fun h => ?_, S.stay j hj⟩
  by_contra h'
  rw [S.still hj h'] at h
  exact h' h

theorem shared (hx : x ∈ fiveQuietInner a b) : (sixGoalInsideMovesShared q a b x).card ≤ (sixGoalInsideMovesShared p a b x).card :=
  Finset.card_le_card (sixGoalInsideMoves_sharedSub hx fun z hz r hr => by
    rcases S.move z hz with e | Q
    · rw [e, sub_self, abs_zero]; have := abs_pos.2 (sub_ne_zero.2 hr); linarith
    · exact Q.move.short r hr)

/-- The light weight of a robot that rests does not go up. -/
theorem light_rest (hx : x ∈ fiveQuietInner a b) (e : q x = p x) : sixGoalInsideMovesLight q a b x ≤ sixGoalInsideMovesLight p a b x := by
  have hr : sixGoalInsideMovesRays q a b x = sixGoalInsideMovesRays p a b x := by
    unfold sixGoalInsideMovesRays
    rw [S.outEq]
    refine Finset.filter_congr fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hv
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    have e1 := S.still h3 h4
    have e2 : q v.2 = p v.2 := by
      rcases Finset.mem_insert.1 h2 with h | h
      · rw [h, S.ea]
      · rw [Finset.mem_singleton.1 h, S.eb]
    rw [e1, e2, e, S.ea, S.eb]
  have := S.shared hx
  unfold sixGoalInsideMovesLight
  rw [hr, e, S.ea, S.eb]
  split_ifs <;> omega

/-- **The light weight goes down in a quiet move**, or the robot sinks because of a lower robot in its column that moves too, or because it is flanked; it never goes up. -/
theorem light_move (four : (fiveQuietInner a b).card = 4) (hx : x ∈ fiveQuietInner a b) (hm : q x ≠ p x) : sixGoalInsideMovesLight q a b x < sixGoalInsideMovesLight p a b x ∨
    (sixGoalInsideMovesLight q a b x ≤ sixGoalInsideMovesLight p a b x ∧ q x 1 < p x 1 ∧ ((∃ k ∈ fiveQuietInner a b, q k ≠ p k ∧ p k 1 < p x 1) ∨
      ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 1 = p x 1 ∧ p l 1 = p x 1 ∧ p k 0 < p x 0 ∧ p x 0 < p l 0)) := by
  have Q := (S.move x hx).resolve_left hm
  have M := Q.move
  have sh := S.shared hx
  have hO := S.outEq
  have ry := sixGoalInsideMoves_raysLe q a b x (by rw [hO]; exact S.few)
  have irr : OnCirc (p a) (p b) (q x) → sixGoalInsideMovesLight q a b x = (sixGoalInsideMovesRays q a b x).card := fun h => by
    unfold sixGoalInsideMovesLight; rw [S.ea, S.eb, ite_eq_right (not_not.2 h)]; exact ite_eq_right (M.rat h)
  have loo : ¬ OnCirc (p a) (p b) (q x) → sixGoalInsideMovesLight q a b x = 3 + (sixGoalInsideMovesShared q a b x).card := fun h => by
    unfold sixGoalInsideMovesLight; rw [S.ea, S.eb]; exact ite_eq_left h
  rcases M.kind with ⟨h1, h2, h3⟩ | ⟨h1, -, h3, h4⟩
  · have wp : sixGoalInsideMovesLight p a b x = 3 + (sixGoalInsideMovesShared p a b x).card := by unfold sixGoalInsideMovesLight; exact ite_eq_left h1
    by_cases hC : OnCirc (p a) (p b) (q x)
    · left; have := irr hC; omega
    have wq := loo hC
    rcases fiveQuiet_reason S.pair hx (h3.resolve_left hC).1 with ⟨k, hk, kx, -, k0, k1⟩ | ⟨k, hk, l, hl, -, -, k1, l1, k0, l0⟩
    · by_cases ek : q k = p k
      · left
        have : (sixGoalInsideMovesShared q a b x).card < (sixGoalInsideMovesShared p a b x).card := by
          refine lt_of_le_of_ne sh fun h => ?_
          have sub := sixGoalInsideMoves_sharedSub (q := q) hx fun z hz r hr => by
            rcases S.move z hz with e | Q
            · rw [e, sub_self, abs_zero]; have := abs_pos.2 (sub_ne_zero.2 hr); linarith
            · exact Q.move.short r hr
          have h' := Finset.eq_of_subset_of_card_le sub h.ge
          have : k ∈ sixGoalInsideMovesShared q a b x := by rw [h']; exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨kx, hk⟩, k0⟩
          have := (Finset.mem_filter.1 this).2
          rw [ek, k0] at this
          exact M.ne this.symm
        omega
      · exact Or.inr ⟨by omega, h2, Or.inl ⟨k, hk, ek, k1⟩⟩
    · exact Or.inr ⟨by omega, h2, Or.inr ⟨k, hk, l, hl, k1, l1, k0, l0⟩⟩
  · left
    by_cases hR : FiveSingleBlindRat (p a) (p b) (p x)
    · have wp : sixGoalInsideMovesLight p a b x = 7 := by unfold sixGoalInsideMovesLight; rw [ite_eq_right (not_not.2 h1)]; exact ite_eq_left hR
      by_cases hC : OnCirc (p a) (p b) (q x)
      · have := irr hC; omega
      · have := loo hC
        have : (sixGoalInsideMovesShared q a b x).card ≤ 3 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_erase_of_mem hx, four])
        omega
    · obtain ⟨v, vx, sv, hv, ht⟩ := h4.resolve_left hR
      obtain ⟨ca, cb⟩ := fiveQuiet_onEnds S.pair.lev.symm
      have va : v ≠ a := fun h => hv (by rw [h]; exact le_of_eq ca)
      have vb : v ≠ b := fun h => hv (by rw [h]; exact le_of_eq cb)
      have hC : OnCirc (p a) (p b) (q x) := h3.resolve_right fun h => hv (h v vx sv va vb)
      have wp : sixGoalInsideMovesLight p a b x = (sixGoalInsideMovesRays p a b x).card := by
        unfold sixGoalInsideMovesLight; rw [ite_eq_right (not_not.2 h1)]; exact ite_eq_right hR
      rw [wp, irr hC]
      exact sixGoalInsideMoves_raysLt S.pair hx S.ea S.eb hO (fun w hw => S.still (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2) h1 (Q.up h1) (Finset.mem_filter.2 ⟨fiveQuiet_inner.2 ⟨va, vb⟩, hv⟩) ht


/-- **No strict drop of a light weight: then the number of flanked robots goes down.** -/
theorem flanked (four : (fiveQuietInner a b).card = 4) (hm : ∃ j ∈ fiveQuietInner a b, q j ≠ p j)
    (no : ∀ j ∈ fiveQuietInner a b, q j ≠ p j → ¬ sixGoalInsideMovesLight q a b j < sixGoalInsideMovesLight p a b j) : (sixGoalInsideMovesFlanked q a b).card < (sixGoalInsideMovesFlanked p a b).card := by
  obtain ⟨x, hx', low⟩ := Finset.exists_min_image ((fiveQuietInner a b).filter fun j => q j ≠ p j) (fun j => p j 1) (by obtain ⟨j, hj, h⟩ := hm; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩)
  obtain ⟨hx, mx⟩ := Finset.mem_filter.1 hx'
  have low' : ∀ j ∈ fiveQuietInner a b, q j ≠ p j → p x 1 ≤ p j 1 := fun j hj h => low j (Finset.mem_filter.2 ⟨hj, h⟩)
  -- a robot on the level of `x` that moves is flanked
  have fl : ∀ j ∈ fiveQuietInner a b, q j ≠ p j → p j 1 = p x 1 → ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 1 = p x 1 ∧ p l 1 = p x 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0 := fun j hj h e => by
    rcases ((S.light_move four hj h).resolve_left (no j hj h)).2.2 with ⟨k, hk, mk, k1⟩ | h
    · have := low' k hk mk; linarith
    · rwa [e] at h
  obtain ⟨k, hk, l, hl, k1, l1, k0, l0⟩ := fl x hx mx rfl
  have mL : ∀ j, j ∈ (fiveQuietInner a b).filter (fun j => p j 1 = p x 1) ↔ j ∈ fiveQuietInner a b ∧ p j 1 = p x 1 := fun j => Finset.mem_filter
  obtain ⟨g, hg', gmin⟩ := Finset.exists_min_image ((fiveQuietInner a b).filter fun j => p j 1 = p x 1) (fun j => p j 0) ⟨x, (mL x).2 ⟨hx, rfl⟩⟩
  obtain ⟨w, hw', wmax⟩ := Finset.exists_max_image ((fiveQuietInner a b).filter fun j => p j 1 = p x 1) (fun j => p j 0) ⟨x, (mL x).2 ⟨hx, rfl⟩⟩
  obtain ⟨hg, g1⟩ := (mL g).1 hg'
  obtain ⟨hw, w1⟩ := (mL w).1 hw'
  have gx : p g 0 < p x 0 := (gmin k ((mL k).2 ⟨hk, k1⟩)).trans_lt k0
  have xw : p x 0 < p w 0 := l0.trans_le (wmax l ((mL l).2 ⟨hl, l1⟩))
  have rg : q g = p g := by
    by_contra h
    obtain ⟨u, hu, -, -, u1, -, u0, -⟩ := fl g hg h g1
    exact absurd (gmin u ((mL u).2 ⟨hu, u1⟩)) (not_le.2 u0)
  have rw' : q w = p w := by
    by_contra h
    obtain ⟨-, -, u, hu, -, u1, -, u0⟩ := fl w hw h w1
    exact absurd (wmax u ((mL u).2 ⟨hu, u1⟩)) (not_le.2 u0)
  have gx' : g ≠ x := fun h => by rw [h] at gx; exact lt_irrefl _ gx
  have xw' : x ≠ w := fun h => by rw [h] at xw; exact lt_irrefl _ xw
  have gw' : g ≠ w := fun h => by rw [h] at gx; exact lt_asymm gx xw
  -- who is on this level after the round has rested
  have A : ∀ j ∈ fiveQuietInner a b, q j 1 = p x 1 → q j = p j := fun j hj e => by
    by_contra h
    have dn := ((S.light_move four hj h).resolve_left (no j hj h)).2.1
    have jh : p x 1 < p j 1 := by linarith
    have ne : ∀ {u}, p u 1 = p x 1 → u ≠ j := fun {u} h h' => by rw [h'] at h; linarith
    have sg : SeesOpaque p j g := by
      by_contra ns
      obtain ⟨u, hu, uj, ug, B, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair hj)) ns
      obtain ⟨t, t0, t1, -, e1⟩ := B
      have uh : p x 1 < p u 1 := by rw [e1, g1]; nlinarith
      have ne' : ∀ {i}, p i 1 = p x 1 → i ≠ u := fun {i} h h' => by rw [h'] at h; linarith
      exact sixGoalCircle_five four.le hg hx hw hj hu gx' gw' (ne g1) (ne' g1) xw' (ne rfl) (ne' rfl) (ne w1) (ne' w1) uj.symm
    exact ((S.move j hj).resolve_left h).move.lev g (ne g1) sg (g1.trans e.symm)
  -- a flanked robot after the round is on this level
  have B : ∀ j ∈ sixGoalInsideMovesFlanked q a b, j ∈ sixGoalInsideMovesFlanked p a b ∧ q j = p j := fun j hj => by
    obtain ⟨hj, u, hu, v, hv, u1, v1, u0, v0⟩ := Finset.mem_filter.1 hj
    have uj : u ≠ j := fun h => by rw [h] at u0; exact lt_irrefl _ u0
    have jv : j ≠ v := fun h => by rw [h] at v0; exact lt_irrefl _ v0
    have uv : u ≠ v := fun h => by rw [h] at u0; exact lt_asymm u0 v0
    have lj : q j 1 = p x 1 := by
      by_contra h
      have ne : ∀ {i i'}, p i 1 = p x 1 → q i = p i → q i' 1 = q j 1 → i ≠ i' := fun {i i'} h1 h2 h3 h4 => h (by rw [← h3, ← h4, h2, h1])
      exact sixGoalCircle_five four.le hg hw hu hj hv gw' (ne g1 rg u1) (ne g1 rg rfl) (ne g1 rg v1) (ne w1 rw' u1) (ne w1 rw' rfl) (ne w1 rw' v1) uj uv jv
    have ej := A j hj lj
    have eu := A u hu (u1.trans lj)
    have ev := A v hv (v1.trans lj)
    rw [ej, eu] at u1 u0
    rw [ej, ev] at v1 v0
    exact ⟨Finset.mem_filter.2 ⟨hj, u, hu, v, hv, u1, v1, u0, v0⟩, ej⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => (B j hj).1, fun h => ?_⟩)
  have : x ∈ sixGoalInsideMovesFlanked q a b := by rw [h]; exact Finset.mem_filter.2 ⟨hx, k, hk, l, hl, k1, l1, k0, l0⟩
  exact mx (B x this).2

/-- **The potential goes down in every calm round with a move.** -/
theorem sum (four : (fiveQuietInner a b).card = 4) (hm : ∃ j ∈ fiveQuietInner a b, q j ≠ p j) : sixGoalInsideMovesSum q a b < sixGoalInsideMovesSum p a b := by
  have hd : ∀ j ∈ fiveQuietInner a b, (InDisc (q a) (q b) (q j) ↔ InDisc (p a) (p b) (p j)) := fun j hj => by
    rw [S.ea, S.eb]
    refine ⟨fun h => ?_, S.stay j hj⟩
    by_contra h'
    rw [S.still hj h'] at h
    exact h' h
  have le : ∀ j ∈ fiveQuietInner a b, (if InDisc (q a) (q b) (q j) then sixGoalInsideMovesLight q a b j else 0) ≤ if InDisc (p a) (p b) (p j) then sixGoalInsideMovesLight p a b j else 0 := fun j hj => by
    by_cases h : InDisc (p a) (p b) (p j)
    · rw [ite_eq_left h, ite_eq_left ((hd j hj).2 h)]
      by_cases e : q j = p j
      · exact S.light_rest hj e
      · exact (S.light_move four hj e).elim le_of_lt And.left
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hd j hj).1 h')]
  have hF : (sixGoalInsideMovesFlanked q a b).card ≤ 4 := (Finset.card_filter_le _ _).trans four.le
  unfold sixGoalInsideMovesSum
  rw [S.outEq, ite_eq_left S.few, ite_eq_left S.few]
  by_cases no : ∀ j ∈ fiveQuietInner a b, q j ≠ p j → ¬ sixGoalInsideMovesLight q a b j < sixGoalInsideMovesLight p a b j
  · have h1 := S.flanked four hm no
    have h2 := Finset.sum_le_sum le
    omega
  · push Not at no
    obtain ⟨j, hj, mj, lt⟩ := no
    have D := ((S.move j hj).resolve_left mj).move.disc
    have h2 := Finset.sum_lt_sum le ⟨j, hj, by rw [ite_eq_left D, ite_eq_left ((hd j hj).2 D)]; exact lt⟩
    omega

end SixGoalInsideMovesCalm

/-- **An odd move** of a robot `j` of the disc: it sees neither end; or it is on the circle, somebody is outside, and all that `j` sees between the ends is on the circle. -/
def SixGoalInsideMovesOdd (p q : Config n) (a b j : Fin n) : Prop :=
  j ∈ fiveQuietInner a b ∧ InDisc (p a) (p b) (p j) ∧ q j ≠ p j ∧ ((¬ SeesOpaque p j a ∧ ¬ SeesOpaque p j b) ∨
    (OnCirc (p a) (p b) (p j) ∧ (∃ d ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p d)) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)))

/-- The rounds that start with at most one robot outside and have an odd move. -/
def sixGoalInsideMovesOddRounds (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => (sixGoalInsideMovesOutside (c r) a b).card ≤ 1 ∧ ∃ j, SixGoalInsideMovesOdd (c r) (c (r + 1)) a b j

/-- **A round without an odd move, without a move outside and without a way out is calm**, if it starts before `Goal3` with at most one robot outside. -/
theorem sixGoalInsideMoves_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (ra : c (r + 1) a = c r a) (rb : c (r + 1) b = c r b) (hG : ¬ Goal3 n m col (c r))
    (few : (sixGoalInsideMovesOutside (c r) a b).card ≤ 1) (noOdd : ∀ j, ¬ SixGoalInsideMovesOdd (c r) (c (r + 1)) a b j)
    (calm : ∀ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) → c (r + 1) j = c r j) ∧
      (InDisc (c r a) (c r b) (c r j) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j))) : SixGoalInsideMovesCalm (c r) (c (r + 1)) a b := by
  refine ⟨hr.inj r, H, ra, rb, few, fun j hj h => by have := (calm j hj).2 h; rwa [ra, rb] at this, fun j hj => ?_⟩
  by_cases hm : c (r + 1) j = c r j
  · exact Or.inl hm
  right
  have D : InDisc (c r a) (c r b) (c r j) := by by_contra h; exact hm ((calm j hj).1 h)
  have no := noOdd j
  unfold SixGoalInsideMovesOdd at no
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have so : SeesOpaque (c r) j a ∨ SeesOpaque (c r) j b := by
    by_contra h
    push Not at h
    exact no ⟨hj, D, hm, Or.inl h⟩
  have hw : OnCirc (c r a) (c r b) (c r j) → ∃ k ∈ fiveQuietInner a b, k ≠ j ∧ SeesOpaque (c r) j k ∧ ¬ OnCirc (c r a) (c r b) (c r k) := fun hC => by
    by_cases hd : ∃ d ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r d)
    · by_contra h
      push Not at h
      exact no ⟨hj, D, hm, Or.inr ⟨hC, hd, h⟩⟩
    · push Not at hd
      obtain ⟨v, hv, nv⟩ := fiveQuiet_somebody H hd hG
      obtain ⟨w, hw, wj, sw⟩ := sixGoalReturns_seesLoose (hr.inj r) H D (v := v) ⟨fiveQuiet_inner.1 hv, hd v hv, nv⟩ fun h => nv (h ▸ hC)
      exact ⟨w, fiveQuiet_inner.2 hw.1, wj, sw, hw.2.2⟩
  obtain ⟨f, hf, ef⟩ := hr.step r
  rw [ef] at hm ⊢
  obtain ⟨sa, sb, M⟩ := fiveQuiet_move hχ (hr.inj r) H hf ja jb so (fun hC => by
    obtain ⟨k, k1, k2, k3, k4⟩ := hw hC
    exact ⟨k, k2, (fiveQuiet_inner.1 k1).1, (fiveQuiet_inner.1 k1).2, k3, k4⟩) hm
  exact ⟨sa, sb, M, fun hC => fiveHidden_up hχ (hr.inj r) H hf hj sa sb hC hm (hw hC)⟩

/-- **An epoch before `Goal3` that starts with at most one robot outside and has no odd move, no move outside and no way out lowers the potential**, while the ends rest. -/
theorem sixGoalInsideMoves_epochDrop (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b)
    (hE : RoundEpoch σ u T) (hG : ∀ r, u ≤ r → r < T → ¬ Goal3 n m col (c r)) (few : (sixGoalInsideMovesOutside (c u) a b).card ≤ 1)
    (noE : ∀ r, u ≤ r → r < T → r ∉ sixGoalInsideMovesEvents c a b u T) (noO : ∀ r, u ≤ r → r < T → r ∉ sixGoalInsideMovesOddRounds c a b u T) :
    sixGoalInsideMovesSum (c T) a b < sixGoalInsideMovesSum (c u) a b := by
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt H; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  have uT : u < T := by obtain ⟨x, x1, x2, -⟩ := hE.2 a; omega
  have calm : ∀ r, u ≤ r → r < T → (sixGoalInsideMovesOutside (c r) a b).card ≤ 1 → SixGoalInsideMovesCalm (c r) (c (r + 1)) a b := fun r h1 h2 h3 => by
    obtain ⟨ra, rb⟩ := rs r h1 h2
    refine sixGoalInsideMoves_calm hχ hr (pr r h1 h2.le) ra rb (hG r h1 h2) h3 (fun j hj => noO r h1 h2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3, j, hj⟩)) fun j hj => ?_
    have h4 := noE r h1 h2
    constructor
    · intro o
      by_contra h
      exact h4 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, j, hj, Or.inl ⟨o, h⟩⟩)
    · intro o
      by_contra h
      exact h4 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, j, hj, Or.inr ⟨o, h⟩⟩)
  have one : ∀ r, u ≤ r → r < T → (sixGoalInsideMovesOutside (c r) a b).card ≤ 1 → (sixGoalInsideMovesOutside (c (r + 1)) a b).card ≤ 1 ∧ sixGoalInsideMovesSum (c (r + 1)) a b ≤ sixGoalInsideMovesSum (c r) a b ∧
      ((∃ j, c (r + 1) j ≠ c r j) → sixGoalInsideMovesSum (c (r + 1)) a b < sixGoalInsideMovesSum (c r) a b) := fun r h1 h2 h3 => by
    have C := calm r h1 h2 h3
    have dr : (∃ j, c (r + 1) j ≠ c r j) → sixGoalInsideMovesSum (c (r + 1)) a b < sixGoalInsideMovesSum (c r) a b := fun ⟨j, hj⟩ =>
      C.sum four ⟨j, fiveQuiet_inner.2 ⟨fun h => hj (by rw [h, C.ea]), fun h => hj (by rw [h, C.eb])⟩, hj⟩
    refine ⟨by rw [C.outEq]; exact h3, ?_, dr⟩
    by_cases h : ∃ j, c (r + 1) j ≠ c r j
    · exact (dr h).le
    · push Not at h
      rw [funext h]
  obtain ⟨r0, r1, r2, mv⟩ := sixGoalInsideMoves_busy hχ hr ab hE (hG u le_rfl uT)
  have key : ∀ r, u ≤ r → r ≤ T → (sixGoalInsideMovesOutside (c r) a b).card ≤ 1 ∧ sixGoalInsideMovesSum (c r) a b ≤ sixGoalInsideMovesSum (c u) a b ∧
      (r0 < r → sixGoalInsideMovesSum (c r) a b < sixGoalInsideMovesSum (c u) a b) := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨few, le_rfl, fun h => by omega⟩
    | succ r h1 ih =>
      intro h2
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨o1, o2, o3⟩ := one r h1 (by omega) i1
      refine ⟨o1, o2.trans i2, fun h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact o2.trans_lt (i3 h)
      · rw [h] at mv; exact (o3 mv).trans_le i2
  exact (key T uT.le le_rfl).2.2 r2

/-- **The epochs before `Goal3` are at most a constant and a constant times the epochs with an odd move**, from any start, for every choice and all colours: the ends rest in `N` epochs in a row, and `Goal3` does not hold in them. -/
theorem sixGoalInsideMoves_oddAccount (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) :
    N ≤ 73618 + 145 * ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card := by
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  obtain ⟨pr, -⟩ := sixGoalComeBack_window hχ hr H rest
  let E : ℕ → Prop := fun i => ∃ r ∈ sixGoalInsideMovesEvents c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)
  let O : ℕ → Prop := fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)
  let B : ℕ → Prop := fun i => 2 ≤ (sixGoalInsideMovesOutside (c (t i)) a b).card
  let G : ℕ → Prop := fun i => ¬ E i ∧ ¬ O i ∧ ¬ B i
  have cE : ((Finset.range N).filter E).card ≤ 408 := (sixGoalInsideMoves_count (N := N) (t := t) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1) (fun i hi => (hE i hi).1) fun i hi => (Finset.mem_filter.1 hi).2).trans
    (sixGoalInsideMoves_events hχ hr four H rest (mn 0 N (Nat.zero_le _) le_rfl))
  have cB : ((Finset.range N).filter B).card ≤ 14314 := by
    refine (Finset.card_le_card fun i hi => ?_).trans (sixGoalInsideMoves_twoOut hχ hr four hE H rest)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have h3 := Finset.mem_range.1 h1
    have h4 : t i < t (i + 1) := by obtain ⟨x, x1, x2, -⟩ := (hE i h3).2 a; omega
    exact Finset.mem_filter.2 ⟨h1, hG _ (mn 0 i (Nat.zero_le _) h3.le) (h4.trans_le (mn (i + 1) N h3 le_rfl)), h2⟩
  -- one epoch
  have step : ∀ i, i < N → ¬ E i → (B i → sixGoalInsideMovesSum (c (t (i + 1))) a b = 0) ∧ (¬ O i → ¬ B i → sixGoalInsideMovesSum (c (t (i + 1))) a b < sixGoalInsideMovesSum (c (t i)) a b) := fun i hi nE => by
    have t0 := mn 0 i (Nat.zero_le _) hi.le
    have t1 := mn (i + 1) N hi le_rfl
    have t2 := (hE i hi).1
    have ri := rest (t i) t0 (by omega)
    have rest' : ∀ r, t i ≤ r → r ≤ t (i + 1) → c r a = c (t i) a ∧ c r b = c (t i) b := fun r a1 a2 => ⟨(rest r (by omega) (by omega)).1.trans ri.1.symm, (rest r (by omega) (by omega)).2.trans ri.2.symm⟩
    have sub : ∀ (P : ℕ → Prop) [DecidablePred P] r, r ∈ (Finset.Ico (t i) (t (i + 1))).filter P → r ∈ (Finset.Ico (t 0) (t N)).filter P := fun P _ r h => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      have h3 := Finset.mem_Ico.1 h1
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h2⟩
    have noE : ∀ r, t i ≤ r → r < t (i + 1) → r ∉ sixGoalInsideMovesEvents c a b (t i) (t (i + 1)) := fun r h1 h2 h => nE ⟨r, sub _ r h, h1, h2⟩
    refine ⟨fun hB => ?_, fun nO nB => ?_⟩
    · have same : ∀ r, t i ≤ r → r ≤ t (i + 1) → sixGoalInsideMovesOutside (c r) a b = sixGoalInsideMovesOutside (c (t i)) a b := fun r h1 => by
        induction r, h1 using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ r h1 ih =>
          intro h2
          rw [← ih (by omega)]
          have h4 := noE r h1 (by omega)
          have ea := (rest' (r + 1) (by omega) h2).1.trans (rest' r h1 (by omega)).1.symm
          have eb := (rest' (r + 1) (by omega) h2).2.trans (rest' r h1 (by omega)).2.symm
          refine Finset.filter_congr fun j hj => not_congr ⟨fun h => ?_, fun h => ?_⟩
          · by_contra o
            have e : c (r + 1) j = c r j := by
              by_contra h'
              exact h4 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, j, hj, Or.inl ⟨o, h'⟩⟩)
            rw [e, ea, eb] at h
            exact o h
          · by_contra h'
            exact h4 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, j, hj, Or.inr ⟨h, h'⟩⟩)
      unfold sixGoalInsideMovesSum
      rw [same _ t2 le_rfl]
      exact ite_eq_right (by have : 2 ≤ _ := hB; omega)
    · exact sixGoalInsideMoves_epochDrop hχ hr four (pr _ t0 (by omega)) rest' (hE i hi) (fun r h1 h2 => hG r (by omega) (by omega)) (by have : ¬ 2 ≤ _ := nB; omega) noE
        fun r h1 h2 h => nO ⟨r, sub _ r h, h1, h2⟩
  have cnt : ∀ (P : ℕ → Prop) [DecidablePred P] i, ((Finset.range (i + 1)).filter P).card = ((Finset.range i).filter P).card + if P i then 1 else 0 := fun P _ i => by
    have := sixGoalInsideMoves_countSucc P (Nat.zero_le i); rwa [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at this
  have key : ∀ i, i ≤ N → ((Finset.range i).filter G).card + sixGoalInsideMovesSum (c (t i)) a b ≤ 144 + 144 * (((Finset.range i).filter E).card + ((Finset.range i).filter O).card) := fun i => by
    induction i with
    | zero => intro _; have := sixGoalInsideMoves_sumLe (c (t 0)) four; simpa using this
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have s1 := sixGoalInsideMoves_sumLe (c (t (i + 1))) four
      rw [cnt G, cnt E, cnt O]
      by_cases hEi : E i
      · have nG : ¬ G i := fun h => h.1 hEi
        rw [ite_eq_right nG, ite_eq_left hEi]; split_ifs <;> omega
      by_cases hOi : O i
      · have nG : ¬ G i := fun h => h.2.1 hOi
        rw [ite_eq_right nG, ite_eq_left hOi, ite_eq_right hEi]; omega
      obtain ⟨s2, s3⟩ := step i (by omega) hEi
      by_cases hBi : B i
      · have nG : ¬ G i := fun h => h.2.2 hBi
        rw [ite_eq_right nG, ite_eq_right hEi, ite_eq_right hOi, s2 hBi]; omega
      · have yG : G i := ⟨hEi, hOi, hBi⟩
        have := s3 hOi hBi
        rw [ite_eq_left yG, ite_eq_right hEi, ite_eq_right hOi]; omega
  have h1 := key N le_rfl
  have cover : Finset.range N ⊆ (Finset.range N).filter G ∪ ((Finset.range N).filter E ∪ ((Finset.range N).filter O ∪ (Finset.range N).filter B)) := fun i hi => by
    simp only [Finset.mem_union, Finset.mem_filter, hi, true_and]
    by_cases h1 : E i
    · exact Or.inr (Or.inl h1)
    by_cases h2 : O i
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : B i
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inl ⟨h1, h2, h3⟩
  have h2 := Finset.card_le_card cover
  rw [Finset.card_range] at h2
  have h3 := Finset.card_union_le ((Finset.range N).filter G) ((Finset.range N).filter E ∪ ((Finset.range N).filter O ∪ (Finset.range N).filter B))
  have h4 := Finset.card_union_le ((Finset.range N).filter E) ((Finset.range N).filter O ∪ (Finset.range N).filter B)
  have h5 := Finset.card_union_le ((Finset.range N).filter O) ((Finset.range N).filter B)
  show N ≤ 73618 + 145 * ((Finset.range N).filter O).card
  omega

end Calm

/-! ## Nobody outside: the geometry of a blind move -/

section BlindGeometry

variable {A B X K R Y Z E F : P} {t o : ℝ}

/-- **Along the circle of the view one lands strictly inside.**  `X` is in the disc over `A`, `B`, `R` is between `X` and `B`, `K` is level with `R`, and `X` is on the circle over `K`, `R`: every other place `Y` of this
circle on the side of `X` from `R` is strictly inside the disc over `A`, `B`. -/
theorem sixGoalInsideMoves_strict (hl : A 1 = B 1) (D : InDisc A B X) (t0 : 0 < t) (t1 : t < 1) (r0 : R 0 = X 0 + t * (B 0 - X 0)) (r1 : R 1 = X 1 + t * (B 1 - X 1)) (lev : K 1 = R 1)
    (cx : OnCirc K R X) (cy : OnCirc K R Y) (side : (Y 0 - X 0) * (B 0 - X 0) ≤ (R 0 - X 0) * (B 0 - X 0)) (b0 : B 0 ≠ X 0) (ne : Y ≠ X) : InDisc A B Y ∧ ¬ OnCirc A B Y := by
  rw [sixGoalInside_discIff hl] at D
  rw [sixGoalInside_circIff lev] at cx cy
  rw [sixGoalInside_discIff hl, sixGoalInside_circIff hl]
  suffices h : (Y 0 - A 0) * (Y 0 - B 0) + (Y 1 - A 1) ^ 2 < 0 from ⟨h.le, h.ne⟩
  rw [lev, r1] at cx cy
  rw [r0] at cx cy side
  rw [← hl] at cx cy
  obtain ⟨a, ha⟩ : ∃ a, a = A 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = K 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = A 1 - X 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Y 0 - X 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Y 1 - X 1 := ⟨_, rfl⟩
  have hb0 : b ≠ 0 := fun h => b0 (by linarith)
  have b2 : 0 < b ^ 2 := by positivity
  have h3 : k * b + t * H ^ 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_left t0.ne'
    rw [hk, hb, hH]; linear_combination cx
  have h2 : x ^ 2 + y ^ 2 - x * (k + t * b) - 2 * y * t * H = 0 := by
    have : t * (k * b + t * H ^ 2) = 0 := by rw [h3, mul_zero]
    rw [hk, hb, hH] at this
    rw [hx, hy, hk, hb, hH]; linear_combination cy - this
  have D' : a * b + H ^ 2 ≤ 0 := by rw [ha, hb, hH]; linarith
  have s' : x * b ≤ t * b ^ 2 := by rw [hx, hb]; linarith
  have N : 0 < x ^ 2 + y ^ 2 := by
    by_contra h
    have x2 : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
    have y2 : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
    exact ne (P_ext (by linarith [pow_eq_zero_iff two_ne_zero |>.1 x2]) (by linarith [pow_eq_zero_iff two_ne_zero |>.1 y2]))
  have key : b ^ 2 * t * ((x - a) * (x - b) + (y - H) ^ 2) = -((1 - t) * (b ^ 2 * (x ^ 2 + y ^ 2))) + t * ((a * b + H ^ 2) * (b ^ 2 - x * b)) := by
    linear_combination b ^ 2 * h2 + x * b * h3
  have p1 : 0 < (1 - t) * (b ^ 2 * (x ^ 2 + y ^ 2)) := mul_pos (by linarith) (mul_pos b2 N)
  have p2 : t * ((a * b + H ^ 2) * (b ^ 2 - x * b)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t0.le (mul_nonpos_of_nonpos_of_nonneg D' (by have := mul_pos (sub_pos.2 t1) b2; linarith))
  have p3 : b ^ 2 * t * ((x - a) * (x - b) + (y - H) ^ 2) < 0 := by rw [key]; linarith
  have p4 := neg_of_mul_neg_right p3 (mul_pos b2 t0).le
  rw [hx, ha, hb, hy, hH] at p4
  calc _ = _ := by ring
    _ < 0 := p4

theorem sixGoalInsideMoves_circSwap (lev : K 1 = R 1) (h : OnCirc K R X) : OnCirc R K X := (fiveEndlessRun_circ_swap lev).1 h

/-- A line through an end of the circle, not level, meets the lower half in one place only. -/
theorem sixGoalInsideMoves_second (lev : K 1 = R 1) (hE : E 1 ≠ K 1) (cX : OnCirc K R X) (cY : OnCirc K R Y) (x1 : X 1 < K 1) (y1 : Y 1 < K 1) (tX : turn E K X = 0) (tY : turn E K Y = 0) : X = Y :=
  sixGoalInside_second lev.symm hE (sixGoalInsideMoves_circSwap lev cX) (sixGoalInsideMoves_circSwap lev cY) (by rw [← lev]; exact x1) (by rw [← lev]; exact y1) tX tY

/-- The lower half of the circle has one place in each column. -/
theorem sixGoalInsideMoves_sameCol (lev : K 1 = R 1) (cX : OnCirc K R X) (cY : OnCirc K R Y) (x1 : X 1 < K 1) (y1 : Y 1 < K 1) (h : X 0 = Y 0) : X = Y := by
  rw [sixGoalInside_circIff lev] at cX cY
  rw [h] at cX
  refine P_ext h ?_
  have h1 : (X 1 - Y 1) * (X 1 + Y 1 - 2 * K 1) = 0 := by linear_combination cX - cY
  rcases mul_eq_zero.1 h1 with h | h <;> linarith

/-- The lower half of the circle is strictly between the columns of its ends. -/
theorem sixGoalInsideMoves_cols (ho : o = 1 ∨ o = -1) (lev : K 1 = R 1) (cX : OnCirc K R X) (x1 : X 1 < K 1) (kr : o * R 0 < o * K 0) : o * R 0 < o * X 0 ∧ o * X 0 < o * K 0 := by
  rw [sixGoalInside_circIff lev] at cX
  have h1 : 0 < (X 1 - K 1) ^ 2 := by have : X 1 - K 1 ≠ 0 := by linarith
                                      positivity
  rcases ho with rfl | rfl <;> constructor <;> by_contra h <;> push Not at h <;> nlinarith

/-- **The two lines of a robot that passes another one on the circle.**  `X`, `Y`, `Z` are on the lower half of the circle over `K`, `R`; `E`, `K`, `X` and `F`, `X`, `Z` and `F`, `R`, `Y` and `E`, `Z`, `Y` are on lines, `E` and
`F` level and higher.  Then `X = Y`, or `Z` is the lowest place of the circle. -/
theorem sixGoalInsideMoves_cross (hl : E 1 = F 1) (lev : K 1 = R 1) (up : K 1 < E 1) (cX : OnCirc K R X) (cY : OnCirc K R Y) (cZ : OnCirc K R Z) (xz : X 1 < Z 1) (zk : Z 1 < K 1) (yk : Y 1 < K 1) (yz : Y ≠ Z)
    (h1 : turn E K X = 0) (h2 : turn F X Z = 0) (h3 : turn F R Y = 0) (h4 : turn E Z Y = 0) : X = Y := by
  rw [sixGoalInside_circIff lev] at cX cY cZ
  unfold turn at h1 h2 h3 h4
  rw [← hl] at h2 h3
  rw [← lev] at h3
  obtain ⟨r, hr⟩ : ∃ r, r = R 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = E 1 - K 1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = E 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = F 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨xp, hxp⟩ : ∃ x, x = X 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨xy, hxy⟩ : ∃ x, x = X 1 - K 1 := ⟨_, rfl⟩
  obtain ⟨yp, hyp⟩ : ∃ x, x = Y 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ x, x = Y 1 - K 1 := ⟨_, rfl⟩
  obtain ⟨zp, hzp⟩ : ∃ x, x = Z 0 - K 0 := ⟨_, rfl⟩
  obtain ⟨zy, hzy⟩ : ∃ x, x = Z 1 - K 1 := ⟨_, rfl⟩
  have H0 : 0 < H := by linarith
  have x0 : xy < 0 := by linarith
  have y0 : yy < 0 := by linarith
  have z0 : zy < 0 := by linarith
  have xz' : xy < zy := by linarith
  have c1 : xp * (xp - r) + xy ^ 2 = 0 := by rw [hxp, hxy, hr]; linear_combination cX
  have c2 : yp * (yp - r) + yy ^ 2 = 0 := by rw [hyp, hyy, hr]; linear_combination cY
  have c3 : zp * (zp - r) + zy ^ 2 = 0 := by rw [hzp, hzy, hr]; linear_combination cZ
  have k1 : g * xy = H * xp := by rw [hg, hxy, hH, hxp]; linear_combination -h1
  have k2 : (f - xp) * (zy - xy) = (H - xy) * (zp - xp) := by rw [hf, hxp, hzy, hxy, hH, hzp]; linear_combination -h2
  have k3 : (f - r) * yy = H * (yp - r) := by rw [hf, hr, hyy, hH, hyp]; linear_combination -h3
  have k4 : (g - yp) * (zy - yy) = (H - yy) * (zp - yp) := by rw [hg, hyp, hzy, hyy, hH, hzp]; linear_combination h4
  clear h1 h2 h3 h4 cX cY cZ
  obtain ⟨a, ea⟩ : ∃ a, a = xp / xy := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ a, a = yp / yy := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ a, a = zp / zy := ⟨_, rfl⟩
  have ea' : xp = a * xy := by rw [ea, div_mul_cancel₀ _ x0.ne]
  have ed' : yp = d * yy := by rw [ed, div_mul_cancel₀ _ y0.ne]
  have eb' : zp = b * zy := by rw [eb, div_mul_cancel₀ _ z0.ne]
  have q : ∀ c y : ℝ, y < 0 → (c * y) * (c * y - r) + y ^ 2 = 0 → y * (c ^ 2 + 1) = r * c := fun c y hy h => by
    refine mul_left_cancel₀ hy.ne ?_; linear_combination h
  rw [ea'] at c1 k1 k2
  rw [ed'] at c2 k3 k4
  rw [eb'] at c3 k2 k4
  have q1 := q a xy x0 c1
  have q2 := q d yy y0 c2
  have q3 := q b zy z0 c3
  have g1 : g = H * a := mul_right_cancel₀ x0.ne (by linear_combination k1)
  have f1 : d * (f - r) = -H := by
    have h : yy * (d * (d * yy - r) + yy) = 0 := by linear_combination c2
    have h := (mul_eq_zero.1 h).resolve_left y0.ne
    exact mul_right_cancel₀ y0.ne (by linear_combination d * k3 + H * h)
  -- the chord through two places of the circle
  have L : ∀ c c' y : ℝ, y * (c ^ 2 + 1) = r * c → (c ^ 2 + 1) * (c * y * (c * c' - 1) + y * (c + c') - r * c * c') = 0 := fun c c' y h => by linear_combination (c * (c * c' - 1) + (c + c')) * h
  have L' : ∀ c c' y : ℝ, y * (c ^ 2 + 1) = r * c → c * y * (c * c' - 1) + y * (c + c') - r * c * c' = 0 := fun c c' y h => (mul_eq_zero.1 (L c c' y h)).resolve_left (by positivity)
  have u1 := L' a b xy q1
  have u2 := L' b a zy q3
  have u3 := L' d b yy q2
  have u4 := L' b d zy q3
  have v1 : f * (a * b - 1) + H * (a + b) - r * a * b = 0 := by
    refine (mul_eq_zero.1 (?_ : (zy - xy) * _ = 0)).resolve_left (by linarith)
    linear_combination (a * b - 1) * k2 + (H - xy) * u2 + (zy - H) * u1
  have zyy : zy - yy ≠ 0 := fun h => by
    rw [h, mul_zero] at k4
    have h5 := (mul_eq_zero.1 k4.symm).resolve_left (by linarith)
    have h6 : zy = yy := by linarith
    rw [h6] at h5
    have h7 : zp = yp := by rw [eb', ed', h6]; linarith
    exact yz (P_ext (by linarith) (by linarith))
  have v2 : g * (b * d - 1) + H * (b + d) - r * b * d = 0 := by
    refine (mul_eq_zero.1 (?_ : (zy - yy) * _ = 0)).resolve_left zyy
    linear_combination (b * d - 1) * k4 + (H - yy) * u4 + (zy - H) * u3
  have w : H * ((d - a) * (b ^ 2 - 1)) = 0 := by
    rw [g1] at v2
    linear_combination b * d * v1 - b * (a * b - 1) * f1 - v2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 w).resolve_left H0.ne') with h | h
  · have h' : d = a := by linarith
    have e1 : xy = yy := mul_right_cancel₀ (show a ^ 2 + 1 ≠ 0 by positivity) (by rw [q1]; rw [h'] at q2; exact q2.symm)
    refine P_ext ?_ (by linarith)
    have : xp = yp := by rw [ea', ed', e1, h']
    linarith
  · exfalso
    have h' : b ^ 2 = 1 := by linarith
    have z2 : 4 * zy ^ 2 = r ^ 2 := by
      have : 2 * zy = r * b := by rw [h'] at q3; linarith
      calc 4 * zy ^ 2 = (2 * zy) ^ 2 := by ring
        _ = r ^ 2 := by rw [this, mul_pow, h', mul_one]
    have z3 : 4 * xy ^ 2 = r ^ 2 - (2 * (a * xy) - r) ^ 2 := by linear_combination 4 * c1
    have z4 : 0 < (zy - xy) * (-xy - zy) := mul_pos (by linarith) (by linarith)
    have z5 : (zy - xy) * (-xy - zy) = xy ^ 2 - zy ^ 2 := by ring
    linarith [sq_nonneg (2 * (a * xy) - r)]

end BlindGeometry

/-! ## Nobody outside: one blind move, for every choice -/

section BlindView

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h' v w x y z K R : Fin n} {X : P}

/-- **What a robot does that has somebody in sight on its left, on its right and above it**, more than in `sixGoalCircle_view`: from off the circle over the ends of its view it goes to this circle, or it has a reason to sink;
from this circle it leaves it only at a rational place, if somebody in sight is not on it. -/
theorem sixGoalInsideMoves_view (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z)
    (hL : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 0 < p z 0) (hR : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 0 < p y 0) (hU : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 1 < p y 1)
    (hm : step5 χ n m col τ s p z ≠ p z) : ∃ l r, (∀ y, y ≠ z → SeesOpaque p z y → p l 0 < p y 0 ∨ (p y 0 = p l 0 ∧ p l 1 ≤ p y 1)) ∧ (∀ y, y ≠ z → SeesOpaque p z y → p y 0 < p r 0 ∨ (p y 0 = p r 0 ∧ p r 1 ≤ p y 1)) ∧
      l ≠ z ∧ r ≠ z ∧ SeesOpaque p z l ∧ SeesOpaque p z r ∧ p l 1 = p r 1 ∧
      (p z 1 < p l 1 → (¬ OnCirc (p l) (p r) (p z) → OnCirc (p l) (p r) (step5 χ n m col τ s p z) ∨ FiveQuietReason p z) ∧
        (OnCirc (p l) (p r) (p z) → (∃ w, w ≠ z ∧ w ≠ l ∧ w ≠ r ∧ SeesOpaque p z w ∧ ¬ OnCirc (p l) (p r) (p w)) → ¬ OnCirc (p l) (p r) (step5 χ n m col τ s p z) → FiveSingleBlindRat (p l) (p r) (p z))) := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by
    rw [e1]; exact Program.flip_flip (hs z) _
  have hne : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) ≠ fl (s z) p z := fun h => hm (by rw [e1, h]; exact Program.flip_flip (hs z) _)
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have hT := fivePairRounds_mid (col := col) (hs z) hp n1 n2
  have k0 : ∀ i, fl (s z) p i = Program.flip (s z) (p i) := fun i => rfl
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  have sabs : |s z| = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  obtain ⟨y1, z1, v1, l1⟩ := hL
  obtain ⟨y2, z2, v2, l2⟩ := hR
  obtain ⟨y3, z3, v3, l3⟩ := hU
  obtain ⟨L, L1, L2, L3⟩ := mem_vis.1 (left_mem ⟨_, mem y1 z1 v1⟩).1
  obtain ⟨R, R1, R2, R3⟩ := mem_vis.1 (right_mem ⟨_, mem y1 z1 v1⟩).1
  have F := sixGoalCircle_viewFrame (χ := χ) (col := col) (q := fl (s z) p) (i := z) (Fin.pos (col z)) hχ hq hT
    (by rcases hs z with h | h
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩)
    (by rcases hs z with h | h
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩)
    ⟨_, mem y3 z3 v3, by simpa only [flip_one'] using l3⟩ hne L3.symm R3.symm
  have oL : ∀ y, y ≠ z → SeesOpaque p z y → s z * p L 0 < s z * p y 0 ∨ (p y 0 = p L 0 ∧ p L 1 ≤ p y 1) := fun y h1 h2 => by
    have k1 := (left_mem ⟨_, mem y1 z1 v1⟩).2 _ (mem y h1 h2)
    have k2 := fun h => left_low (mem y h1 h2) h
    rw [← L3] at k1 k2
    simp only [flip_zero', flip_one'] at k1 k2
    rcases k1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨mul_left_cancel₀ s0 h.symm, k2 h.symm⟩
  have oR : ∀ y, y ≠ z → SeesOpaque p z y → s z * p y 0 < s z * p R 0 ∨ (p y 0 = p R 0 ∧ p R 1 ≤ p y 1) := fun y h1 h2 => by
    have k1 := (right_mem ⟨_, mem y1 z1 v1⟩).2 _ (mem y h1 h2)
    have k2 := fun h => right_low (mem y h1 h2) h
    rw [← R3] at k1 k2
    simp only [flip_zero', flip_one'] at k1 k2
    rcases k1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨mul_left_cancel₀ s0 h, k2 h⟩
  obtain ⟨-, -, f3, f4⟩ := F
  simp only [flip_one'] at f3
  have cv : ∀ y, OnCirc (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) y) ↔ OnCirc (p L) (p R) y := fun y => fiveEndlessRun_circ_flip (hs z) _ _ _
  have rv : ∀ y, FiveSingleBlindRat (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) y) ↔ FiveSingleBlindRat (p L) (p R) y := fun y => fiveQuiet_rat_flip (hs z) _ _ _
  have main : p z 1 < p L 1 → (¬ OnCirc (p L) (p R) (p z) → OnCirc (p L) (p R) (step5 χ n m col τ s p z) ∨ FiveQuietReason p z) ∧
      (OnCirc (p L) (p R) (p z) → (∃ w, w ≠ z ∧ w ≠ L ∧ w ≠ R ∧ SeesOpaque p z w ∧ ¬ OnCirc (p L) (p R) (p w)) → ¬ OnCirc (p L) (p R) (step5 χ n m col τ s p z) → FiveSingleBlindRat (p L) (p R) (p z)) := fun lt => by
    rcases f4 with h | ⟨-, -, g3, g4⟩
    · simp only [flip_one'] at h; exact absurd h lt.ne
    have low : ∀ y, y ≠ z → SeesOpaque p z y → y ≠ L → y ≠ R → p y 1 < p L 1 := fun y h1 h2 h3 h4 => by
      have := g3 _ (mem y h1 h2) (hq.ne h3) (hq.ne h4)
      simpa only [flip_one'] using this
    rw [← hx] at g4
    constructor
    · intro nC
      have M := g4 fun h => absurd ((cv _).1 h) nC
      rcases M.kind with ⟨-, -, h2 | ⟨⟨y, hy, h1, h2⟩ | ⟨⟨y, hy, h1, h2⟩, ⟨y', hy', h1', h2'⟩⟩, -⟩⟩ | ⟨h1, -⟩
      · exact Or.inl ((cv _).1 h2)
      · right; left
        obtain ⟨y, y1, y2, rfl⟩ := mem_vis.1 hy
        simp only [flip_zero', flip_one'] at h1 h2
        exact ⟨y, y1, (sv y).1 y2, mul_left_cancel₀ s0 h1, h2⟩
      · right; right
        obtain ⟨y, y1, y2, rfl⟩ := mem_vis.1 hy
        obtain ⟨y', y1', y2', rfl⟩ := mem_vis.1 hy'
        simp only [flip_zero', flip_one'] at h1 h2 h1' h2'
        rcases hs z with h | h <;> rw [h] at h2 h2'
        · exact ⟨y, y', (sv y).1 y2, (sv y').1 y2', h1, h1', by linarith, by linarith⟩
        · exact ⟨y', y, (sv y').1 y2', (sv y).1 y2, h1', h1, by linarith, by linarith⟩
      · exact absurd ((cv _).1 h1) nC
    · rintro C ⟨w, w1, w2, w3, w4, w5⟩ nX
      have W : Loose (fl (s z) p L) (fl (s z) p R) ((globalView col (fl (s z) p) z).image Prod.fst) (fl (s z) p w) :=
        ⟨mem w w1 w4, hq.ne w2, hq.ne w3, by simpa only [flip_one'] using low w w1 w4 w2 w3, fun h => w5 ((cv _).1 h)⟩
      have M := g4 fun _ => ⟨_, W⟩
      rcases M.kind with ⟨h1, -⟩ | ⟨-, -, h1, h2⟩
      · exact absurd ((cv _).2 C) h1
      · refine (rv _).1 (h2.resolve_right ?_)
        rintro ⟨u, hu, ou, -⟩
        exact ou ((h1.resolve_left fun h => nX ((cv _).1 h)).2 u hu)
  have sL := (sv L).1 L2
  have sR := (sv R).1 R2
  rcases hs z with h | h
  · exact ⟨L, R, fun y h1 h2 => by have := oL y h1 h2; rwa [h, one_mul, one_mul] at this, fun y h1 h2 => by have := oR y h1 h2; rwa [h, one_mul, one_mul] at this, L1, R1, sL, sR, f3, main⟩
  · have cs := fun y => fiveEndlessRun_circ_swap (Y := y) f3
    refine ⟨R, L, fun y h1 h2 => ?_, fun y h1 h2 => ?_, R1, L1, sR, sL, f3.symm, fun lt => ?_⟩
    · have := oR y h1 h2; rw [h] at this; exact this.imp (fun h => by linarith) id
    · have := oL y h1 h2; rw [h] at this; exact this.imp (fun h => by linarith) id
    · obtain ⟨m1, m2⟩ := main (by rw [f3]; exact lt)
      refine ⟨fun h => (m1 fun h' => h ((cs _).1 h')).imp (cs _).1 id, fun h ⟨w, w1, w2, w3, w4, w5⟩ h' => (fiveQuiet_rat_swap f3).1 (m2 ((cs _).2 h) ⟨w, w1, w3, w2, w4, fun h => w5 ((cs _).1 h)⟩ fun h => h' ((cs _).1 h))⟩

/-- The same, also if all that the robot sees is on the circle over the ends of its view. -/
theorem sixGoalInsideMoves_viewAll (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z)
    (hL : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 0 < p z 0) (hR : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 0 < p y 0) (hU : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 1 < p y 1)
    (hm : step5 χ n m col τ s p z ≠ p z) : ∃ l r, (∀ y, y ≠ z → SeesOpaque p z y → p l 0 < p y 0 ∨ (p y 0 = p l 0 ∧ p l 1 ≤ p y 1)) ∧ (∀ y, y ≠ z → SeesOpaque p z y → p y 0 < p r 0 ∨ (p y 0 = p r 0 ∧ p r 1 ≤ p y 1)) ∧
      l ≠ z ∧ r ≠ z ∧ SeesOpaque p z l ∧ SeesOpaque p z r ∧ p l 1 = p r 1 ∧
      (p z 1 < p l 1 → (¬ OnCirc (p l) (p r) (p z) → OnCirc (p l) (p r) (step5 χ n m col τ s p z) ∨ FiveQuietReason p z) ∧
        (OnCirc (p l) (p r) (p z) → ¬ OnCirc (p l) (p r) (step5 χ n m col τ s p z) → FiveSingleBlindRat (p l) (p r) (p z))) := by
  obtain ⟨l, r, out1, out2, n3, n4, s1, s2, lv, V⟩ := sixGoalInsideMoves_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 hL hR hU hm
  obtain ⟨l', r', T⟩ := sixGoalCircle_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 hL hR hU hm
  have e1 : l' = l := by
    rcases out1 l' T.nl T.sl with a | ⟨a, a'⟩ <;> rcases T.outl l n3 s1 with b | ⟨b, b'⟩
    · linarith
    · rw [b] at a; exact absurd a (lt_irrefl _)
    · rw [a] at b; exact absurd b (lt_irrefl _)
    · exact hp (P_ext a (le_antisymm b' a'))
  have e2 : r' = r := by
    rcases out2 r' T.nr T.sr with a | ⟨a, a'⟩ <;> rcases T.outr r n4 s2 with b | ⟨b, b'⟩
    · linarith
    · rw [b] at a; exact absurd a (lt_irrefl _)
    · rw [a] at b; exact absurd b (lt_irrefl _)
    · exact hp (P_ext a (le_antisymm b' a'))
  subst e1 e2
  refine ⟨_, _, out1, out2, n3, n4, s1, s2, lv, fun lt => ⟨(V lt).1, fun hC hX => ?_⟩⟩
  by_cases hw : ∃ w, w ≠ z ∧ w ≠ l' ∧ w ≠ r' ∧ SeesOpaque p z w ∧ ¬ OnCirc (p l') (p r') (p w)
  · exact (V lt).2 hC hw hX
  · push Not at hw
    refine (sixGoalInside_full hp hs n1 n2 T lt hC (fun v v1 v2 v3 v4 => ⟨hw v v1 v3 v4 v2, ?_⟩) hm).2 hX
    exact (T.kind.resolve_left lt.ne).2.2.1 v v1 v2 v3 v4

/-- Who is between two robots hides them from each other. -/
theorem sixGoalInsideMoves_hides (B : StageInside.Between p x y z) (yx : y ≠ x) (yz : y ≠ z) : ¬ SeesOpaque p x z := fun h => by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  exact h y yx yz ⟨1 - t, t, by linarith, t0, by ring, P_ext (by simp [e0]; ring) (by simp [e1]; ring)⟩

theorem sixGoalInsideMoves_turnB (B : StageInside.Between p x y z) : turn (p z) (p y) (p x) = 0 := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  unfold turn; rw [e0, e1]; ring

/-- **A robot `x` of the disc that sees neither end and moves to `X`**, with nobody outside, four robots between the ends: `k`, `r` are the ends of its view on the sides of `e`, `f`, and `h`, `h'` hide `e`, `f`. -/
structure SixGoalInsideMovesBlind (o : ℝ) (p : Config n) (e f x k r h h' : Fin n) (X : P) : Prop where
  T : SixGoalInsideTo o p e f x k r h h' X
  up : p x 1 < p k 1
  lh : SixGoalReturnsLoose p e f h
  lh' : SixGoalReturnsLoose p e f h'
  ki : k ≠ e ∧ k ≠ f
  ri : r ≠ e ∧ r ≠ f
  disc : InDisc (p k) (p r) (p x)
  low : ∀ v, v ≠ x → SeesOpaque p x v → v ≠ k → v ≠ r → p v 1 < p k 1
  dn : X 1 < p k 1
  down : ¬ OnCirc (p k) (p r) (p x) → OnCirc (p k) (p r) X ∨ FiveQuietReason p x
  rat : OnCirc (p k) (p r) (p x) → ¬ OnCirc (p k) (p r) X → FiveSingleBlindRat (p k) (p r) (p x)
  kind : (SixGoalInsideNear p x X ∧ ¬ (OnCirc (p e) (p f) X ∧ FiveSingleBlindRat (p e) (p f) X) ∧ (OnCirc (p k) (p r) X → ¬ FiveSingleBlindRat (p k) (p r) X)) ∨
    (OnCirc (p k) (p r) (p x) ∧ OnCirc (p k) (p r) X ∧ ∀ v, v ≠ x → SeesOpaque p x v → OnCirc (p k) (p r) (p v))

/-- A rational place in the sense of `FiveSingleBlindRat` below the ends is a `RatPt`. -/
theorem sixGoalInsideMoves_ratPt {A B Y : P} (lev : A 1 = B 1) (hY : Y 1 < A 1) (hC : OnCirc A B Y) (hR : FiveSingleBlindRat A B Y) : (A 0 < B 0 → RatPt A B Y) ∧ (B 0 < A 0 → RatPt B A Y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr⟩ := hR; exact FourRise.ratPt_of h hC hY hr
  · obtain ⟨r, hr⟩ := (fiveQuiet_rat_swap lev).1 hR
    exact FourRise.ratPt_of h ((fiveEndlessRun_circ_swap lev).1 hC) (by rw [← lev]; exact hY) hr

theorem sixGoalInsideMoves_blind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (few : (fiveQuietInner e f).card ≤ 4) (hs : ∀ i, s i = 1 ∨ s i = -1) (D : InDisc (p e) (p f) (p x))
    (xe : x ≠ e) (xf : x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : step5 χ n m col τ s p x ≠ p x) (hlow : step5 χ n m col τ s p x 1 < p e 1) :
    ∃ k r h h', SixGoalInsideMovesBlind o p e f x k r h h' (step5 χ n m col τ s p x) := by
  obtain ⟨k, r, h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp H hs xe xf na nb hm
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have ki : k ≠ e ∧ k ≠ f := ⟨fun h => na (h ▸ T.sk), fun h => nb (h ▸ T.sk)⟩
  have ri : r ≠ e ∧ r ≠ f := ⟨fun h => na (h ▸ T.sr), fun h => nb (h ▸ T.sr)⟩
  have c1 := T.ck; have c2 := T.cr; have c3 := T.ch; have c4 := T.ch'; have l1 := T.lh; have l2 := T.lh'; have l3 := T.lev
  have kr : k ≠ r := fun h => by rw [h] at c1; linarith
  have hh : h ≠ h' := fun h => by rw [h] at c3; linarith
  obtain ⟨up, dsc, low, kd⟩ := T.kind.resolve_left fun l => by
    have n1 : k ≠ h := fun h => by rw [h] at l; linarith
    have n2 : k ≠ h' := fun h => by rw [h] at l; linarith
    have n3 : r ≠ h := fun h => by rw [l3, h] at l; linarith
    have n4 : r ≠ h' := fun h => by rw [l3, h] at l; linarith
    exact sixGoalCircle_five few (fiveQuiet_inner.2 ⟨xe, xf⟩) (fiveQuiet_inner.2 ki) (fiveQuiet_inner.2 ri) (fiveQuiet_inner.2 T.nh.2) (fiveQuiet_inner.2 T.nh'.2) T.nk.symm T.nr.symm T.nh.1.symm T.nh'.1.symm kr n1 n2 n3 n4 hh
  -- the ends of the view are the two robots that the other lemmas name
  have uniq : ∀ {l l' : Fin n} {t : ℝ}, (t = 1 ∨ t = -1) → l ≠ x → l' ≠ x → SeesOpaque p x l → SeesOpaque p x l' → (∀ y, y ≠ x → SeesOpaque p x y → t * p l 0 < t * p y 0 ∨ (p y 0 = p l 0 ∧ p l 1 ≤ p y 1)) →
      (∀ y, y ≠ x → SeesOpaque p x y → t * p l' 0 < t * p y 0 ∨ (p y 0 = p l' 0 ∧ p l' 1 ≤ p y 1)) → l = l' := fun {l l' t} ht n1 n2 s1 s2 h1 h2 => by
    rcases h1 l' n2 s2 with a | ⟨a, a'⟩ <;> rcases h2 l n1 s1 with b | ⟨b, b'⟩
    · linarith
    · rw [b] at a; exact absurd a (lt_irrefl _)
    · rw [a] at b; exact absurd b (lt_irrefl _)
    · exact hp (P_ext a.symm (le_antisymm a' b'))
  obtain ⟨n1, n2⟩ := mid_not_outer H xe xf
  -- the kind of the view
  have V : (¬ OnCirc (p k) (p r) (p x) → OnCirc (p k) (p r) (step5 χ n m col τ s p x) ∨ FiveQuietReason p x) ∧
      (OnCirc (p k) (p r) (p x) → ¬ OnCirc (p k) (p r) (step5 χ n m col τ s p x) → FiveSingleBlindRat (p k) (p r) (p x)) := by
    rcases H.ho with ho | ho <;> rw [ho] at c1 c2 c3 c4
    · obtain ⟨l, r', out1, out2, n3, n4, s1, s2, lv, V⟩ := sixGoalInsideMoves_viewAll (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨r, T.nr, T.sr, by linarith⟩ ⟨k, T.nk, T.sk, by linarith⟩ ⟨k, T.nk, T.sk, up⟩ hm
      have e1 : l = r := uniq (t := 1) (Or.inl rfl) n3 T.nr s1 T.sr (fun y h1 h2 => (out1 y h1 h2).imp (fun h => by linarith) id) fun y h1 h2 => (T.outr y h1 h2).imp (fun h => by rw [ho] at h; linarith) id
      have e2 : r' = k := uniq (t := -1) (Or.inr rfl) n4 T.nk s2 T.sk (fun y h1 h2 => (out2 y h1 h2).imp (fun h => by linarith) id) fun y h1 h2 => (T.outk y h1 h2).imp (fun h => by rw [ho] at h; linarith) id
      subst e1 e2
      have cs := fun y => fiveEndlessRun_circ_swap (Y := y) lv
      obtain ⟨m1, m2⟩ := V (by rw [lv]; exact up)
      exact ⟨fun h => (m1 fun h' => h ((cs _).1 h')).imp (cs _).1 id, fun h h' => (fiveQuiet_rat_swap lv).1 (m2 ((cs _).2 h) fun h => h' ((cs _).1 h))⟩
    · obtain ⟨l, r', out1, out2, n3, n4, s1, s2, lv, V⟩ := sixGoalInsideMoves_viewAll (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨k, T.nk, T.sk, by linarith⟩ ⟨r, T.nr, T.sr, by linarith⟩ ⟨k, T.nk, T.sk, up⟩ hm
      have e1 : l = k := uniq (t := 1) (Or.inl rfl) n3 T.nk s1 T.sk (fun y h1 h2 => (out1 y h1 h2).imp (fun h => by linarith) id) fun y h1 h2 => (T.outk y h1 h2).imp (fun h => by rw [ho] at h; linarith) id
      have e2 : r' = r := uniq (t := -1) (Or.inr rfl) n4 T.nr s2 T.sr (fun y h1 h2 => (out2 y h1 h2).imp (fun h => by linarith) id) fun y h1 h2 => (T.outr y h1 h2).imp (fun h => by rw [ho] at h; linarith) id
      subst e1 e2
      exact V up
  -- it stays below the level of the ends of its view
  have dn : step5 χ n m col τ s p x 1 < p k 1 := by
    have hσ : x ∈ τ := by by_contra h; exact hm (ite_eq_right h)
    obtain ⟨a, b, U, h | h | h | h⟩ := fiveGoal_turn (m := m) (col := col) (o := 1) hχ hp (fiveInside_broad H) hs n1 n2 hσ (Or.inl rfl)
    · exact h.1.1.trans up
    · exact h.1.1.trans up
    · exact absurd h.1 hm
    · have e1 : a = k ∨ a = r := by
        rcases H.ho with ho | ho
        · exact Or.inr (uniq (t := 1) (Or.inl rfl) U.na T.nr U.sa T.sr U.left fun y h1 h2 => (T.outr y h1 h2).imp (fun h => by rw [ho] at h; linarith) id)
        · exact Or.inl (uniq (t := 1) (Or.inl rfl) U.na T.nk U.sa T.sk U.left fun y h1 h2 => (T.outk y h1 h2).imp (fun h => by rw [ho] at h; linarith) id)
      have := h.2.2.1
      rcases e1 with rfl | rfl
      · exact this
      · rw [l3]; exact this
  refine ⟨k, r, h, h', T, up, sixGoalReturns_between hp H D (le_of_eq ce) xe T.B, sixGoalReturns_between hp H D (le_of_eq cf) xf T.B', ki, ri, dsc, low, dn, V.1, V.2, ?_⟩
  rcases kind_step (m := m) (col := col) (τ := τ) hχ hp hs x with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, -, -, -, h3, -⟩ | ⟨a, b, hl, hab, hi, si, hbod, hx, hx1, -, -, -⟩
  · exact absurd h hm
  · exfalso
    have a1 := h1 k T.nk; have a2 := h1 r T.nr
    rcases H.ho with ho | ho <;> rw [ho] at c1 c2 <;> rcases a1 with a1 | ⟨a1, -⟩ <;> rcases a2 with a2 | ⟨a2, -⟩ <;> linarith
  · exfalso
    have a1 := h1 k T.nk; have a2 := h1 r T.nr
    rcases H.ho with ho | ho <;> rw [ho] at c1 c2 <;> rcases a1 with a1 | ⟨a1, -⟩ <;> rcases a2 with a2 | ⟨a2, -⟩ <;> linarith
  · left
    have key : ∀ {a b : Fin n}, p a 1 = p b 1 → p a 0 ≠ p b 0 → p a 1 ≠ p x 1 → step5 χ n m col τ s p x 1 < p a 1 → OnCirc (p a) (p b) (step5 χ n m col τ s p x) → ¬ FiveSingleBlindRat (p a) (p b) (step5 χ n m col τ s p x) :=
      fun {a b} g1 g2 g3 g4 g5 g6 => by
        obtain ⟨r1, r2⟩ := sixGoalInsideMoves_ratPt g1 g4 g5 g6
        rcases lt_or_gt_of_ne g2 with g | g
        · exact h3 a b g1 g (Or.inl g3) (r1 g)
        · exact h3 b a g1.symm g (Or.inl (by rw [← g1]; exact g3)) (r2 g)
    have o0 : ∀ u v : ℝ, o * u < o * v → u ≠ v := fun u v h h' => by rw [h'] at h; exact lt_irrefl _ h
    exact ⟨Or.inr h1, fun ⟨h, h'⟩ => key H.lev.symm (o0 _ _ H.lt).symm (H.low x xe xf).ne' hlow h h', fun h => key l3 (o0 _ _ (c2.trans c1)).symm up.ne' dn h⟩
  · right
    -- the circle of the long move is the circle of the view
    have sc : ∀ v, v ≠ x → SeesOpaque p x v → p a 0 ≤ p v 0 ∧ p v 0 ≤ p b 0 := fun v v1 v2 => by
      have := si v v1 v2
      rw [sixGoalInside_circIff hl] at this
      constructor <;> by_contra h' <;> push Not at h' <;> nlinarith [sq_nonneg (p v 1 - p a 1)]
    have xk := sc k T.nk T.sk
    have xr := sc r T.nr T.sr
    have xa : a ≠ x := fun h => by rcases H.ho with ho | ho <;> rw [ho] at c1 c2 <;> rw [h] at xk xr <;> linarith [xk.1, xr.1]
    have xb : b ≠ x := fun h => by rcases H.ho with ho | ho <;> rw [ho] at c1 c2 <;> rw [h] at xk xr <;> linarith [xk.2, xr.2]
    obtain ⟨ca, cb⟩ := circ_ends hl
    have sa := RevisedThree.long_sees_circ hp hi si ca xa
    have sb := RevisedThree.long_sees_circ hp hi si cb xb
    have atA : ∀ v, OnCirc (p a) (p b) (p v) → p v 0 = p a 0 → v = a := fun v h h' => hp (sixGoalInside_atEnd hl h h')
    have atB : ∀ v, OnCirc (p a) (p b) (p v) → p v 0 = p b 0 → v = b := fun v h h' => hp (sixGoalInside_atEnd hl.symm ((fiveEndlessRun_circ_swap hl).1 h) h')
    have cs := fun y => fiveEndlessRun_circ_swap (Y := y) hl
    rcases H.ho with ho | ho
    · have e1 : k = b := atB k (si k T.nk T.sk) ((T.outk b xb sb).elim (fun h => by rw [ho] at h; linarith [xk.2]) fun h => h.1.symm)
      have e2 : r = a := atA r (si r T.nr T.sr) ((T.outr a xa sa).elim (fun h => by rw [ho] at h; linarith [xr.1]) fun h => h.1.symm)
      subst e1 e2
      exact ⟨(cs _).1 hi, (cs _).1 hx, fun v v1 v2 => (cs _).1 (si v v1 v2)⟩
    · have e1 : k = a := atA k (si k T.nk T.sk) ((T.outk a xa sa).elim (fun h => by rw [ho] at h; linarith [xk.1]) fun h => h.1.symm)
      have e2 : r = b := atB r (si r T.nr T.sr) ((T.outr b xb sb).elim (fun h => by rw [ho] at h; linarith [xr.2]) fun h => h.1.symm)
      subst e1 e2
      exact ⟨hi, hx, si⟩

end BlindView

/-! ## Nobody outside: a state without blind moves that lasts -/

section CleanRound

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {e f g h' v w x y z K R : Fin n} {X : P}

/-- **A clean round**: the ends rest, four robots are between them, all in the disc before and after the round, somebody is strictly inside before it, and no robot at a rational place of the circle moves. -/
structure SixGoalInsideMovesClean (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (o : ℝ) (p q : Config n) (e f : Fin n) : Prop where
  R : SixGoalEveryStartRound χ col τ s o p q e f
  injq : Function.Injective q
  four : (fiveQuietInner e f).card = 4
  D : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (p j)
  Dq : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (q j)
  ins : ∃ v, SixGoalReturnsLoose p e f v
  noQ : ∀ j, j ≠ e → j ≠ f → OnCirc (p e) (p f) (p j) → FiveSingleBlindRat (p e) (p f) (p j) → q j = p j

/-- **The state after a long move of a robot that saw neither end**: every robot between the ends sees an end; and at most two are strictly inside, or no two that are strictly inside have one column and none of them has
others on its level on both sides. -/
def SixGoalInsideMovesDead (p : Config n) (e f : Fin n) : Prop :=
  (∀ y, y ≠ e → y ≠ f → SeesOpaque p y e ∨ SeesOpaque p y f) ∧
    ((∀ i j k, SixGoalReturnsLoose p e f i → SixGoalReturnsLoose p e f j → SixGoalReturnsLoose p e f k → i ≠ j → i ≠ k → j ≠ k → False) ∨
      ((∀ i j, SixGoalReturnsLoose p e f i → SixGoalReturnsLoose p e f j → i ≠ j → p i 0 ≠ p j 0) ∧
        ∀ j, SixGoalReturnsLoose p e f j → ∀ k l, (k ≠ e ∧ k ≠ f) → (l ≠ e ∧ l ≠ f) → p k 1 = p j 1 → p l 1 = p j 1 → p k 0 < p j 0 → p j 0 < p l 0 → False))

theorem sixGoalInsideMoves_innerSwap : fiveQuietInner f e = fiveQuietInner e f := Finset.filter_congr fun _ _ => and_comm

theorem sixGoalInsideMoves_deadSwap (H : Pair o p e f) (h : SixGoalInsideMovesDead p e f) : SixGoalInsideMovesDead p f e := by
  have sw : ∀ {j}, SixGoalReturnsLoose p f e j → SixGoalReturnsLoose p e f j := fun h => sixGoalComeBack_looseSwap (Pair.swap H) h
  refine ⟨fun y h1 h2 => (h.1 y h2 h1).symm, h.2.imp (fun h i j k h1 h2 h3 => h i j k (sw h1) (sw h2) (sw h3)) fun h => ⟨fun i j h1 h2 => h.1 i j (sw h1) (sw h2), fun j h1 k l h2 h3 => h.2 j (sw h1) k l h2.symm h3.symm⟩⟩

namespace SixGoalInsideMovesClean

variable (C : SixGoalInsideMovesClean χ col τ s o p q e f)
include C

theorem swap : SixGoalInsideMovesClean χ col τ s (-o) p q f e := by
  have ds := fun y => fiveQuiet_disc_swap (y := y) C.R.old.lev.symm
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) C.R.old.lev.symm
  obtain ⟨v, hv⟩ := C.ins
  exact ⟨⟨C.R.ch, C.R.inj, C.R.sg, C.R.es, Pair.swap C.R.old, Pair.swap C.R.new, C.R.ef, C.R.ee⟩, C.injq, by rw [sixGoalInsideMoves_innerSwap]; exact C.four, fun j h1 h2 => (ds _).1 (C.D j h2 h1), fun j h1 h2 => (ds _).1 (C.Dq j h2 h1),
    ⟨v, sixGoalComeBack_looseSwap C.R.old hv⟩, fun j h1 h2 h3 h4 => C.noQ j h2 h1 ((cs _).2 h3) ((fiveQuiet_rat_swap C.R.old.lev.symm).2 h4)⟩

theorem five {a b c d g : Fin n} (ha : a ≠ e ∧ a ≠ f) (hb : b ≠ e ∧ b ≠ f) (hc : c ≠ e ∧ c ≠ f) (hd : d ≠ e ∧ d ≠ f) (hg : g ≠ e ∧ g ≠ f) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ag : a ≠ g) (bc : b ≠ c) (bd : b ≠ d) (bg : b ≠ g)
    (cd : c ≠ d) (cg : c ≠ g) (dg : d ≠ g) : False :=
  sixGoalCircle_five C.four.le (fiveQuiet_inner.2 ha) (fiveQuiet_inner.2 hb) (fiveQuiet_inner.2 hc) (fiveQuiet_inner.2 hd) (fiveQuiet_inner.2 hg) ab ac ad ag bc bd bg cd cg dg

/-- Who hides a robot between the ends from another one is strictly inside. -/
theorem blocker (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (h : ¬ SeesOpaque p i j) : ∃ l, SixGoalReturnsLoose p e f l ∧ l ≠ i ∧ l ≠ j ∧ StageInside.Between p i l j := by
  obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj h
  exact ⟨l, sixGoalReturns_between C.R.inj C.R.old (C.D i hi.1 hi.2) (C.D j hj.1 hj.2) ij B, l1, l2, B⟩

theorem looseQ (h : SixGoalReturnsLoose q e f j) : (j ≠ e ∧ j ≠ f) ∧ ¬ OnCirc (p e) (p f) (q j) := by
  obtain ⟨h1, -, h2⟩ := h; rw [C.R.ee, C.R.ef] at h2; exact ⟨h1, h2⟩

theorem toQ (hj : j ≠ e ∧ j ≠ f) (h : ¬ OnCirc (p e) (p f) (q j)) : SixGoalReturnsLoose q e f j :=
  ⟨hj, by rw [C.R.ee, C.R.ef]; exact C.Dq j hj.1 hj.2, by rw [C.R.ee, C.R.ef]; exact h⟩

/-- **A move of a robot that sees an end.** -/
theorem sighted (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : q j ≠ p j) :
    SixGoalReturnsLoose p e f j ∧ SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j) ∧ q j 1 < p j 1 ∧ ((OnCirc (p e) (p f) (q j) ∧ ¬ FiveSingleBlindRat (p e) (p f) (q j)) ∨ FiveQuietReason p j) := by
  obtain ⟨v, hv⟩ := C.ins
  obtain ⟨h1, h2, M⟩ := (C.R.quiet hv hj.1 hj.2 so).resolve_left hm
  by_cases hC : OnCirc (p e) (p f) (p j)
  · exfalso
    have hR : ¬ FiveSingleBlindRat (p e) (p f) (p j) := fun h => hm (C.noQ j hj.1 hj.2 hC h)
    obtain ⟨-, -, -, -, u, -, hu, -, ou, -⟩ := (C.R.irr hv hj.1 hj.2 ⟨hC, hR⟩ so).resolve_left hm
    exact ou (C.D u hu.1 hu.2)
  · rcases M.kind with ⟨-, k1, k2⟩ | ⟨k1, -⟩
    · exact ⟨⟨hj, C.D j hj.1 hj.2, hC⟩, h1, h2, M, k1, k2.imp (fun h => ⟨h, M.rat h⟩) And.left⟩
    · exact absurd k1 hC

theorem innerLow (h : p v 1 < p e 1) : v ≠ e ∧ v ≠ f := ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, fun h' => by rw [h', C.R.old.lev] at h; exact lt_irrefl _ h⟩

/-- Who moves by sight and is strictly inside after the round had a lower robot in its column, or others on its level on both sides. -/
theorem sinks (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : q j ≠ p j) (lq : SixGoalReturnsLoose q e f j) :
    (∃ k, (k ≠ e ∧ k ≠ f) ∧ k ≠ j ∧ SeesOpaque p j k ∧ p k 0 = p j 0 ∧ p k 1 < p j 1) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0 := by
  obtain ⟨-, -, -, -, -, h⟩ := C.sighted hj so hm
  have lj := C.R.old.low j hj.1 hj.2
  rcases h.resolve_left fun h => (C.looseQ lq).2 h.1 with ⟨k, h1, h2, h3, h4⟩ | ⟨k, l, -, -, h3, h4, h5, h6⟩
  · exact Or.inl ⟨k, C.innerLow (h4.trans lj), h1, h2, h3, h4⟩
  · exact Or.inr ⟨k, l, C.innerLow (by rw [h3]; exact lj), C.innerLow (by rw [h4]; exact lj), h3, h4, h5, h6⟩

/-- A step by sight does not end on a line through an end and a robot in sight. -/
theorem offE (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : q j ≠ p j) (vj : v ≠ j) (ve : v ≠ e) (sv : SeesOpaque p j v) : turn (p e) (p v) (q j) ≠ 0 := by
  obtain ⟨-, h1, -, M, -⟩ := C.sighted hj so hm
  exact M.off e v hj.1.symm vj ve.symm h1 sv

theorem near (nb : ∀ y, y ≠ e → y ≠ f → SeesOpaque p y e ∨ SeesOpaque p y f) (hj : j ≠ e ∧ j ≠ f) : SixGoalInsideNear p j (q j) := by
  obtain ⟨v, hv⟩ := C.ins; exact C.R.quietNear hv hj.1 hj.2 (nb j hj.1 hj.2)

theorem back (nb : ∀ y, y ≠ e → y ≠ f → SeesOpaque p y e ∨ SeesOpaque p y f) (h : SixGoalReturnsLoose q e f j) : SixGoalReturnsLoose p e f j := by
  have hj := (C.looseQ h).1
  by_cases hm : q j = p j
  · exact ⟨hj, C.D j hj.1 hj.2, by rw [← hm]; exact (C.looseQ h).2⟩
  · exact (C.sighted hj (nb j hj.1 hj.2) hm).1

/-- Weak order of columns before the round, from the order after it. -/
theorem weak (nb : ∀ y, y ≠ e → y ≠ f → SeesOpaque p y e ∨ SeesOpaque p y f) (ht : t = 1 ∨ t = -1) (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (h : t * q i 0 < t * q j 0) : t * p i 0 ≤ t * p j 0 := by
  by_contra h'
  have := sixGoalInside_order ht (C.near nb hj) (C.near nb hi) (not_le.1 h')
  linarith

/-- What hides both ends from `y` after the round. -/
structure Hid (C : SixGoalInsideMovesClean χ col τ s o p q e f) (y h g : Fin n) : Prop where
  yi : y ≠ e ∧ y ≠ f
  lh : SixGoalReturnsLoose q e f h
  lg : SixGoalReturnsLoose q e f g
  hy : h ≠ y
  gy : g ≠ y
  hg : h ≠ g
  B : StageInside.Between q y h e
  B' : StageInside.Between q y g f

omit C in
theorem Hid.swap {C : SixGoalInsideMovesClean χ col τ s o p q e f} (S : Hid C y h g) : Hid C.swap y g h :=
  ⟨S.yi.symm, sixGoalComeBack_looseSwap C.R.new S.lg, sixGoalComeBack_looseSwap C.R.new S.lh, S.gy, S.hy, S.hg.symm, S.B', S.B⟩

omit C in
theorem Hid.facts {C : SixGoalInsideMovesClean χ col τ s o p q e f} (S : Hid C y h g) : o * q y 0 < o * q h 0 ∧ o * q g 0 < o * q y 0 ∧ turn (p e) (q h) (q y) = 0 ∧ turn (p f) (q g) (q y) = 0 := by
  obtain ⟨x1, x2⟩ := C.R.new.strict S.yi.1 S.yi.2
  have t1 := sixGoalInsideMoves_turnB S.B
  have t2 := sixGoalInsideMoves_turnB S.B'
  rw [C.R.ee] at t1; rw [C.R.ef] at t2
  exact ⟨(sixGoalCircle_betweenCol S.B x2).1, by have := (sixGoalCircle_betweenCol (o := -o) S.B' (by linarith)).1; linarith, t1, t2⟩

omit C in
theorem turnSwap {A B X : P} (h : turn A B X = 0) : turn A X B = 0 := by unfold turn at *; linarith

/-- **Nobody loses sight of both ends**, if the robot that hides `e` has moved. -/
theorem noBlindMoved (dead : SixGoalInsideMovesDead p e f) (S : Hid C y h g) (mh : q h ≠ p h) : False := by
  obtain ⟨nb, two⟩ := dead
  obtain ⟨ch, cg, th, tg⟩ := S.facts
  have ho := C.R.old.ho
  have ho' : -o = 1 ∨ -o = -1 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have lh := C.back nb S.lh
  have lg := C.back nb S.lg
  have oh := C.weak nb ho S.yi lh.1 ch
  have og := C.weak nb ho lg.1 S.yi cg
  have soh := nb h lh.1.1 lh.1.2
  have o0 : ∀ {u v : ℝ}, o * u = o * v → u = v := fun h => mul_left_cancel₀ (by rcases ho with h | h <;> rw [h] <;> norm_num) h
  -- if `y` rests, then `h` does not see it
  have S1 : q y = p y → SeesOpaque p h y → False := fun ry sy => C.offE lh.1 soh mh S.hy.symm S.yi.1 sy (by rw [← ry]; exact turnSwap th)
  rcases two with two | ⟨tie, fl⟩
  · have ry : q y = p y := by
      by_contra hm
      exact two y h g (C.sighted S.yi (nb y S.yi.1 S.yi.2) hm).1 lh lg S.hy.symm S.gy.symm S.hg
    by_cases sy : SeesOpaque p h y
    · exact S1 ry sy
    obtain ⟨l, ll, l1, l2, B⟩ := C.blocker lh.1 S.yi S.hy sy
    have lg' : l = g := by by_contra h'; exact two l h g ll lh lg l1 h' S.hg
    subst lg'
    obtain ⟨-, w2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
    have e0 : p l 0 = p y 0 := o0 (by linarith)
    have sg : SeesOpaque p l y := by
      by_contra ns
      obtain ⟨l', ll', l1', l2', B'⟩ := C.blocker lg.1 S.yi S.gy ns
      have : l' = h := by by_contra h'; exact two l' h l ll' lh lg h' l1' S.hg
      subst this
      exact sixGoalInsideMoves_near C.R.inj S.hy B B'
    have mg : q l ≠ p l := fun h' => by rw [h', ry, e0] at cg; exact lt_irrefl _ cg
    exact C.swap.offE lg.1.symm (nb l lg.1.1 lg.1.2).symm mg S.gy.symm S.yi.2 sg (by rw [← ry]; exact turnSwap tg)
  · -- a lower robot in the column of a robot that sinks is on the circle
    have sink : ∀ {j}, SixGoalReturnsLoose q e f j → q j ≠ p j → ∃ k, (k ≠ e ∧ k ≠ f) ∧ p k 0 = p j 0 ∧ ¬ SixGoalReturnsLoose p e f k := fun {j} lj mj => by
      have lj' := C.back nb lj
      rcases C.sinks lj'.1 (nb j lj'.1.1 lj'.1.2) mj lj with ⟨k, k1, k2, -, k3, -⟩ | ⟨k, l, k1, k2, k3, k4, k5, k6⟩
      · exact ⟨k, k1, k3, fun h => tie k j h lj' k2 k3⟩
      · exact absurd k6 fun k6 => fl j lj' k l k1 k2 k3 k4 k5 k6
    obtain ⟨c, ci, c0, cn⟩ := sink S.lh mh
    have ne : ∀ {j}, SixGoalReturnsLoose p e f j → j ≠ c := fun h h' => cn (h' ▸ h)
    by_cases ry : q y = p y
    · refine S1 ry ?_
      by_contra ns
      obtain ⟨l, ll, l1, l2, B⟩ := C.blocker lh.1 S.yi S.hy ns
      obtain ⟨w1, w2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
      by_cases l3 : l = g
      · subst l3
        obtain ⟨u, u0, u1, e0, -⟩ := B
        have e1 : p l 0 = p y 0 := o0 (by linarith)
        have e2 : (1 - u) * (p h 0 - p y 0) = 0 := by linear_combination e1 - e0
        have := (mul_eq_zero.1 e2).resolve_left (by linarith)
        exact tie l h lg lh l1 (by linarith)
      · by_cases yc : y = c
        · subst yc
          exact tie l h ll lh l1 (o0 (by rw [c0] at w2; linarith))
        · exact C.five lh.1 lg.1 ll.1 S.yi ci S.hg l1.symm S.hy (ne lh) (Ne.symm l3) S.gy (ne lg) l2 (ne ll) yc
    · have ly := (C.sighted S.yi (nb y S.yi.1 S.yi.2) ry).1
      by_cases mg : q g = p g
      · refine C.swap.offE S.yi.symm (nb y S.yi.1 S.yi.2).symm ry S.gy lg.1.2 ?_ (by rw [← mg]; exact tg)
        by_contra ns
        obtain ⟨l, ll, l1, l2, B⟩ := C.blocker S.yi lg.1 S.gy.symm ns
        obtain ⟨w1, w2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
        by_cases l3 : l = h
        · subst l3
          exact tie l y lh ly S.hy (o0 (by linarith))
        · exact C.five ll.1 S.yi lh.1 lg.1 ci l1 l3 l2 (ne ll) S.hy.symm S.gy.symm (ne ly) S.hg (ne lh) (ne lg)
      · obtain ⟨c', ci', c0', cn'⟩ := sink S.lg mg
        have ne' : ∀ {j}, SixGoalReturnsLoose p e f j → j ≠ c' := fun h h' => cn' (h' ▸ h)
        exact C.five S.yi lh.1 lg.1 ci ci' S.hy.symm S.gy.symm (ne ly) (ne' ly) S.hg (ne lh) (ne' lh) (ne lg) (ne' lg) fun hc => tie h g lh lg S.hg (by rw [← c0, ← c0', hc])

/-- **Nobody loses sight of both ends** in the state after a long move. -/
theorem noBlind (dead : SixGoalInsideMovesDead p e f) : ∀ y, y ≠ e → y ≠ f → SeesOpaque q y e ∨ SeesOpaque q y f := fun y ye yf => by
  by_contra hb
  obtain ⟨na, nb'⟩ := not_or.1 hb
  obtain ⟨h, g, lh, lg, hy, gy, hg, -, -, B, B'⟩ := sixGoalReturns_blind C.injq C.R.new ye yf na nb' (by rw [C.R.ee, C.R.ef]; exact C.Dq y ye yf)
  have S : Hid C y h g := ⟨⟨ye, yf⟩, lh, lg, hy, gy, hg, B, B'⟩
  by_cases mh : q h = p h
  swap
  · exact C.noBlindMoved dead S mh
  by_cases mg : q g = p g
  swap
  · exact C.swap.noBlindMoved (sixGoalInsideMoves_deadSwap C.R.old dead) S.swap mg
  obtain ⟨nb, two⟩ := dead
  obtain ⟨ch, cg, th, tg⟩ := S.facts
  by_cases ry : q y = p y
  · unfold StageInside.Between at B B'
    rw [mh, ry, C.R.ee] at B
    rw [mg, ry, C.R.ef] at B'
    rcases nb y ye yf with h | h
    · exact sixGoalInsideMoves_hides B hy lh.1.1 h
    · exact sixGoalInsideMoves_hides B' gy lg.1.2 h
  have ly := (C.sighted ⟨ye, yf⟩ (nb y ye yf) ry).1
  have ho := C.R.old.ho
  have lh := C.back nb S.lh
  have lg := C.back nb S.lg
  have oh := C.weak nb ho S.yi lh.1 ch
  have og := C.weak nb ho lg.1 S.yi cg
  have o0 : ∀ {u v : ℝ}, o * u = o * v → u = v := fun h => mul_left_cancel₀ (by rcases ho with h | h <;> rw [h] <;> norm_num) h
  rcases two with two | ⟨tie, -⟩
  · exact two y h g ly lh lg S.hy.symm S.gy.symm S.hg
  obtain ⟨l, ll, l1, l2, B⟩ := C.blocker S.yi lh.1 S.hy.symm fun sh => C.offE S.yi (nb y ye yf) ry S.hy lh.1.1 sh (by rw [← mh]; exact th)
  obtain ⟨l', ll', l1', l2', B'⟩ := C.blocker S.yi lg.1 S.gy.symm fun sh => C.swap.offE S.yi.symm (nb y ye yf).symm ry S.gy lg.1.2 sh (by rw [← mg]; exact tg)
  obtain ⟨w1, -⟩ := sixGoalUnseen_weak B oh
  obtain ⟨w2, -⟩ := sixGoalUnseen_weak (o := -o) B' (by linarith)
  have n1 : l ≠ g := fun h' => by rw [h'] at w1; exact tie g y lg ly S.gy (o0 (by linarith))
  have n2 : l' ≠ h := fun h' => by rw [h'] at w2; exact tie h y lh ly S.hy (o0 (by linarith))
  have n3 : l ≠ l' := fun h' => by rw [← h'] at w2; exact tie l y ll ly l1 (o0 (by linarith))
  exact C.five S.yi lh.1 lg.1 ll.1 ll'.1 S.hy.symm S.gy.symm l1.symm l1'.symm S.hg l2.symm n2.symm n1.symm l2'.symm n3

/-- A robot strictly inside that rests gets no new neighbours on its level on both sides, seen from the side of a neighbour that has moved. -/
theorem flankMoved (nb : ∀ y, y ≠ e → y ≠ f → SeesOpaque p y e ∨ SeesOpaque p y f) (tie : ∀ i j, SixGoalReturnsLoose p e f i → SixGoalReturnsLoose p e f j → i ≠ j → p i 0 ≠ p j 0)
    (fl : ∀ {t : ℝ}, (t = 1 ∨ t = -1) → ∀ j, SixGoalReturnsLoose p e f j → ∀ k l, (k ≠ e ∧ k ≠ f) → (l ≠ e ∧ l ≠ f) → p k 1 = p j 1 → p l 1 = p j 1 → t * p k 0 < t * p j 0 → t * p j 0 < t * p l 0 → False)
    (ht : t = 1 ∨ t = -1) (lj : SixGoalReturnsLoose p e f j) (hk : k ≠ e ∧ k ≠ f) (hl : l ≠ e ∧ l ≠ f) (rj : q j = p j) (mk : q k ≠ p k) (k1 : q k 1 = q j 1) (l1 : q l 1 = q j 1) (k0 : t * q k 0 < t * q j 0) (l0 : t * q j 0 < t * q l 0) : False := by
  have t0 : ∀ {u v : ℝ}, t * u = t * v → u = v := fun h => mul_left_cancel₀ (by rcases ht with h | h <;> rw [h] <;> norm_num) h
  have kj : k ≠ j := fun h => by rw [h] at k0; exact lt_irrefl _ k0
  have lj' : l ≠ j := fun h => by rw [h] at l0; exact lt_irrefl _ l0
  have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_asymm k0 l0
  have ok := C.weak nb ht hk lj.1 k0
  have ol := C.weak nb ht lj.1 hl l0
  obtain ⟨lk, -, -, Mk, -⟩ := C.sighted hk (nb k hk.1 hk.2) mk
  obtain ⟨w, lw, wk, wj, B⟩ := C.blocker hk lj.1 kj fun h => Mk.lev j kj.symm h (by rw [← rj, k1])
  obtain ⟨b1, b2⟩ := sixGoalUnseen_weak B ok
  have wl : w ≠ l := fun h => by rw [h] at b2 lw; exact tie l j lw lj lj' (t0 (by linarith))
  by_cases ml : q l = p l
  · have pl : p l 1 = p j 1 := by rw [← ml, ← rj]; exact l1
    have jl : t * p j 0 < t * p l 0 := lt_of_le_of_ne ol fun h => lj' (C.R.inj (P_ext (t0 h).symm pl))
    have lvl : p k 1 ≠ p j 1 := fun h => by
      obtain ⟨u, -, -, -, e1⟩ := B
      exact fl ht j lj w l lw.1 hl (by rw [e1, h]; ring) pl (lt_of_le_of_ne b2 fun h => tie w j lw lj wj (t0 h)) jl
    obtain ⟨w', lw', wk', wl', B'⟩ := C.blocker hk hl kl fun h => Mk.lev l kl.symm h (by rw [← ml, l1, k1])
    by_cases e1 : w' = j
    · subst e1
      obtain ⟨u, u0, u1, -, f1⟩ := B'
      have : (1 - u) * (p k 1 - p w' 1) = 0 := by rw [pl] at f1; linear_combination -f1
      exact lvl (by linarith [(mul_eq_zero.1 this).resolve_left (by linarith)])
    by_cases e2 : w' = w
    · subst e2
      obtain ⟨u, u0, u1, f0, f1⟩ := B
      obtain ⟨u', u0', u1', g0, g1⟩ := B'
      have h1 : (u - u') * (p j 1 - p k 1) = 0 := by rw [pl] at g1; linear_combination g1 - f1
      have h2 : u = u' := by linarith [(mul_eq_zero.1 h1).resolve_right fun h => lvl (by linarith)]
      have h3 : u * (p j 0 - p l 0) = 0 := by rw [← h2] at g0; linear_combination g0 - f0
      have h4 := (mul_eq_zero.1 h3).resolve_left u0.ne'
      exact lj' (C.R.inj (P_ext (by linarith) pl))
    exact C.five hk lw.1 lj.1 hl lw'.1 wk.symm kj kl wk'.symm wj wl (Ne.symm e2) lj'.symm (Ne.symm e1) wl'.symm
  · obtain ⟨ll, -, -, Ml, -⟩ := C.sighted hl (nb l hl.1 hl.2) ml
    obtain ⟨w', lw', wl', wj', B'⟩ := C.blocker hl lj.1 lj' fun h => Ml.lev j lj'.symm h (by rw [← rj, l1])
    obtain ⟨-, d2⟩ := sixGoalUnseen_weak (o := -t) B' (by linarith)
    have e1 : w' ≠ k := fun h => by rw [h] at d2; exact tie k j lk lj kj (t0 (by linarith))
    have e2 : w' ≠ w := fun h => by rw [h] at d2; exact tie w j lw lj wj (t0 (by linarith))
    exact C.five hk lw.1 lj.1 hl lw'.1 wk.symm kj kl e1.symm wj wl e2.symm lj'.symm wj'.symm wl'.symm

/-- **The state after a long move lasts** as long as no robot leaves a rational place of the circle. -/
theorem dead (dead : SixGoalInsideMovesDead p e f) : SixGoalInsideMovesDead q e f := by
  refine ⟨C.noBlind dead, ?_⟩
  obtain ⟨nb, two⟩ := dead
  by_cases T : ∃ i j k, SixGoalReturnsLoose q e f i ∧ SixGoalReturnsLoose q e f j ∧ SixGoalReturnsLoose q e f k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k
  swap
  · exact Or.inl fun i j k h1 h2 h3 h4 h5 h6 => T ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨u, v, w, lu, lv, lw, uv, uw, vw⟩ := T
  obtain ⟨tie, fl⟩ := two.resolve_left fun h => h u v w (C.back nb lu) (C.back nb lv) (C.back nb lw) uv uw vw
  -- at most one robot between the ends is on the circle
  have one : ∀ {a b}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → ¬ SixGoalReturnsLoose q e f a → ¬ SixGoalReturnsLoose q e f b → a = b := fun {a b} ha hb na nb' => by
    by_contra ab
    have ne : ∀ {j c}, SixGoalReturnsLoose q e f j → ¬ SixGoalReturnsLoose q e f c → j ≠ c := fun h h' h'' => h' (h'' ▸ h)
    exact C.five lu.1 lv.1 lw.1 ha hb uv uw (ne lu na) (ne lu nb') vw (ne lv na) (ne lv nb') (ne lw na) (ne lw nb') ab
  have fl' : ∀ {t : ℝ}, (t = 1 ∨ t = -1) → ∀ j, SixGoalReturnsLoose p e f j → ∀ k l, (k ≠ e ∧ k ≠ f) → (l ≠ e ∧ l ≠ f) → p k 1 = p j 1 → p l 1 = p j 1 → t * p k 0 < t * p j 0 → t * p j 0 < t * p l 0 → False :=
    fun {t} ht j lj k l hk hl k1 l1 k0 l0 => by
      rcases ht with rfl | rfl
      · exact fl j lj k l hk hl k1 l1 (by linarith) (by linarith)
      · exact fl j lj l k hl hk l1 k1 (by linarith) (by linarith)
  right
  refine ⟨fun i j li lj ij h => ?_, fun j lj' k l hk hl k1 l1 k0 l0 => ?_⟩
  · have a := C.back nb li
    have b := C.back nb lj
    rcases lt_or_gt_of_ne (tie i j a b ij) with h' | h'
    · have := sixGoalInside_order (o := 1) (Or.inl rfl) (C.near nb a.1) (C.near nb b.1) (by linarith); linarith
    · have := sixGoalInside_order (o := 1) (Or.inl rfl) (C.near nb b.1) (C.near nb a.1) (by linarith); linarith
  · have lj := C.back nb lj'
    have kj : k ≠ j := fun h => by rw [h] at k0; exact lt_irrefl _ k0
    have jl : l ≠ j := fun h => by rw [h] at l0; exact lt_irrefl _ l0
    have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_asymm k0 l0
    by_cases rj : q j = p j
    · by_cases mk : q k = p k
      · by_cases ml : q l = p l
        · rw [mk, rj] at k1 k0; rw [ml, rj] at l1 l0
          exact fl j lj k l hk hl k1 l1 k0 l0
        · exact C.flankMoved nb tie fl' (t := -1) (Or.inr rfl) lj hl hk rj ml l1 k1 (by linarith) (by linarith)
      · exact C.flankMoved nb tie fl' (t := 1) (Or.inl rfl) lj hk hl rj mk k1 l1 (by linarith) (by linarith)
    · obtain ⟨-, -, -, M, -⟩ := C.sighted lj.1 (nb j lj.1.1 lj.1.2) rj
      -- who sinks has one and the same robot of the circle in its column
      have sink : ∀ {i}, SixGoalReturnsLoose q e f i → q i ≠ p i → ∃ c, (c ≠ e ∧ c ≠ f) ∧ c ≠ i ∧ SeesOpaque p i c ∧ p c 0 = p i 0 ∧ q c = p c ∧ ¬ SixGoalReturnsLoose q e f c := fun {i} li mi => by
        have li' := C.back nb li
        rcases C.sinks li'.1 (nb i li'.1.1 li'.1.2) mi li with ⟨c, c1, c2, c3, c4, -⟩ | ⟨a, b, a1, a2, a3, a4, a5, a6⟩
        · have nc : ¬ SixGoalReturnsLoose p e f c := fun h => tie c i h li' c2 c4
          exact ⟨c, c1, c2, c3, c4, by by_contra h; exact nc (C.sighted c1 (nb c c1.1 c1.2) h).1, fun h => nc (C.back nb h)⟩
        · exact absurd a6 fun a6 => fl i li' a b a1 a2 a3 a4 a5 a6
      obtain ⟨c, ci, cj, sc, c0, rc, nc⟩ := sink lj' rj
      have off : ∀ {i}, q i 1 = q j 1 → i ≠ c := fun h h' => by rw [h', rc] at h; exact M.lev c cj sc h
      have kc := off k1
      have lc := off l1
      have lk : SixGoalReturnsLoose q e f k := by by_contra h; exact kc (one hk ci h nc)
      have ll : SixGoalReturnsLoose q e f l := by by_contra h; exact lc (one hl ci h nc)
      have rk : q k = p k := by
        by_contra mk
        obtain ⟨d, di, -, -, d0, -, nd⟩ := sink lk mk
        have : d = c := one di ci nd nc
        exact tie k j (C.back nb lk) lj kj (by rw [← d0, this, c0])
      refine M.lev k kj ?_ (by rw [← rk]; exact k1)
      by_contra ns
      obtain ⟨w', lw', w1, w2, B⟩ := C.blocker lj.1 hk kj.symm ns
      have wc : w' ≠ c := fun h => tie w' j lw' lj w1 (by rw [h, c0])
      have wl : w' = l := by by_contra h; exact C.five lj.1 hk ci lw'.1 hl kj.symm cj.symm w1.symm jl.symm kc w2.symm kl wc.symm lc.symm h
      subst wl
      have a1 := C.weak nb (t := 1) (Or.inl rfl) hk lj.1 (by linarith)
      have a2 := C.weak nb (t := 1) (Or.inl rfl) lj.1 hl (by linarith)
      obtain ⟨b1, -⟩ := sixGoalUnseen_weak (o := -1) B (by linarith)
      exact tie w' j (C.back nb ll) lj jl (by linarith)

end SixGoalInsideMovesClean

end CleanRound

/-! ## Nobody outside: a long blind move ends the blind moves -/

section LongMove

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {e f g h' k' v w x y z r : Fin n} {X : P}

/-- **A long move of a robot `x` that sees neither end**: it goes to `X` along the circle over the ends `k`, `r` of its view, and all that it sees is on this circle; `h`, `h'` hide `e`, `f` from it. -/
structure SixGoalInsideMovesLong (o : ℝ) (p : Config n) (e f x k r h h' : Fin n) (X : P) : Prop where
  xi : x ≠ e ∧ x ≠ f
  ki : k ≠ e ∧ k ≠ f
  ri : r ≠ e ∧ r ≠ f
  kx : k ≠ x
  rx : r ≠ x
  hx : h ≠ x
  hx' : h' ≠ x
  hi : h ≠ e ∧ h ≠ f
  hi' : h' ≠ e ∧ h' ≠ f
  ck : o * p x 0 < o * p k 0
  cr : o * p r 0 < o * p x 0
  lev : p k 1 = p r 1
  up : p x 1 < p k 1
  sh : SeesOpaque p x h
  sh' : SeesOpaque p x h'
  ch : o * p x 0 < o * p h 0
  ch' : o * p h' 0 < o * p x 0
  B : StageInside.Between p x h e
  B' : StageInside.Between p x h' f
  seen : ∀ v, v ≠ x → SeesOpaque p x v → OnCirc (p k) (p r) (p v)
  low : ∀ v, v ≠ x → SeesOpaque p x v → v ≠ k → v ≠ r → p v 1 < p k 1
  cx : OnCirc (p k) (p r) (p x)
  cX : OnCirc (p k) (p r) X
  dn : X 1 < p k 1
  ne : X ≠ p x

theorem SixGoalInsideMovesLong.swap (L : SixGoalInsideMovesLong o p e f x k r h h' X) : SixGoalInsideMovesLong (-o) p f e x r k h' h X := by
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) L.lev
  exact ⟨L.xi.symm, L.ri.symm, L.ki.symm, L.rx, L.kx, L.hx', L.hx, L.hi'.symm, L.hi.symm, by linarith [L.cr], by linarith [L.ck], L.lev.symm, by rw [← L.lev]; exact L.up, L.sh', L.sh, by linarith [L.ch'], by linarith [L.ch], L.B', L.B,
    fun v h1 h2 => (cs _).1 (L.seen v h1 h2), fun v h1 h2 h3 h4 => by rw [← L.lev]; exact L.low v h1 h2 h4 h3, (cs _).1 L.cx, (cs _).1 L.cX, by rw [← L.lev]; exact L.dn, L.ne⟩

theorem SixGoalInsideMovesBlind.long (B : SixGoalInsideMovesBlind o p e f x k r h h' X) (xi : x ≠ e ∧ x ≠ f) (ne : X ≠ p x) (far : ¬ SixGoalInsideNear p x X) : SixGoalInsideMovesLong o p e f x k r h h' X := by
  obtain ⟨c1, c2, c3⟩ := B.kind.resolve_left fun h => far h.1
  exact ⟨xi, B.ki, B.ri, B.T.nk, B.T.nr, B.T.nh.1, B.T.nh'.1, B.T.nh.2, B.T.nh'.2, B.T.ck, B.T.cr, B.T.lev, B.up, B.T.sh, B.T.sh', B.T.ch, B.T.ch', B.T.B, B.T.B', c3, B.low, c1, c2, B.dn, ne⟩

/-- Four robots between the ends: with three of them there is a fourth one. -/
theorem sixGoalInsideMoves_fourth (four : (fiveQuietInner e f).card = 4) (hx : x ≠ e ∧ x ≠ f) (hk : k ≠ e ∧ k ≠ f) (hr : r ≠ e ∧ r ≠ f) (xk : x ≠ k) (xr : x ≠ r) (kr : k ≠ r) :
    ∃ z, (z ≠ e ∧ z ≠ f) ∧ z ≠ x ∧ z ≠ k ∧ z ≠ r ∧ ∀ v, (v ≠ e ∧ v ≠ f) → v = x ∨ v = k ∨ v = r ∨ v = z := by
  have hc : ({x, k, r} : Finset (Fin n)).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [xk, xr]), Finset.card_pair kr]
  obtain ⟨z, hz, nz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, k, r}) (t := fiveQuietInner e f) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nz
  refine ⟨z, fiveQuiet_inner.1 hz, nz.1, nz.2.1, nz.2.2, fun v hv => ?_⟩
  by_contra h
  simp only [not_or] at h
  exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hr) hz (fiveQuiet_inner.2 hv) xk xr (Ne.symm nz.1) (Ne.symm h.1) kr (Ne.symm nz.2.1) (Ne.symm h.2.1) (Ne.symm nz.2.2) (Ne.symm h.2.2.1) (Ne.symm h.2.2.2)

namespace SixGoalInsideMovesClean

variable (C : SixGoalInsideMovesClean χ col τ s o p q e f)
include C

/-- How the state after a long move is shown. -/
theorem deadOf (nH : ∀ y h g, Hid C y h g → False) (tie : ∀ i j, SixGoalReturnsLoose q e f i → SixGoalReturnsLoose q e f j → i ≠ j → q i 0 = q j 0 → False)
    (fl : (∀ {a b}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → ¬ SixGoalReturnsLoose q e f a → ¬ SixGoalReturnsLoose q e f b → a = b) → ∀ j, SixGoalReturnsLoose q e f j → ∀ u v, (u ≠ e ∧ u ≠ f) → (v ≠ e ∧ v ≠ f) → u ≠ v → u ≠ j → v ≠ j →
      q u 1 = q j 1 → q v 1 = q j 1 → o * q j 0 < o * q u 0 → o * q v 0 < o * q j 0 → False) : SixGoalInsideMovesDead q e f := by
  refine ⟨fun y ye yf => ?_, ?_⟩
  · by_contra hb
    obtain ⟨na, nb⟩ := not_or.1 hb
    obtain ⟨h, g, lh, lg, hy, gy, hg, -, -, B, B'⟩ := sixGoalReturns_blind C.injq C.R.new ye yf na nb (by rw [C.R.ee, C.R.ef]; exact C.Dq y ye yf)
    exact nH y h g ⟨⟨ye, yf⟩, lh, lg, hy, gy, hg, B, B'⟩
  by_cases T : ∃ i j k, SixGoalReturnsLoose q e f i ∧ SixGoalReturnsLoose q e f j ∧ SixGoalReturnsLoose q e f k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k
  swap
  · exact Or.inl fun i j k h1 h2 h3 h4 h5 h6 => T ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨u, v, w, lu, lv, lw, uv, uw, vw⟩ := T
  have one : ∀ {a b}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → ¬ SixGoalReturnsLoose q e f a → ¬ SixGoalReturnsLoose q e f b → a = b := fun {a b} ha hb na nb' => by
    by_contra ab
    have ne : ∀ {j c}, SixGoalReturnsLoose q e f j → ¬ SixGoalReturnsLoose q e f c → j ≠ c := fun h h' h'' => h' (h'' ▸ h)
    exact C.five lu.1 lv.1 lw.1 ha hb uv uw (ne lu na) (ne lu nb') vw (ne lv na) (ne lv nb') (ne lw na) (ne lw nb') ab
  refine Or.inr ⟨fun i j li lj ij h => tie i j li lj ij h, fun j lj k l hk hl k1 l1 k0 l0 => ?_⟩
  have kj : k ≠ j := fun h => by rw [h] at k0; exact lt_irrefl _ k0
  have jl : l ≠ j := fun h => by rw [h] at l0; exact lt_irrefl _ l0
  have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_asymm k0 l0
  rcases C.R.old.ho with ho | ho
  · exact fl one j lj l k hl hk kl.symm jl kj l1 k1 (by rw [ho]; linarith) (by rw [ho]; linarith)
  · exact fl one j lj k l hk hl kl kj jl k1 l1 (by rw [ho]; linarith) (by rw [ho]; linarith)

/-- Who sees an end, has no reason to sink and is strictly inside after the round has rested. -/
theorem restsQ (hv : v ≠ e ∧ v ≠ f) (so : SeesOpaque p v e ∨ SeesOpaque p v f) (nr : ¬ FiveQuietReason p v) (lq : SixGoalReturnsLoose q e f v) : q v = p v := by
  by_contra hm
  obtain ⟨-, -, -, -, -, h⟩ := C.sighted hv so hm
  exact (C.looseQ lq).2 (h.resolve_right nr).1

theorem nearS (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) : SixGoalInsideNear p j (q j) := by
  obtain ⟨v, hv⟩ := C.ins; exact C.R.quietNear hv hj.1 hj.2 so

/-- **After a long move with the fourth robot in sight.** -/
theorem longSeen (L : SixGoalInsideMovesLong o p e f x k r k h' (q x)) (hz : z ≠ e ∧ z ≠ f) (zx : z ≠ x) (zk : z ≠ k) (zr : z ≠ r) (all : ∀ v, (v ≠ e ∧ v ≠ f) → v = x ∨ v = k ∨ v = r ∨ v = z) (sz : SeesOpaque p x z) :
    SixGoalInsideMovesDead q e f := by
  have ho := C.R.old.ho
  have ho' : -o = 1 ∨ -o = -1 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have hp := C.R.inj
  have hl := C.R.old.lev
  obtain ⟨ck, cr⟩ := circ_ends (q := p) L.lev
  have kr : k ≠ r := fun h => by have h1 := L.ck; have h2 := L.cr; rw [h] at h1; linarith
  have rk : o * p r 0 < o * p k 0 := L.cr.trans L.ck
  have cz := L.seen z zx sz
  have lz := L.low z zx sz zk zr
  have xcol := sixGoalInsideMoves_cols ho L.lev L.cx L.up rk
  have zcol := sixGoalInsideMoves_cols ho L.lev cz lz rk
  have Xcol := sixGoalInsideMoves_cols ho L.lev L.cX L.dn rk
  have ke := C.R.old.low k L.ki.1 L.ki.2
  have onC : ∀ v, (v ≠ e ∧ v ≠ f) → OnCirc (p k) (p r) (p v) := fun v hv => by
    rcases all v hv with rfl | rfl | rfl | rfl
    exacts [L.cx, ck, cr, cz]
  have tri : ∀ {a b c : Fin n}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → (c ≠ e ∧ c ≠ f) → a ≠ b → a ≠ c → b ≠ c → turn (p a) (p b) (p c) ≠ 0 := fun ha hb hc ab ac bc =>
    fiveQuiet_three (onC _ ha) (onC _ hb) (onC _ hc) (hp.ne ab) (hp.ne ac) (hp.ne bc)
  have vis : ∀ {a b : Fin n}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → a ≠ b → SeesOpaque p a b := fun {a b} ha hb ab => by
    by_contra h
    obtain ⟨l, ll, l1, l2, B⟩ := C.blocker ha hb ab h
    exact tri ha ll.1 hb l1.symm ab l2 (fiveQuiet_between_turn B)
  -- the lines
  have tk : turn (p e) (p k) (p x) = 0 := sixGoalInsideMoves_turnB L.B
  have tk' : ∀ {Y : P}, OnCirc (p k) (p r) Y → Y 1 < p k 1 → turn (p e) (p k) Y = 0 → Y = p x := fun c1 c2 c3 => sixGoalInsideMoves_second L.lev ke.ne' c1 L.cx c2 L.up c3 tk
  have r1 : ∀ {Y Z : P}, OnCirc (p k) (p r) Y → OnCirc (p k) (p r) Z → Y 1 < p k 1 → Z 1 < p k 1 → turn (p f) (p r) Y = 0 → turn (p f) (p r) Z = 0 → Y = Z := fun c1 c2 c3 c4 c5 c6 =>
    sixGoalInsideMoves_second L.lev.symm (by rw [hl, ← L.lev]; exact ke.ne') (sixGoalInsideMoves_circSwap L.lev c1) (sixGoalInsideMoves_circSwap L.lev c2) (by rw [← L.lev]; exact c3) (by rw [← L.lev]; exact c4) c5 c6
  have nd : ∀ A B : P, turn A B B = 0 := fun A B => by unfold turn; ring
  have hh : h' = r ∨ h' = z := by
    rcases all h' L.hi' with h | h | h | h
    · exact absurd h L.hx'
    · have := L.ch'; rw [h] at this; linarith [L.ck]
    · exact Or.inl h
    · exact Or.inr h
  have tf : turn (p f) (p h') (p x) = 0 := sixGoalInsideMoves_turnB L.B'
  -- the three others see an end and have no reason to sink
  have soK := sixGoalEveryStart_ext C.R.old hp ho' L.ki.1 L.ki.2 (fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
    · linarith [xcol.2]
    · exact absurd rfl v3
    · linarith
    · linarith [zcol.2]) (C.D k L.ki.1 L.ki.2)
  have soR := sixGoalEveryStart_ext C.R.old hp ho L.ri.1 L.ri.2 (fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
    · linarith [xcol.1]
    · linarith
    · exact absurd rfl v3
    · linarith [zcol.1]) (C.D r L.ri.1 L.ri.2)
  have soZ : (SeesOpaque p z e ∨ SeesOpaque p z f) ∧ ¬ FiveQuietReason p z := by
    constructor
    · by_contra hb
      obtain ⟨na, nb⟩ := not_or.1 hb
      obtain ⟨a, -, la, -, az, -, -, -, -, B, -⟩ := sixGoalReturns_blind hp C.R.old hz.1 hz.2 na nb (C.D z hz.1 hz.2)
      have ta := sixGoalInsideMoves_turnB B
      have ac := (sixGoalCircle_betweenCol B (C.R.old.strict hz.1 hz.2).2).1
      rcases all a la.1 with rfl | rfl | rfl | rfl
      · exact tri L.ki la.1 hz L.kx zk.symm az (sixGoalInsideMoves_line3 (hp.ne L.xi.1.symm) (turnSwap tk) (nd _ _) ta)
      · exact zx (hp (tk' cz lz ta))
      · linarith [zcol.1]
      · exact az rfl
    · have lzE := C.R.old.low z hz.1 hz.2
      rintro (⟨a, az, -, a0, a1⟩ | ⟨a, b, -, -, a1, b1, a0, b0⟩)
      · rcases all a (C.innerLow (a1.trans lzE)) with rfl | rfl | rfl | rfl
        · exact zx (hp (sixGoalInsideMoves_sameCol L.lev cz L.cx lz L.up a0.symm))
        · linarith
        · linarith [L.lev]
        · exact az rfl
      · have lvl : ∀ a, p a 1 = p z 1 → p a 0 ≠ p z 0 → a = x := fun a a1 a0 => by
          rcases all a (C.innerLow (by rw [a1]; exact lzE)) with h | h | h | h
          · exact h
          · rw [h] at a1; linarith
          · rw [h, ← L.lev] at a1; linarith
          · rw [h] at a0; exact absurd rfl a0
        have e1 := lvl a a1 a0.ne
        have e2 := lvl b b1 b0.ne'
        rw [e1] at a0; rw [e2] at b0; linarith
  have so : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → (SeesOpaque p v e ∨ SeesOpaque p v f) ∧ ¬ FiveQuietReason p v := fun v hv vx => by
    rcases all v hv with rfl | rfl | rfl | rfl
    exacts [absurd rfl vx, soK, soR, soZ]
  have rest : ∀ {v}, SixGoalReturnsLoose q e f v → v ≠ x → q v = p v := fun {v} lv vx => C.restsQ (C.looseQ lv).1 (so v (C.looseQ lv).1 vx).1 (so v (C.looseQ lv).1 vx).2 lv
  have ord : ∀ {u v}, (u ≠ e ∧ u ≠ f) → (v ≠ e ∧ v ≠ f) → u ≠ x → v ≠ x → o * p u 0 < o * p v 0 → o * q u 0 < o * q v 0 := fun {u v} hu hv ux vx h =>
    sixGoalInside_order ho (C.nearS hu (so u hu ux).1) (C.nearS hv (so v hv vx).1) h
  -- an outermost robot that rests stays outermost
  have extK : q k = p k → ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ k → o * q v 0 < o * q k 0 := fun rk' v hv vk => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · rw [rk']; exact Xcol.2
    · exact absurd rfl vk
    · exact ord hv L.ki L.rx L.kx rk
    · exact ord hv L.ki zx L.kx zcol.2
  have extR : q r = p r → ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ r → o * q r 0 < o * q v 0 := fun rr v hv vr => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · rw [rr]; exact Xcol.1
    · exact ord L.ri hv L.rx L.kx rk
    · exact absurd rfl vr
    · exact ord L.ri hv L.rx zx zcol.1
  refine C.deadOf (fun y h1 h2 S => ?_) (fun i j li lj ij h => ?_) (fun one j lj u v hu hv uv uj vj u1 v1 u0 v0 => ?_)
  · obtain ⟨c1, c2, t1, t2⟩ := S.facts
    have i1 := (C.looseQ S.lh).1
    have i2 := (C.looseQ S.lg).1
    by_cases yx : y = x
    · subst yx
      rw [rest S.lh S.hy] at c1 t1
      rw [rest S.lg S.gy] at c2 t2
      rcases all h1 i1 with e1 | e1 | e1 | e1
      · exact S.hy e1
      · rw [e1] at t1; exact L.ne (tk' L.cX L.dn t1)
      · rw [e1] at c1; linarith [Xcol.1]
      rw [e1] at t1
      rcases all h2 i2 with e2 | e2 | e2 | e2
      · exact S.gy e2
      · rw [e2] at c2; linarith [Xcol.2]
      · rw [e2] at t2
        rcases hh with e3 | e3
        · rw [e3] at tf; exact L.ne (r1 L.cX L.cx L.dn L.up t2 tf)
        · rw [e3] at tf
          have xz : p y 1 < p z 1 := by
            have := L.B'; rw [e3] at this
            obtain ⟨u, u0, u1, -, e4⟩ := this
            have := C.R.old.low y L.xi.1 L.xi.2
            rw [e4, hl]; nlinarith
          have rz : q z = p z := by have := rest S.lh S.hy; rwa [e1] at this
          exact L.ne (sixGoalInsideMoves_cross hl.symm L.lev ke L.cx L.cX cz xz lz L.dn (fun h => C.injq.ne zx (by rw [rz, h])) tk (turnSwap tf) t2 t1).symm
      · exact S.hg (e1.trans e2.symm)
    by_cases ry : q y = p y
    · rw [ry] at c1 c2 t1 t2
      rcases all y S.yi with e0 | e0 | e0 | e0
      · exact yx e0
      · have := extK (by rw [← e0]; exact ry) h1 i1 (by rw [← e0]; exact S.hy)
        rw [← e0, ry] at this; linarith
      · have := extR (by rw [← e0]; exact ry) h2 i2 (by rw [← e0]; exact S.gy)
        rw [← e0, ry] at this; linarith
      subst e0
      have e1 : h1 = x := by
        by_contra e1
        rw [rest S.lh e1] at c1 t1
        rcases all h1 i1 with e2 | e2 | e2 | e2
        · exact e1 e2
        · rw [e2] at t1; exact zx (hp (tk' cz lz t1))
        · rw [e2] at c1; linarith [zcol.1]
        · exact S.hy e2
      have e2 : h2 ≠ x := fun h => S.hg (e1.trans h.symm)
      rw [rest S.lg e2] at c2 t2
      rcases all h2 i2 with e3 | e3 | e3 | e3
      · exact e2 e3
      · rw [e3] at c2; linarith [zcol.2]
      · rw [e3] at t2
        rcases hh with e4 | e4
        · rw [e4] at tf; exact zx (hp (r1 cz L.cx lz L.up t2 tf))
        · rw [e4] at tf
          exact tri L.ri L.xi hz L.rx zr.symm zx.symm (sixGoalInsideMoves_line3 (hp.ne hz.2.symm) (turnSwap t2) tf (nd _ _))
      · exact S.gy e3
    · by_cases e1 : h1 = x
      · have e2 : h2 ≠ x := fun h => S.hg (e1.trans h.symm)
        rw [rest S.lg e2] at t2
        exact C.swap.offE S.yi.symm (so y S.yi yx).1.symm ry S.gy i2.2 (vis S.yi i2 S.gy.symm) t2
      · rw [rest S.lh e1] at t1
        exact C.offE S.yi (so y S.yi yx).1 ry S.hy i1.1 (vis S.yi i1 S.hy.symm) t1
  · have key : ∀ i j, SixGoalReturnsLoose q e f i → SixGoalReturnsLoose q e f j → i ≠ j → q i 0 = q j 0 → j ≠ x := fun i j li lj ij h jx => by
      rw [rest li fun h => ij (h.trans jx.symm), jx] at h
      rcases all i (C.looseQ li).1 with e1 | e1 | e1 | e1
      · exact ij (e1.trans jx.symm)
      · rw [e1] at h; rw [h] at Xcol; exact lt_irrefl _ Xcol.2
      · rw [e1] at h; rw [h] at Xcol; exact lt_irrefl _ Xcol.1
      · rw [e1] at h
        have rz : q z = p z := by have := rest li fun h => ij (h.trans jx.symm); rwa [e1] at this
        exact zx (C.injq (rz.trans (sixGoalInsideMoves_sameCol L.lev cz L.cX lz L.dn h)))
    have ix := key j i lj li ij.symm h.symm
    have jx := key i j li lj ij h
    rw [rest li ix, rest lj jx] at h
    have h' : o * p i 0 = o * p j 0 := by rw [h]
    rcases all i (C.looseQ li).1 with rfl | rfl | rfl | rfl <;> rcases all j (C.looseQ lj).1 with rfl | rfl | rfl | rfl <;>
      first | exact ij rfl | exact ix rfl | exact jx rfl | linarith [zcol.1, zcol.2]
  · -- a robot that moved is not on the level of one that it saw
    have lev : ∀ {a b}, (a ≠ e ∧ a ≠ f) → (b ≠ e ∧ b ≠ f) → a ≠ x → a ≠ b → q a ≠ p a → p b 1 ≠ q a 1 := fun {a b} ha hb ax ab ma => by
      obtain ⟨-, -, -, M, -⟩ := C.sighted ha (so a ha ax).1 ma
      exact M.lev b ab.symm (vis ha hb ab)
    have nl : ∀ {a}, (a ≠ e ∧ a ≠ f) → a ≠ x → q a ≠ p a → ¬ SixGoalReturnsLoose q e f a := fun ha ax ma h => ma (rest h ax)
    by_cases jx : j = x
    · subst jx
      have key : ∀ a, (a ≠ e ∧ a ≠ f) → a ≠ j → q a 1 = q j 1 → q a ≠ p a ∨ a = z := fun a ha aj a1 => by
        by_cases ra : q a = p a
        · rw [ra] at a1
          rcases all a ha with e1 | e1 | e1 | e1
          · exact absurd e1 aj
          · rw [e1] at a1; exact absurd a1 L.dn.ne'
          · rw [e1, ← L.lev] at a1; exact absurd a1 L.dn.ne'
          · exact Or.inr e1
        · exact Or.inl ra
      by_cases ru : q u = p u
      · have e1 := (key u hu uj u1).resolve_left fun h => h ru
        have rv : q v ≠ p v := (key v hv vj v1).resolve_right fun h => uv (e1.trans h.symm)
        exact lev hv hu vj uv.symm rv (by rw [← ru, u1, v1])
      · by_cases rv : q v = p v
        · exact lev hu hv uj uv ru (by rw [← rv, u1, v1])
        · exact uv (one hu hv (nl hu uj ru) (nl hv vj rv))
    · have rj := rest lj jx
      rcases all j (C.looseQ lj).1 with e1 | e1 | e1 | e1
      · exact jx e1
      · subst e1; linarith [extK rj u hu uj]
      · subst e1; linarith [extR rj v hv vj]
      · subst e1
        have key : ∀ a, (a ≠ e ∧ a ≠ f) → a ≠ j → q a 1 = q j 1 → a = x := fun a ha aj a1 => by
          by_contra ax
          rw [rj] at a1
          by_cases ra : q a = p a
          · rw [ra] at a1
            rcases all a ha with e1 | e1 | e1 | e1
            · exact ax e1
            · rw [e1] at a1; linarith
            · rw [e1, ← L.lev] at a1; linarith
            · exact aj e1
          · exact lev ha hz ax aj ra a1.symm
        exact uv ((key u hu uj u1).trans (key v hv vj v1).symm)

/-- **After a long move with the fourth robot hidden** behind the robot `k`. -/
theorem longHidden (L : SixGoalInsideMovesLong o p e f x k r k r (q x)) (hz : z ≠ e ∧ z ≠ f) (zx : z ≠ x) (zk : z ≠ k) (zr : z ≠ r) (all : ∀ v, (v ≠ e ∧ v ≠ f) → v = x ∨ v = k ∨ v = r ∨ v = z) (Bz : StageInside.Between p x k z) :
    SixGoalInsideMovesDead q e f := by
  have ho := C.R.old.ho
  have ho' : -o = 1 ∨ -o = -1 := by rcases ho with h | h <;> rw [h] <;> norm_num
  have hp := C.R.inj
  have hl := C.R.old.lev
  have kr : k ≠ r := fun h => by have h1 := L.ck; have h2 := L.cr; rw [h] at h1; linarith
  have rk : o * p r 0 < o * p k 0 := L.cr.trans L.ck
  have Xcol := sixGoalInsideMoves_cols ho L.lev L.cX L.dn rk
  have ke := C.R.old.low k L.ki.1 L.ki.2
  have ze := C.R.old.low z hz.1 hz.2
  have kz : o * p k 0 < o * p z 0 := by
    obtain ⟨u, u0, u1, e0, -⟩ := Bz
    have h1 : o * p k 0 = o * p x 0 + u * (o * p z 0 - o * p x 0) := by rw [e0]; ring
    have h2 := L.ck
    have h3 : 0 < u * (o * p z 0 - o * p x 0) := by linarith
    have h4 := (mul_pos_iff_of_pos_left u0).1 h3
    nlinarith
  have kz1 : p k 1 < p z 1 := by
    obtain ⟨u, u0, u1, -, e1⟩ := Bz
    have h2 := L.up
    have h3 : 0 < u * (p z 1 - p x 1) := by linarith
    have h4 := (mul_pos_iff_of_pos_left u0).1 h3
    nlinarith
  have nd : ∀ A B : P, turn A B B = 0 := fun A B => by unfold turn; ring
  have nd' : ∀ A B : P, turn A B A = 0 := fun A B => by unfold turn; ring
  -- the line of `x`, `k`, `z`, `e`
  have tk : turn (p e) (p k) (p x) = 0 := sixGoalInsideMoves_turnB L.B
  have tz : turn (p z) (p k) (p x) = 0 := sixGoalInsideMoves_turnB Bz
  have tez : turn (p e) (p z) (p k) = 0 := by
    have := sixGoalInsideMoves_line3 (A := p k) (B := p x) (hp.ne L.kx) (X := p e) (Y := p z) (Z := p k) (by unfold turn at *; linarith) (by unfold turn at *; linarith) (nd' _ _)
    exact this
  have toK : ∀ {Y : P}, turn (p e) (p z) Y = 0 → turn (p e) (p k) Y = 0 := fun h => sixGoalInsideMoves_line3 (hp.ne hz.1.symm) (nd' _ _) tez h
  have tk' : ∀ {Y : P}, OnCirc (p k) (p r) Y → Y 1 < p k 1 → turn (p e) (p k) Y = 0 → Y = p x := fun c1 c2 c3 => sixGoalInsideMoves_second L.lev ke.ne' c1 L.cx c2 L.up c3 tk
  have ne' : ¬ SeesOpaque p k e := by
    refine sixGoalInsideMoves_hides (y := z) ⟨(p z 1 - p k 1) / (p e 1 - p k 1), div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_, ?_⟩ zk hz.1
    · have h0 : p e 1 - p k 1 ≠ 0 := by linarith
      unfold turn at tez
      field_simp; linear_combination -tez
    · have h0 : p e 1 - p k 1 ≠ 0 := by linarith
      field_simp; ring
  have soK : SeesOpaque p k f := by
    by_contra h
    obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest hp h
    obtain ⟨ce, cf⟩ := circ_ends (q := p) hl.symm
    have ll := sixGoalReturns_between hp C.R.old (C.D k L.ki.1 L.ki.2) (le_of_eq cf) L.ki.2 B
    have c1 := (sixGoalCircle_betweenCol (o := -o) B (by linarith [(C.R.old.strict L.ki.1 L.ki.2).1])).1
    have c2 : p k 1 < p l 1 := by obtain ⟨u, u0, u1, -, e1⟩ := B; rw [e1, hl]; nlinarith
    rcases all l ll.1 with rfl | rfl | rfl | rfl
    · linarith [L.up]
    · exact l1 rfl
    · linarith [L.lev]
    · linarith
  have rk' : q k = p k := by by_contra h; exact ne' (C.sighted L.ki (Or.inr soK) h).2.1
  have soZ := sixGoalEveryStart_ext C.R.old hp ho' hz.1 hz.2 (fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
    · linarith [L.ck]
    · linarith
    · linarith
    · exact absurd rfl v3) (C.D z hz.1 hz.2)
  have soR := sixGoalEveryStart_ext C.R.old hp ho L.ri.1 L.ri.2 (fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
    · linarith [L.cr]
    · linarith
    · exact absurd rfl v3
    · linarith) (C.D r L.ri.1 L.ri.2)
  have so : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → (SeesOpaque p v e ∨ SeesOpaque p v f) := fun v hv vx => by
    rcases all v hv with rfl | rfl | rfl | rfl
    exacts [absurd rfl vx, Or.inr soK, soR.1, soZ.1]
  have rest : ∀ {v}, SixGoalReturnsLoose q e f v → v ≠ x → q v = p v := fun {v} lv vx => by
    rcases all v (C.looseQ lv).1 with rfl | rfl | rfl | rfl
    exacts [absurd rfl vx, rk', C.restsQ L.ri soR.1 soR.2 lv, C.restsQ hz soZ.1 soZ.2 lv]
  have ord : ∀ {u v}, (u ≠ e ∧ u ≠ f) → (v ≠ e ∧ v ≠ f) → u ≠ x → v ≠ x → o * p u 0 < o * p v 0 → o * q u 0 < o * q v 0 := fun {u v} hu hv ux vx h =>
    sixGoalInside_order ho (C.nearS hu (so u hu ux)) (C.nearS hv (so v hv vx)) h
  have rk0 := ord L.ri L.ki L.rx L.kx rk
  have kz0 := ord L.ki hz L.kx zx kz
  have xk0 : o * q x 0 < o * q k 0 := by rw [rk']; exact Xcol.2
  have extZ : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ z → o * q v 0 < o * q z 0 := fun v hv vz => by
    rcases all v hv with rfl | rfl | rfl | rfl
    exacts [xk0.trans kz0, kz0, rk0.trans kz0, absurd rfl vz]
  have extR : q r = p r → ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ r → o * q r 0 < o * q v 0 := fun rr v hv vr => by
    rcases all v hv with rfl | rfl | rfl | rfl
    exacts [by rw [rr]; exact Xcol.1, rk0, absurd rfl vr, rk0.trans kz0]
  refine C.deadOf (fun y h1 h2 S => ?_) (fun i j li lj ij h => ?_) (fun one j lj u v hu hv uv uj vj u1 v1 u0 v0 => ?_)
  · obtain ⟨c1, c2, t1, t2⟩ := S.facts
    have i1 := (C.looseQ S.lh).1
    have i2 := (C.looseQ S.lg).1
    rcases all y S.yi with e0 | e0 | e0 | e0
    · subst e0
      rw [rest S.lh S.hy] at c1 t1
      rcases all h1 i1 with e1 | e1 | e1 | e1
      · exact S.hy e1
      · rw [e1] at t1; exact L.ne (tk' L.cX L.dn t1)
      · rw [e1] at c1; linarith [Xcol.1]
      · rw [e1] at t1; exact L.ne (tk' L.cX L.dn (toK t1))
    · subst e0
      have c3 : q y 1 < q h2 1 := by
        obtain ⟨u, u0, u1, -, e1⟩ := S.B'
        rw [e1, C.R.ef, rk', hl]; nlinarith
      rw [rk'] at c3
      rcases all h2 i2 with e1 | e1 | e1 | e1
      · rw [e1] at c3; linarith [L.dn]
      · exact S.gy e1
      · rw [e1, rest (e1 ▸ S.lg) L.rx] at c3; linarith [L.lev]
      · rw [e1] at c2; linarith
    · subst e0
      have e2 : h2 = x := by
        rcases all h2 i2 with e1 | e1 | e1 | e1
        · exact e1
        · rw [e1] at c2; linarith
        · exact absurd e1 S.gy
        · rw [e1] at c2; linarith
      have e1 : h1 ≠ x := fun h => S.hg (h.trans e2.symm)
      have ry : q y ≠ p y := fun h => by have := extR h x L.xi L.rx.symm; rw [e2] at c2; linarith
      rw [rest S.lh e1] at t1
      have t3 : turn (p e) (p k) (q y) = 0 := by
        rcases all h1 i1 with e3 | e3 | e3 | e3
        · exact absurd e3 e1
        · rwa [e3] at t1
        · exact absurd e3 S.hy
        · rw [e3] at t1; exact toK t1
      refine C.offE L.ri soR.1 ry kr L.ki.1 ?_ t3
      by_contra ns
      obtain ⟨l, ll, l1, l2, B⟩ := C.blocker L.ri L.ki kr.symm ns
      obtain ⟨u, -, -, -, f1⟩ := B
      rw [L.lev, sub_self, mul_zero, add_zero] at f1
      rcases all l ll.1 with rfl | rfl | rfl | rfl
      · linarith [L.up, L.lev]
      · exact l2 rfl
      · exact l1 rfl
      · linarith [L.lev]
    · subst e0; linarith [extZ h1 i1 S.hy]
  · have key : ∀ i j, SixGoalReturnsLoose q e f i → SixGoalReturnsLoose q e f j → i ≠ j → q i 0 = q j 0 → j ≠ x := fun i j li lj ij h jx => by
      have h' : o * q i 0 = o * q j 0 := by rw [h]
      have ix : i ≠ x := fun h => ij (h.trans jx.symm)
      rw [jx] at h'
      rcases all i (C.looseQ li).1 with e1 | e1 | e1 | e1
      · exact ix e1
      · rw [e1] at h'; linarith
      · subst e1; linarith [extR (rest li ix) x L.xi L.rx.symm]
      · subst e1; linarith [extZ x L.xi zx.symm]
    have ix := key j i lj li ij.symm h.symm
    have jx := key i j li lj ij h
    have h' : o * q i 0 = o * q j 0 := by rw [h]
    rcases all i (C.looseQ li).1 with rfl | rfl | rfl | rfl <;> rcases all j (C.looseQ lj).1 with rfl | rfl | rfl | rfl <;>
      first | exact ij rfl | exact ix rfl | exact jx rfl | linarith
  · rcases all j (C.looseQ lj).1 with e1 | e1 | e1 | e1
    · subst e1
      have key : ∀ a, (a ≠ e ∧ a ≠ f) → a ≠ j → q a 1 = q j 1 → ¬ SixGoalReturnsLoose q e f a := fun a ha aj a1 la => by
        rw [rest la aj] at a1
        have := L.dn
        rcases all a ha with e1 | e1 | e1 | e1
        · exact aj e1
        · rw [e1] at a1; linarith
        · rw [e1, ← L.lev] at a1; linarith
        · rw [e1] at a1; linarith
      exact uv (one hu hv (key u hu uj u1) (key v hv vj v1))
    · subst e1
      rcases all u hu with e2 | e2 | e2 | e2
      · rw [e2] at u0; linarith
      · exact uj e2
      · rw [e2] at u0; linarith
      · subst e2
        by_cases ru : q u = p u
        · rw [ru, rk'] at u1; linarith
        · obtain ⟨-, -, -, M, -⟩ := C.sighted hz soZ.1 ru
          refine M.lev j uj.symm ?_ (by rw [← rk', u1])
          by_contra ns
          obtain ⟨l, ll, l1, l2, B⟩ := C.blocker hz L.ki uj ns
          have b1 := (sixGoalCircle_betweenCol (o := -o) B (by linarith)).2
          rcases all l ll.1 with rfl | rfl | rfl | rfl
          · linarith [L.ck]
          · exact l2 rfl
          · linarith
          · exact l1 rfl
    · subst e1; linarith [extR (rest lj L.rx) v hv vj]
    · subst e1; linarith [extZ u hu uj]

/-- **After a long move of a robot that saw neither end** nobody loses sight of both ends before a robot leaves a rational place of the circle. -/
theorem long (L : SixGoalInsideMovesLong o p e f x k r h h' (q x)) : SixGoalInsideMovesDead q e f := by
  have kr : k ≠ r := fun h => by have h1 := L.ck; have h2 := L.cr; rw [h] at h1; linarith
  obtain ⟨z, hz, zx, zk, zr, all⟩ := sixGoalInsideMoves_fourth C.four L.xi L.ki L.ri L.kx.symm L.rx.symm kr
  have all' : ∀ v, (v ≠ f ∧ v ≠ e) → v = x ∨ v = r ∨ v = k ∨ v = z := fun v hv => by have := all v hv.symm; tauto
  have hh : h = k ∨ h = z := by
    rcases all h L.hi with e1 | e1 | e1 | e1
    · exact absurd e1 L.hx
    · exact Or.inl e1
    · have := L.ch; rw [e1] at this; linarith [L.cr]
    · exact Or.inr e1
  have hh' : h' = r ∨ h' = z := by
    rcases all h' L.hi' with e1 | e1 | e1 | e1
    · exact absurd e1 L.hx'
    · have := L.ch'; rw [e1] at this; linarith [L.ck]
    · exact Or.inl e1
    · exact Or.inr e1
  have back : SixGoalInsideMovesDead q f e → SixGoalInsideMovesDead q e f := sixGoalInsideMoves_deadSwap (Pair.swap C.R.new)
  by_cases sz : SeesOpaque p x z
  · rcases hh with rfl | rfl
    · exact C.longSeen L hz zx zk zr all sz
    · have e1 : h' = r := hh'.resolve_right fun e1 => by have h1 := L.ch; have h2 := L.ch'; rw [e1] at h2; linarith
      subst e1
      exact back (C.swap.longSeen L.swap hz.symm zx zr zk all' sz)
  · have e1 : h = k := hh.resolve_right fun e1 => sz (e1 ▸ L.sh)
    have e2 : h' = r := hh'.resolve_right fun e1 => sz (e1 ▸ L.sh')
    subst e1 e2
    obtain ⟨l, ll, l1, l2, B⟩ := C.blocker L.xi hz zx.symm sz
    rcases all l ll.1 with rfl | rfl | rfl | rfl
    · exact absurd rfl l1
    · exact C.longHidden L hz zx zk zr all B
    · exact back (C.swap.longHidden L.swap hz.symm zx zr zk all' B)
    · exact absurd rfl l2

end SixGoalInsideMovesClean

end LongMove

/-! ## Nobody outside: the short blind moves -/

section ShortMoves

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o t : ℝ} {e f g h' k' v w x y z r : Fin n} {X : P}

/-- `g` is the only robot between the ends that is strictly on the side of `e` from `x`. -/
def SixGoalInsideMovesSolo (o : ℝ) (p : Config n) (e f x g : Fin n) : Prop :=
  (g ≠ e ∧ g ≠ f) ∧ g ≠ x ∧ o * p x 0 < o * p g 0 ∧ ∀ v, v ≠ e → v ≠ f → v ≠ x → v ≠ g → o * p v 0 ≤ o * p x 0

/-- The robots other than `x`, `g` between the ends that are higher than `g`, and those that are not lower. -/
def sixGoalInsideMovesHigh (p : Config n) (e f x g : Fin n) : ℕ :=
  ((fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ p g 1 < p v 1).card + ((fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ p g 1 ≤ p v 1).card

/-- `v` is level with `g`, and `x` is on the circle over `g`, `v`. -/
def SixGoalInsideMovesOver (p : Config n) (e f x g v : Fin n) : Prop := (v ≠ e ∧ v ≠ f) ∧ (v ≠ x ∧ v ≠ g) ∧ p v 1 = p g 1 ∧ OnCirc (p g) (p v) (p x)

/-- The place of `x` on the circles over `g` and a robot level with it: `0` in a column with another robot, else `2` at a rational place, `0` at another place, and `1` off these circles. -/
def sixGoalInsideMovesMark (p : Config n) (e f x g : Fin n) : ℕ :=
  if ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0 then 0 else if ∃ v, SixGoalInsideMovesOver p e f x g v ∧ FiveSingleBlindRat (p g) (p v) (p x) then 2 else if ∃ v, SixGoalInsideMovesOver p e f x g v then 0 else 1

/-- **What `x` can still do on the line through the end `e` and `g`**: `0` if it is not on this line, or `g` is on the circle or not the only robot on its side. -/
def sixGoalInsideMovesLine (o : ℝ) (p : Config n) (e f x g : Fin n) : ℕ :=
  if SixGoalInsideMovesSolo o p e f x g ∧ ¬ OnCirc (p e) (p f) (p g) ∧ turn (p e) (p g) (p x) = 0 then 1 + (4 * sixGoalInsideMovesHigh p e f x g + sixGoalInsideMovesMark p e f x g) else 0

/-- The sum over all pairs and both ends. -/
def sixGoalInsideMovesLines (o : ℝ) (p : Config n) (e f : Fin n) : ℕ :=
  ∑ v ∈ fiveQuietInner e f ×ˢ fiveQuietInner e f, (sixGoalInsideMovesLine o p e f v.1 v.2 + sixGoalInsideMovesLine (-o) p f e v.1 v.2)

/-- The pairs of robots between the ends in different columns, in this order. -/
def sixGoalInsideMovesOrder (p : Config n) (e f : Fin n) : Finset (Fin n × Fin n) := (fiveQuietInner e f ×ˢ fiveQuietInner e f).filter fun v => p v.1 0 < p v.2 0

theorem sixGoalInsideMoves_markLe (p : Config n) (e f x g : Fin n) : sixGoalInsideMovesMark p e f x g ≤ 2 := by
  unfold sixGoalInsideMovesMark; split_ifs <;> omega

theorem sixGoalInsideMoves_lineLe (four : (fiveQuietInner e f).card = 4) : sixGoalInsideMovesLine o p e f x g ≤ 35 := by
  have h1 := sixGoalInsideMoves_markLe p e f x g
  have h2 : sixGoalInsideMovesHigh p e f x g ≤ 4 + 4 := Nat.add_le_add ((Finset.card_filter_le _ _).trans four.le) ((Finset.card_filter_le _ _).trans four.le)
  unfold sixGoalInsideMovesLine
  split_ifs <;> omega

theorem sixGoalInsideMoves_linesLe (four : (fiveQuietInner e f).card = 4) : sixGoalInsideMovesLines o p e f ≤ 1120 := by
  have h := Finset.sum_le_card_nsmul (fiveQuietInner e f ×ˢ fiveQuietInner e f) (fun v => sixGoalInsideMovesLine o p e f v.1 v.2 + sixGoalInsideMovesLine (-o) p f e v.1 v.2) 70 fun v _ => by
    have h1 := sixGoalInsideMoves_lineLe (o := o) (p := p) (x := v.1) (g := v.2) four
    have h2 := sixGoalInsideMoves_lineLe (o := -o) (p := p) (e := f) (f := e) (x := v.1) (g := v.2) (by rw [sixGoalInsideMoves_innerSwap]; exact four)
    show _ + _ ≤ 70
    omega
  rw [Finset.card_product, four, smul_eq_mul] at h
  exact h

theorem sixGoalInsideMoves_orderLe (four : (fiveQuietInner e f).card = 4) : (sixGoalInsideMovesOrder p e f).card ≤ 16 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, four]

namespace SixGoalInsideMovesClean

variable (C : SixGoalInsideMovesClean χ col τ s o p q e f)
include C

theorem blind (hx : x ≠ e ∧ x ≠ f) (na : ¬ SeesOpaque p x e) (nb : ¬ SeesOpaque p x f) (hm : q x ≠ p x) : ∃ k r h h', SixGoalInsideMovesBlind o p e f x k r h h' (q x) := by
  have h1 := C.R.new.low x hx.1 hx.2
  have h2 := C.R.at' x
  rw [C.R.ee, h2] at h1
  rw [h2] at hm ⊢
  exact sixGoalInsideMoves_blind C.R.ch C.R.inj C.R.old C.four.le C.R.sg (C.D x hx.1 hx.2) hx.1 hx.2 na nb hm h1

/-- The only robot on its side sees an end and has no reason to sink; so it rests or goes to the circle. -/
theorem soloRests (S : SixGoalInsideMovesSolo o p e f x g) (_hx : x ≠ e ∧ x ≠ f) (lq : SixGoalReturnsLoose q e f g) : q g = p g := by
  obtain ⟨gi, gx, g0, out⟩ := S
  have ho' : -o = 1 ∨ -o = -1 := by rcases C.R.old.ho with h | h <;> rw [h] <;> norm_num
  obtain ⟨h1, h2⟩ := sixGoalEveryStart_ext C.R.old C.R.inj ho' gi.1 gi.2 (fun v v1 v2 v3 => by
    by_cases vx : v = x
    · rw [vx]; linarith
    · have := out v v1 v2 vx v3; linarith) (C.D g gi.1 gi.2)
  exact C.restsQ gi h1 h2 lq

theorem soloSees (S : SixGoalInsideMovesSolo o p e f x g) (hx : x ≠ e ∧ x ≠ f) : SeesOpaque p x g := by
  by_contra ns
  obtain ⟨l, ll, l1, l2, B⟩ := C.blocker hx S.1 S.2.1.symm ns
  have h1 := (sixGoalCircle_betweenCol B S.2.2.1).1
  linarith [S.2.2.2 l ll.1.1 ll.1.2 l1 l2]

theorem soloHigher (S : SixGoalInsideMovesSolo o p e f x g) (_hx : x ≠ e ∧ x ≠ f) (ht : turn (p e) (p g) (p x) = 0) : p x 1 < p g 1 := by
  have g0 := S.2.2.1
  have g2 := (C.R.old.strict S.1.1 S.1.2).2
  have g1 := C.R.old.low g S.1.1 S.1.2
  unfold turn at ht
  by_contra h
  push Not at h
  rcases C.R.old.ho with ho | ho <;> rw [ho] at g0 g2 <;> nlinarith

/-- **A robot that moves goes down, or it lands lower than `g`**, if `x` is on the line through `e` and `g`. -/
theorem drops (S : SixGoalInsideMovesSolo o p e f x g) (hx : x ≠ e ∧ x ≠ f) (ht : turn (p e) (p g) (p x) = 0) (hv : v ≠ e ∧ v ≠ f) (vx : v ≠ x) (vg : v ≠ g) (hm : q v ≠ p v) : q v 1 < p v 1 ∨ q v 1 < p g 1 := by
  by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
  · exact Or.inl (C.sighted hv so hm).2.2.2.2.1
  right
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, r, h, h', B⟩ := C.blind hv na nb hm
  have xg := C.soloHigher S hx ht
  have c1 := B.T.ck; have c2 := B.T.cr
  have kr : k ≠ r := fun h => by rw [h] at c1; linarith
  have dn := B.dn
  have lev := B.T.lev
  by_cases k1 : k = g
  · rwa [k1] at dn
  by_cases r1 : r = g
  · rwa [lev, r1] at dn
  by_cases k2 : k = x
  · rw [k2] at dn; linarith
  by_cases r2 : r = x
  · rw [lev, r2] at dn; linarith
  exact (C.five hv B.ki B.ri S.1 hx B.T.nk.symm B.T.nr.symm vg vx kr k1 k2 r1 r2 S.2.1).elim

theorem high (S : SixGoalInsideMovesSolo o p e f x g) (hx : x ≠ e ∧ x ≠ f) (ht : turn (p e) (p g) (p x) = 0) (rg : q g = p g) : sixGoalInsideMovesHigh q e f x g ≤ sixGoalInsideMovesHigh p e f x g ∧
    (sixGoalInsideMovesHigh q e f x g = sixGoalInsideMovesHigh p e f x g → ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → v ≠ g → (q v 1 = q g 1 ∨ p v 1 = p g 1) → q v = p v) := by
  have s1 : ((fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ q g 1 < q v 1) ⊆ (fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ p g 1 < p v 1 := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨h1, h2, ?_⟩
    rw [rg] at h3
    by_cases hm : q v = p v
    · rwa [hm] at h3
    · rcases C.drops S hx ht (fiveQuiet_inner.1 h1) h2.1 h2.2 hm with h | h <;> linarith
  have s2 : ((fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ q g 1 ≤ q v 1) ⊆ (fiveQuietInner e f).filter fun v => (v ≠ x ∧ v ≠ g) ∧ p g 1 ≤ p v 1 := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨h1, h2, ?_⟩
    rw [rg] at h3
    by_cases hm : q v = p v
    · rwa [hm] at h3
    · rcases C.drops S hx ht (fiveQuiet_inner.1 h1) h2.1 h2.2 hm with h | h <;> linarith
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  refine ⟨Nat.add_le_add c1 c2, fun h v hv vx vg lv => ?_⟩
  unfold sixGoalInsideMovesHigh at h
  have e1 := Finset.eq_of_subset_of_card_le s1 (by omega)
  have e2 := Finset.eq_of_subset_of_card_le s2 (by omega)
  have m1 := Finset.ext_iff.1 e1 v
  have m2 := Finset.ext_iff.1 e2 v
  simp only [Finset.mem_filter, fiveQuiet_inner, hv, vx, vg, ne_eq, not_false_eq_true, and_self, true_and, rg] at m1 m2
  have lp : p v 1 = p g 1 := by
    rcases lv with h | h
    · rw [rg] at h
      refine le_antisymm (not_lt.1 fun h' => ?_) (m2.1 h.ge)
      have := m1.2 h'; linarith
    · exact h
  by_contra hm
  have := m2.2 lp.ge
  rcases C.drops S hx ht hv vx vg hm with h | h <;> linarith

/-- **A blind step of `x` with nobody in its column** and `g` the only robot on its side lowers the mark, if nobody level with `g` moves. -/
theorem markLt (S : SixGoalInsideMovesSolo o p e f x g) (hx : x ≠ e ∧ x ≠ f) (rg : q g = p g) (B : SixGoalInsideMovesBlind o p e f x k r h h' (q x)) (_nr : SixGoalInsideNear p x (q x)) (hm : q x ≠ p x)
    (tp : turn (p e) (p g) (p x) = 0) (tq : turn (p e) (p g) (q x) = 0) (lv : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → v ≠ g → (q v 1 = q g 1 ∨ p v 1 = p g 1) → q v = p v)
    (no : ¬ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0) (no' : ¬ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ q v 0 = q x 0) : sixGoalInsideMovesMark q e f x g < sixGoalInsideMovesMark p e f x g := by
  have ho := C.R.old.ho
  obtain ⟨gi, gx, g0, out⟩ := S
  have kg : k = g := by
    by_contra h
    have h1 := B.T.ck; linarith [out k B.ki.1 B.ki.2 B.T.nk h]
  subst kg
  have rk : r ≠ k := fun h => by have h1 := B.T.cr; rw [h] at h1; linarith
  have lev := B.T.lev
  have rr : q r = p r := lv r B.ri B.T.nr rk (Or.inr lev.symm)
  have ke := C.R.old.low k gi.1 gi.2
  have up := B.up
  -- `r` is the only robot level with `g`
  have uniq : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ x → v ≠ k → p v 1 = p k 1 → v = r := fun v hv vx vk v1 => by
    by_contra vr
    by_cases sv : SeesOpaque p x v
    · linarith [B.low v vx sv vk vr]
    obtain ⟨l, ll, l1, l2, Bl⟩ := C.blocker hx hv vx.symm sv
    by_cases lk : l = k
    · subst lk
      have := (sixGoalUnseen_weak (o := -o) Bl (by linarith [out v hv.1 hv.2 vx vk])).1
      linarith
    by_cases lr : l = r
    · subst lr
      obtain ⟨u, u0, u1, -, e1⟩ := Bl
      rw [← lev, v1] at e1; nlinarith
    exact C.five hx gi hv B.ri ll.1 gx.symm vx.symm B.T.nr.symm l1.symm vk.symm rk.symm (Ne.symm lk) vr l2.symm (Ne.symm lr)
  have ovr : ∀ v, SixGoalInsideMovesOver p e f x k v → v = r := fun v h => uniq v h.1 h.2.1.1 h.2.1.2 h.2.2.1
  have ovr' : ∀ v, SixGoalInsideMovesOver q e f x k v → v = r := fun v h => by
    have h1 := h.2.2.1
    rw [lv v h.1 h.2.1.1 h.2.1.2 (Or.inl h1), rg] at h1
    exact uniq v h.1 h.2.1.1 h.2.1.2 h1
  unfold sixGoalInsideMovesMark
  rw [ite_eq_right no, ite_eq_right no']
  by_cases cx : OnCirc (p k) (p r) (p x)
  · have cX : ¬ OnCirc (p k) (p r) (q x) := fun h => hm (sixGoalInsideMoves_second lev ke.ne' h cx B.dn up tq tp)
    have hR := B.rat cx cX
    have n0 : ¬ ∃ v, SixGoalInsideMovesOver q e f x k v := fun ⟨v, h⟩ => by
      have h1 := h.2.2.2
      rw [ovr' v h, rg, rr] at h1; exact cX h1
    have n1 : ¬ ∃ v, SixGoalInsideMovesOver q e f x k v ∧ FiveSingleBlindRat (q k) (q v) (q x) := fun ⟨v, h, _⟩ => n0 ⟨v, h⟩
    have y1 : ∃ v, SixGoalInsideMovesOver p e f x k v ∧ FiveSingleBlindRat (p k) (p v) (p x) := ⟨r, ⟨B.ri, ⟨B.T.nr, rk⟩, lev.symm, cx⟩, hR⟩
    rw [ite_eq_right n1, ite_eq_right n0, ite_eq_left y1]
    norm_num
  · have xl := C.R.old.low x hx.1 hx.2
    have cX : OnCirc (p k) (p r) (q x) := (B.down cx).resolve_right fun h => by
      rcases h with ⟨a, a1, -, a2, a3⟩ | ⟨a, b, -, -, a1, b1, a0, b0⟩
      · exact no ⟨a, C.innerLow (a3.trans xl), a1, a2⟩
      · have key : ∀ a, p a 1 = p x 1 → o * p x 0 < o * p a 0 → False := fun a a1 a0 => by
          have ax : a ≠ x := fun h => by rw [h] at a0; exact lt_irrefl _ a0
          have ai := C.innerLow (by rw [a1]; exact xl)
          by_cases ak : a = k
          · rw [ak] at a1; linarith
          · linarith [out a ai.1 ai.2 ax ak]
        rcases ho with ho | ho
        · exact key b b1 (by rw [ho]; linarith)
        · exact key a a1 (by rw [ho]; linarith)
    have hR := (B.kind.resolve_right fun h => cx h.1).2.2 cX
    have n0 : ¬ ∃ v, SixGoalInsideMovesOver p e f x k v := fun ⟨v, h⟩ => by
      have h1 := h.2.2.2
      rw [ovr v h] at h1; exact cx h1
    have n1 : ¬ ∃ v, SixGoalInsideMovesOver q e f x k v ∧ FiveSingleBlindRat (q k) (q v) (q x) := fun ⟨v, h, h'⟩ => by
      rw [ovr' v h, rg, rr] at h'; exact hR h'
    have n2 : ¬ ∃ v, SixGoalInsideMovesOver p e f x k v ∧ FiveSingleBlindRat (p k) (p v) (p x) := fun ⟨v, h, _⟩ => n0 ⟨v, h⟩
    have y1 : ∃ v, SixGoalInsideMovesOver q e f x k v := ⟨r, B.ri, ⟨B.T.nr, rk⟩, by rw [rr, rg, lev], by rw [rr, rg]; exact cX⟩
    rw [ite_eq_right n1, ite_eq_left y1, ite_eq_right n2, ite_eq_right n0]
    norm_num

/-- **The number of one line never goes up**, as long as all steps are short and the order of the columns stays; it goes down in a blind step if `x` has nobody in its column. -/
theorem line (nr : ∀ j, (j ≠ e ∧ j ≠ f) → SixGoalInsideNear p j (q j)) (ord : ∀ i j, (i ≠ e ∧ i ≠ f) → (j ≠ e ∧ j ≠ f) → (p i 0 < p j 0 ↔ q i 0 < q j 0)) (hx : x ≠ e ∧ x ≠ f) :
    sixGoalInsideMovesLine o q e f x g ≤ sixGoalInsideMovesLine o p e f x g ∧
      (SixGoalInsideMovesSolo o p e f x g → q x ≠ p x → ¬ SeesOpaque p x e → ¬ SeesOpaque p x f → 0 < sixGoalInsideMovesLine o p e f x g ∧
        ((¬ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0) ∨ ¬ (SixGoalInsideMovesSolo o q e f x g ∧ ¬ OnCirc (q e) (q f) (q g) ∧ turn (q e) (q g) (q x) = 0) → sixGoalInsideMovesLine o q e f x g < sixGoalInsideMovesLine o p e f x g)) := by
  have ho := C.R.old.ho
  have ordo : ∀ i j, (i ≠ e ∧ i ≠ f) → (j ≠ e ∧ j ≠ f) → (o * p i 0 < o * p j 0 ↔ o * q i 0 < o * q j 0) := fun i j hi hj => by
    rcases ho with h | h <;> rw [h]
    · simpa only [one_mul] using ord i j hi hj
    · simpa only [neg_mul, one_mul, neg_lt_neg_iff] using ord j i hj hi
  have solo : SixGoalInsideMovesSolo o q e f x g → SixGoalInsideMovesSolo o p e f x g := fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, (ordo x g hx h1).2 h3, fun v v1 v2 v3 v4 => not_lt.1 fun h => not_lt.2 (h4 v v1 v2 v3 v4) ((ordo x v hx ⟨v1, v2⟩).1 h)⟩
  have tieiff : (∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ q v 0 = q x 0) ↔ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0 := by
    refine exists_congr fun v => and_congr_right fun hv => and_congr_right fun _ => ?_
    have h1 := ord v x hv hx
    have h2 := ord x v hx hv
    constructor <;> intro h <;> refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · have := h2.1 h'; linarith
    · have := h1.1 h'; linarith
    · have := h2.2 h'; linarith
    · have := h1.2 h'; linarith
  -- a blind robot is on the line
  have onLine : SixGoalInsideMovesSolo o p e f x g → q x ≠ p x → ¬ SeesOpaque p x e → ¬ SeesOpaque p x f → turn (p e) (p g) (p x) = 0 ∧ ¬ OnCirc (p e) (p f) (p g) := fun S hm na nb => by
    obtain ⟨k, r, h, h', B⟩ := C.blind hx na nb hm
    have hg : h = g := by
      by_contra hh
      have h1 := B.T.ch; linarith [S.2.2.2 h B.T.nh.2.1 B.T.nh.2.2 B.T.nh.1 hh]
    subst hg
    exact ⟨sixGoalInsideMoves_turnB B.T.B, B.lh.2.2⟩
  by_cases cq : SixGoalInsideMovesSolo o q e f x g ∧ ¬ OnCirc (q e) (q f) (q g) ∧ turn (q e) (q g) (q x) = 0
  swap
  · have e0 : sixGoalInsideMovesLine o q e f x g = 0 := ite_eq_right cq
    rw [e0]
    refine ⟨Nat.zero_le _, fun S hm na nb => ?_⟩
    obtain ⟨h1, h2⟩ := onLine S hm na nb
    have : 0 < sixGoalInsideMovesLine o p e f x g := by unfold sixGoalInsideMovesLine; rw [ite_eq_left ⟨S, h2, h1⟩]; omega
    exact ⟨this, fun _ => this⟩
  obtain ⟨Sq, oq, tq⟩ := cq
  have S := solo Sq
  have lq : SixGoalReturnsLoose q e f g := C.toQ S.1 (by rwa [C.R.ee, C.R.ef] at oq)
  have rg := C.soloRests S hx lq
  have op : ¬ OnCirc (p e) (p f) (p g) := by rwa [C.R.ee, C.R.ef, rg] at oq
  have tq' : turn (p e) (p g) (q x) = 0 := by rwa [C.R.ee, rg] at tq
  have hid : q x ≠ p x → ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f := fun hm => by
    rw [← not_or]
    exact fun so => C.offE hx so hm S.2.1 S.1.1 (C.soloSees S hx) tq'
  have tp : turn (p e) (p g) (p x) = 0 := by
    by_cases hm : q x = p x
    · rwa [hm] at tq'
    · exact (onLine S hm (hid hm).1 (hid hm).2).1
  have eq : sixGoalInsideMovesLine o q e f x g = 1 + (4 * sixGoalInsideMovesHigh q e f x g + sixGoalInsideMovesMark q e f x g) := ite_eq_left ⟨Sq, oq, tq⟩
  have ep : sixGoalInsideMovesLine o p e f x g = 1 + (4 * sixGoalInsideMovesHigh p e f x g + sixGoalInsideMovesMark p e f x g) := ite_eq_left ⟨S, op, tp⟩
  obtain ⟨H1, H2⟩ := C.high S hx tp rg
  have mq := sixGoalInsideMoves_markLe q e f x g
  have main : sixGoalInsideMovesHigh q e f x g = sixGoalInsideMovesHigh p e f x g → sixGoalInsideMovesMark q e f x g ≤ sixGoalInsideMovesMark p e f x g ∧
      (q x ≠ p x → (¬ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0) → sixGoalInsideMovesMark q e f x g < sixGoalInsideMovesMark p e f x g) := fun h => by
    have lv := H2 h
    have st : q x ≠ p x → (¬ ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0) → sixGoalInsideMovesMark q e f x g < sixGoalInsideMovesMark p e f x g := fun hm no => by
      obtain ⟨k, r, h, h', B⟩ := C.blind hx (hid hm).1 (hid hm).2 hm
      exact C.markLt S hx rg B (nr x hx) hm tp tq' lv no fun h => no (tieiff.1 h)
    refine ⟨?_, st⟩
    by_cases no : ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0
    · have : sixGoalInsideMovesMark q e f x g = 0 := ite_eq_left (tieiff.2 no)
      omega
    by_cases hm : q x = p x
    · have ov : ∀ v, SixGoalInsideMovesOver q e f x g v ↔ SixGoalInsideMovesOver p e f x g v := fun v => by
        unfold SixGoalInsideMovesOver
        refine and_congr_right fun hv => and_congr_right fun h1 => ?_
        constructor
        · rintro ⟨h2, h3⟩
          have e1 := lv v hv h1.1 h1.2 (Or.inl h2)
          rw [e1, rg] at h2 h3; rw [hm] at h3; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩
          have e1 := lv v hv h1.1 h1.2 (Or.inr h2)
          rw [e1, rg, hm]; exact ⟨h2, h3⟩
      refine le_of_eq ?_
      unfold sixGoalInsideMovesMark
      simp only [tieiff, ov]
      have : (∃ v, SixGoalInsideMovesOver p e f x g v ∧ FiveSingleBlindRat (q g) (q v) (q x)) ↔ ∃ v, SixGoalInsideMovesOver p e f x g v ∧ FiveSingleBlindRat (p g) (p v) (p x) := by
        refine exists_congr fun v => and_congr_right fun h => ?_
        rw [lv v h.1 h.2.1.1 h.2.1.2 (Or.inr h.2.2.1), rg, hm]
      simp only [this]
    · exact (st hm no).le
  refine ⟨?_, fun _ hm na nb => ⟨by rw [ep]; omega, fun h => ?_⟩⟩
  · rw [eq, ep]
    rcases H1.lt_or_eq with h | h
    · omega
    · have := (main h).1; omega
  · have no := h.resolve_right fun h => h ⟨Sq, oq, tq⟩
    rw [eq, ep]
    rcases H1.lt_or_eq with h | h
    · omega
    · have := (main h).2 hm no; omega

/-- **The sum of the lines never goes up while all steps are short and the order stays, and it goes down in every round with a blind move.** -/
theorem lines (nr : ∀ j, (j ≠ e ∧ j ≠ f) → SixGoalInsideNear p j (q j)) (ord : ∀ i j, (i ≠ e ∧ i ≠ f) → (j ≠ e ∧ j ≠ f) → (p i 0 < p j 0 ↔ q i 0 < q j 0)) :
    sixGoalInsideMovesLines o q e f ≤ sixGoalInsideMovesLines o p e f ∧
      ((∃ x, (x ≠ e ∧ x ≠ f) ∧ q x ≠ p x ∧ ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f) → sixGoalInsideMovesLines o q e f < sixGoalInsideMovesLines o p e f) := by
  have L1 := fun x g (hx : x ≠ e ∧ x ≠ f) => C.line (g := g) nr ord hx
  have L2 := fun x g (hx : x ≠ e ∧ x ≠ f) => C.swap.line (x := x) (g := g) (fun j hj => nr j hj.symm) (fun i j hi hj => ord i j hi.symm hj.symm) hx.symm
  have le : ∀ v ∈ fiveQuietInner e f ×ˢ fiveQuietInner e f, sixGoalInsideMovesLine o q e f v.1 v.2 + sixGoalInsideMovesLine (-o) q f e v.1 v.2 ≤ sixGoalInsideMovesLine o p e f v.1 v.2 + sixGoalInsideMovesLine (-o) p f e v.1 v.2 := fun v hv => by
    have hx := fiveQuiet_inner.1 (Finset.mem_product.1 hv).1
    exact Nat.add_le_add (L1 _ _ hx).1 (L2 _ _ hx).1
  refine ⟨Finset.sum_le_sum le, ?_⟩
  rintro ⟨x, hx, hm, na, nb⟩
  have up : ∀ g, (g ≠ e ∧ g ≠ f) → (sixGoalInsideMovesLine o q e f x g < sixGoalInsideMovesLine o p e f x g ∨ sixGoalInsideMovesLine (-o) q f e x g < sixGoalInsideMovesLine (-o) p f e x g) →
      sixGoalInsideMovesLines o q e f < sixGoalInsideMovesLines o p e f := fun g hg h => by
    refine Finset.sum_lt_sum le ⟨(x, g), Finset.mem_product.2 ⟨fiveQuiet_inner.2 hx, fiveQuiet_inner.2 hg⟩, ?_⟩
    have h1 := (L1 x g hx).1
    have h2 := (L2 x g hx).1
    exact h.elim (fun h => Nat.add_lt_add_of_lt_of_le h h2) fun h => Nat.add_lt_add_of_le_of_lt h1 h
  obtain ⟨k, r, h, h', B⟩ := C.blind hx na nb hm
  have c1 := B.T.ch; have c2 := B.T.ch'
  have hh : h ≠ h' := fun h => by rw [h] at c1; linarith
  obtain ⟨z, hz, zx, zh, zh', all⟩ := sixGoalInsideMoves_fourth C.four hx B.T.nh.2 B.T.nh'.2 B.T.nh.1.symm B.T.nh'.1.symm hh
  -- `h` or `h'` is alone on its side
  have S1 : o * p z 0 ≤ o * p x 0 → SixGoalInsideMovesSolo o p e f x h := fun z0 => ⟨B.T.nh.2, B.T.nh.1, c1, fun v v1 v2 v3 v4 => by
    rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
    exacts [absurd rfl v3, absurd rfl v4, c2.le, z0]⟩
  have S2 : o * p x 0 ≤ o * p z 0 → SixGoalInsideMovesSolo (-o) p f e x h' := fun z0 => ⟨B.T.nh'.2.symm, B.T.nh'.1, by linarith, fun v v1 v2 v3 v4 => by
    rcases all v ⟨v2, v1⟩ with rfl | rfl | rfl | rfl
    exacts [absurd rfl v3, by linarith, absurd rfl v4, by linarith]⟩
  by_cases tie : ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ x ∧ p v 0 = p x 0
  · have z0 : p z 0 = p x 0 := by
      obtain ⟨v, hv, vx, v0⟩ := tie
      rcases all v hv with rfl | rfl | rfl | rfl
      · exact absurd rfl vx
      · rw [v0] at c1; exact absurd c1 (lt_irrefl _)
      · rw [v0] at c2; exact absurd c2 (lt_irrefl _)
      · exact v0
    have T1 := S1 (by rw [z0])
    have T2 := S2 (by rw [z0])
    have k1 := ((L1 x h hx).2 T1 hm na nb).2
    have k2 := ((L2 x h' hx).2 T2 hm nb na).2
    by_cases c3 : SixGoalInsideMovesSolo o q e f x h ∧ ¬ OnCirc (q e) (q f) (q h) ∧ turn (q e) (q h) (q x) = 0
    swap
    · exact up h B.T.nh.2 (Or.inl (k1 (Or.inr c3)))
    by_cases c4 : SixGoalInsideMovesSolo (-o) q f e x h' ∧ ¬ OnCirc (q f) (q e) (q h') ∧ turn (q f) (q h') (q x) = 0
    swap
    · exact up h' B.T.nh'.2 (Or.inr (k2 (Or.inr c4)))
    exfalso
    have r1 := C.soloRests T1 hx (C.toQ B.T.nh.2 (by have := c3.2.1; rwa [C.R.ee, C.R.ef] at this))
    have r2 := C.swap.soloRests T2 hx.symm (C.swap.toQ B.T.nh'.2.symm (by have := c4.2.1; rwa [C.R.ee, C.R.ef] at this))
    have t1 := c3.2.2
    have t2 := c4.2.2
    rw [C.R.ee, r1] at t1
    rw [C.R.ef, r2] at t2
    have nd : ∀ A B : P, turn A B A = 0 := fun A B => by unfold turn; ring
    have u1 := sixGoalInsideMoves_line3 (C.R.inj.ne B.T.nh.2.1.symm) (nd _ _) (sixGoalInsideMoves_turnB B.T.B) t1
    have u2 := sixGoalInsideMoves_line3 (C.R.inj.ne B.T.nh'.2.2.symm) (nd _ _) (sixGoalInsideMoves_turnB B.T.B') t2
    have ef : p e 0 - p f 0 ≠ 0 := fun h => by have := C.R.old.lt; rw [show p e 0 = p f 0 by linarith] at this; exact lt_irrefl _ this
    have xl := C.R.old.low x hx.1 hx.2
    unfold turn at u1 u2
    rw [C.R.old.lev] at u2
    have d1 : q x 1 - p x 1 = 0 := (mul_eq_zero.1 (?_ : (p e 0 - p f 0) * _ = 0)).resolve_left ef
    · have d0 : q x 0 - p x 0 = 0 := (mul_eq_zero.1 (?_ : (p x 1 - p e 1) * _ = 0)).resolve_left (by linarith)
      · exact hm (P_ext (by linarith) (by linarith))
      · linear_combination -u1 + (p x 0 - p e 0) * d1
    · linear_combination u2 - u1
  · rcases le_total (o * p z 0) (o * p x 0) with z0 | z0
    · exact up h B.T.nh.2 (Or.inl (((L1 x h hx).2 (S1 z0) hm na nb).2 (Or.inl tie)))
    · exact up h' B.T.nh'.2 (Or.inr (((L2 x h' hx).2 (S2 z0) hm nb na).2 (Or.inl fun ⟨v, h1, h2⟩ => tie ⟨v, h1.symm, h2⟩)))

end SixGoalInsideMovesClean

end ShortMoves

/-! ## Nobody outside: the rounds with a blind move are bounded -/

section BlindRounds

variable {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {e f g h' k' v w x y z r : Fin n} {X : P} {t : ℕ → ℕ}

/-- **A long move lands strictly inside.** -/
theorem SixGoalInsideMovesLong.inside (L : SixGoalInsideMovesLong o p e f x k r h h' X) (H : Pair o p e f) (four : (fiveQuietInner e f).card = 4) (D : InDisc (p e) (p f) (p x)) : InDisc (p e) (p f) X ∧ ¬ OnCirc (p e) (p f) X := by
  have key : ∀ {o : ℝ} {e f k r h : Fin n}, SixGoalInsideMovesLong o p e f x k r h r X → Pair o p e f → InDisc (p e) (p f) (p x) → InDisc (p e) (p f) X ∧ ¬ OnCirc (p e) (p f) X := fun {o e f k r h} L H D => by
    obtain ⟨u, u0, u1, e0, e1⟩ := L.B'
    have c := sixGoalInsideMoves_cols H.ho L.lev L.cX L.dn (L.cr.trans L.ck)
    have x1 := (H.strict L.xi.1 L.xi.2).1
    refine sixGoalInsideMoves_strict H.lev.symm D u0 u1 e0 e1 L.lev L.cx L.cX ?_ (fun h => by rw [h] at x1; exact lt_irrefl _ x1) L.ne
    rcases H.ho with ho | ho <;> rw [ho] at c x1 <;> nlinarith [c.1]
  have kr : k ≠ r := fun h => by have h1 := L.ck; have h2 := L.cr; rw [h] at h1; linarith
  obtain ⟨z, hz, zx, zk, zr, all⟩ := sixGoalInsideMoves_fourth four L.xi L.ki L.ri L.kx.symm L.rx.symm kr
  rcases all h' L.hi' with e1 | e1 | e1 | e1
  · exact absurd e1 L.hx'
  · have := L.ch'; rw [e1] at this; linarith [L.ck]
  · subst e1; exact key L H D
  · have e2 : h = k := by
      rcases all h L.hi with e2 | e2 | e2 | e2
      · exact absurd e2 L.hx
      · exact e2
      · have := L.ch; rw [e2] at this; linarith [L.cr]
      · have h1 := L.ch; have h2 := L.ch'; rw [e1] at h2; rw [e2] at h1; linarith
    subst e2
    obtain ⟨h1, h2⟩ := key L.swap (Pair.swap H) ((fiveQuiet_disc_swap H.lev.symm).1 D)
    exact ⟨(fiveQuiet_disc_swap H.lev.symm).2 h1, fun h => h2 ((fiveEndlessRun_circ_swap H.lev.symm).1 h)⟩

/-- The robots between the ends at a rational place of the circle. -/
def sixGoalInsideMovesRational (p : Config n) (e f : Fin n) : Finset (Fin n) := (fiveQuietInner e f).filter fun j => OnCirc (p e) (p f) (p j) ∧ FiveSingleBlindRat (p e) (p f) (p j)

/-- **The potential for the blind moves with nobody outside**: first the robots at rational places of the circle, then whether a long move has ended the blind moves, then the order of the columns, then the lines. -/
def sixGoalInsideMovesTurns (o : ℝ) (p : Config n) (e f : Fin n) : ℕ :=
  19058 * (sixGoalInsideMovesRational p e f).card + if SixGoalInsideMovesDead p e f then 0 else 1 + (1121 * (16 - (sixGoalInsideMovesOrder p e f).card) + sixGoalInsideMovesLines o p e f)

theorem sixGoalInsideMoves_turnsLe (four : (fiveQuietInner e f).card = 4) : sixGoalInsideMovesTurns o p e f ≤ 95289 := by
  have h1 := sixGoalInsideMoves_linesLe (o := o) (p := p) four
  have h2 : (sixGoalInsideMovesRational p e f).card ≤ 4 := (Finset.card_filter_le _ _).trans four.le
  unfold sixGoalInsideMovesTurns
  split_ifs <;> omega

/-- **One round with nobody outside**: the potential does not go up, and it goes down if a robot moves that sees neither end. -/
theorem sixGoalInsideMoves_turnsStep (R : SixGoalEveryStartRound χ col τ s o p q e f) (injq : Function.Injective q) (four : (fiveQuietInner e f).card = 4) (D : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (p j))
    (Dq : ∀ j, j ≠ e → j ≠ f → InDisc (p e) (p f) (q j)) (ins : ∃ v, SixGoalReturnsLoose p e f v) : sixGoalInsideMovesTurns o q e f ≤ sixGoalInsideMovesTurns o p e f ∧
      ((∃ x, (x ≠ e ∧ x ≠ f) ∧ q x ≠ p x ∧ ¬ SeesOpaque p x e ∧ ¬ SeesOpaque p x f) → sixGoalInsideMovesTurns o q e f < sixGoalInsideMovesTurns o p e f) := by
  have bl : ∀ {x}, (x ≠ e ∧ x ≠ f) → ¬ SeesOpaque p x e → ¬ SeesOpaque p x f → q x ≠ p x → ∃ k r h h', SixGoalInsideMovesBlind o p e f x k r h h' (q x) := fun {x} hx na nb hm => by
    have h1 := R.new.low x hx.1 hx.2
    have h2 := R.at' x
    rw [R.ee, h2] at h1
    rw [h2] at hm ⊢
    exact sixGoalInsideMoves_blind R.ch R.inj R.old four.le R.sg (D x hx.1 hx.2) hx.1 hx.2 na nb hm h1
  -- no move ends at a rational place of the circle
  have land : ∀ j, (j ≠ e ∧ j ≠ f) → q j ≠ p j → ¬ (OnCirc (p e) (p f) (q j) ∧ FiveSingleBlindRat (p e) (p f) (q j)) := fun j hj hm => by
    obtain ⟨v, hv⟩ := ins
    by_cases so : SeesOpaque p j e ∨ SeesOpaque p j f
    · have M := ((R.quiet hv hj.1 hj.2 so).resolve_left hm).2.2
      exact fun h => M.rat h.1 h.2
    · obtain ⟨na, nb⟩ := not_or.1 so
      obtain ⟨k, r, h, h', B⟩ := bl hj na nb hm
      by_cases far : SixGoalInsideNear p j (q j)
      · rcases B.kind with h | ⟨h1, h2, h3⟩
        · exact h.2.1
        · exact fun h => ((SixGoalInsideMovesLong.mk hj B.ki B.ri B.T.nk B.T.nr B.T.nh.1 B.T.nh'.1 B.T.nh.2 B.T.nh'.2 B.T.ck B.T.cr B.T.lev B.up B.T.sh B.T.sh' B.T.ch B.T.ch' B.T.B B.T.B' h3 B.low h1 h2 B.dn hm).inside R.old four (D j hj.1 hj.2)).2 h.1
      · exact fun h => ((B.long hj hm far).inside R.old four (D j hj.1 hj.2)).2 h.1
  have sub : sixGoalInsideMovesRational q e f ⊆ sixGoalInsideMovesRational p e f := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    rw [R.ee, R.ef] at h2
    have hm : q j = p j := by by_contra hm; exact land j (fiveQuiet_inner.1 h1) hm h2
    rw [hm] at h2
    exact Finset.mem_filter.2 ⟨h1, h2⟩
  have low : ∀ p : Config n, (if SixGoalInsideMovesDead p e f then 0 else 1 + (1121 * (16 - (sixGoalInsideMovesOrder p e f).card) + sixGoalInsideMovesLines o p e f)) ≤ 19057 := fun p => by
    have h1 := sixGoalInsideMoves_linesLe (o := o) (p := p) four
    split_ifs <;> omega
  by_cases rat : ∃ j, (j ≠ e ∧ j ≠ f) ∧ (OnCirc (p e) (p f) (p j) ∧ FiveSingleBlindRat (p e) (p f) (p j)) ∧ q j ≠ p j
  · obtain ⟨j, hj, hR, hm⟩ := rat
    have lt : (sixGoalInsideMovesRational q e f).card < (sixGoalInsideMovesRational p e f).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun h => ?_⟩)
      have h1 : j ∈ sixGoalInsideMovesRational q e f := by rw [h]; exact Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hj, hR⟩
      have h2 := (Finset.mem_filter.1 h1).2
      rw [R.ee, R.ef] at h2
      exact land j hj hm h2
    have h1 := low q
    have : sixGoalInsideMovesTurns o q e f < sixGoalInsideMovesTurns o p e f := by unfold sixGoalInsideMovesTurns; omega
    exact ⟨this.le, fun _ => this⟩
  have C : SixGoalInsideMovesClean χ col τ s o p q e f := ⟨R, injq, four, D, Dq, ins, fun j j1 j2 j3 j4 => by by_contra h; exact rat ⟨j, ⟨j1, j2⟩, ⟨j3, j4⟩, h⟩⟩
  have le := Finset.card_le_card sub
  unfold sixGoalInsideMovesTurns
  by_cases dp : SixGoalInsideMovesDead p e f
  · rw [ite_eq_left dp, ite_eq_left (C.dead dp)]
    exact ⟨by omega, fun ⟨x, hx, _, na, nb⟩ => ((dp.1 x hx.1 hx.2).elim na nb).elim⟩
  rw [ite_eq_right dp]
  by_cases dq : SixGoalInsideMovesDead q e f
  · rw [ite_eq_left dq]; exact ⟨by omega, fun _ => by omega⟩
  rw [ite_eq_right dq]
  have nr : ∀ j, (j ≠ e ∧ j ≠ f) → SixGoalInsideNear p j (q j) := fun j hj => by
    by_cases so : SeesOpaque p j e ∨ SeesOpaque p j f
    · exact C.nearS hj so
    by_contra far
    obtain ⟨na, nb⟩ := not_or.1 so
    have hm : q j ≠ p j := fun h => far (Or.inl h)
    obtain ⟨k, r, h, h', B⟩ := bl hj na nb hm
    exact dq (C.long (B.long hj hm far))
  have os : sixGoalInsideMovesOrder p e f ⊆ sixGoalInsideMovesOrder q e f := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    have := sixGoalInside_order (o := 1) (Or.inl rfl) (nr _ (fiveQuiet_inner.1 h3)) (nr _ (fiveQuiet_inner.1 h4)) (by linarith)
    exact Finset.mem_filter.2 ⟨h1, by linarith⟩
  have o1 := Finset.card_le_card os
  have o2 := sixGoalInsideMoves_orderLe (p := q) four
  have l1 := sixGoalInsideMoves_linesLe (o := o) (p := q) four
  rcases o1.lt_or_eq with h | h
  · exact ⟨by omega, fun _ => by omega⟩
  have oe := Finset.eq_of_subset_of_card_le os h.ge
  have oi : ∀ i j, (i ≠ e ∧ i ≠ f) → (j ≠ e ∧ j ≠ f) → (p i 0 < p j 0 ↔ q i 0 < q j 0) := fun i j hi hj => by
    have := Finset.ext_iff.1 oe (i, j)
    exact (by simpa only [sixGoalInsideMovesOrder, Finset.mem_filter, Finset.mem_product, fiveQuiet_inner, hi, hj, and_self, true_and, ne_eq, not_false_eq_true] using this)
  obtain ⟨a1, a2⟩ := C.lines nr oi
  exact ⟨by omega, fun hb => by have := a2 hb; omega⟩

/-- The rounds that start with nobody outside and in which a robot between the ends moves that sees neither end. -/
def sixGoalInsideMovesBlindRounds (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ :=
  (Finset.Ico u T).filter fun r => (sixGoalInsideMovesOutside (c r) a b).card = 0 ∧ ∃ j ∈ fiveQuietInner a b, c (r + 1) j ≠ c r j ∧ ¬ SeesOpaque (c r) j a ∧ ¬ SeesOpaque (c r) j b

theorem sixGoalInsideMoves_noneOut {p : Config n} : (sixGoalInsideMovesOutside p a b).card = 0 ↔ ∀ j, j ≠ a → j ≠ b → InDisc (p a) (p b) (p j) := by
  rw [Finset.card_eq_zero, sixGoalInsideMovesOutside, Finset.filter_eq_empty_iff]
  exact ⟨fun h j j1 j2 => not_not.1 (h (fiveQuiet_inner.2 ⟨j1, j2⟩)), fun h j hj => not_not.2 (h j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2)⟩

/-- **At most 38973609 rounds start with nobody outside and have a move of a robot that sees neither end**, from any start, for every choice and all colours, while the ends rest and before `Goal3`. -/
theorem sixGoalInsideMoves_blindRounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (hG : ∀ r, u ≤ r → r < T → ¬ Goal3 n m col (c r)) (uT : u ≤ T) : (sixGoalInsideMovesBlindRounds c a b u T).card ≤ 38973609 := by
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  let F : ℕ → ℕ := fun t => if (sixGoalInsideMovesOutside (c t) a b).card = 0 then sixGoalInsideMovesTurns (-1) (c t) a b else 0
  have F1 : ∀ t, F t ≤ 95289 := fun t => by
    show (if _ then _ else _) ≤ _
    split_ifs
    · exact sixGoalInsideMoves_turnsLe four
    · omega
  have key : ∀ t, u ≤ t → t ≤ T → (sixGoalInsideMovesBlindRounds c a b u t).card + F t ≤ 95289 + 95290 * (sixGoalInsideMovesEvents c a b u t).card := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := F1 u
      unfold sixGoalInsideMovesBlindRounds sixGoalInsideMovesEvents
      simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
      omega
    | succ t ht ih =>
      intro tT
      have ih := ih (by omega)
      have f1 := F1 (t + 1)
      unfold sixGoalInsideMovesBlindRounds sixGoalInsideMovesEvents at ih ⊢
      rw [sixGoalInsideMoves_countSucc _ ht, sixGoalInsideMoves_countSucc _ ht]
      by_cases hE : ∃ j ∈ fiveQuietInner a b, (¬ InDisc (c t a) (c t b) (c t j) ∧ c (t + 1) j ≠ c t j) ∨ (InDisc (c t a) (c t b) (c t j) ∧ ¬ InDisc (c (t + 1) a) (c (t + 1) b) (c (t + 1) j))
      · rw [ite_eq_left hE]; split_ifs <;> omega
      rw [ite_eq_right hE]
      push Not at hE
      obtain ⟨ra, rb⟩ := rs t ht (by omega)
      by_cases h0 : (sixGoalInsideMovesOutside (c t) a b).card = 0
      · have D := sixGoalInsideMoves_noneOut.1 h0
        have Dq : ∀ j, j ≠ a → j ≠ b → InDisc (c t a) (c t b) (c (t + 1) j) := fun j j1 j2 => by
          have := (hE j (fiveQuiet_inner.2 ⟨j1, j2⟩)).2 (D j j1 j2); rwa [ra, rb] at this
        have h1 : (sixGoalInsideMovesOutside (c (t + 1)) a b).card = 0 := sixGoalInsideMoves_noneOut.2 (by rw [ra, rb]; exact Dq)
        obtain ⟨s, hs, es⟩ := hr.step t
        have R : SixGoalEveryStartRound χ col (σ t) s (-1) (c t) (c (t + 1)) a b := ⟨hχ, hr.inj t, hs, es, pr t ht (by omega), pr (t + 1) (by omega) tT, ra, rb⟩
        have Di := fun j (hj : j ∈ fiveQuietInner a b) => D j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2
        obtain ⟨v, hv, nv⟩ := fiveQuiet_somebody (pr t ht (by omega)) Di (hG t ht (by omega))
        obtain ⟨a1, a2⟩ := sixGoalInsideMoves_turnsStep R (hr.inj (t + 1)) four D Dq ⟨v, fiveQuiet_inner.1 hv, Di v hv, nv⟩
        have e1 : F t = sixGoalInsideMovesTurns (-1) (c t) a b := ite_eq_left h0
        have e2 : F (t + 1) = sixGoalInsideMovesTurns (-1) (c (t + 1)) a b := ite_eq_left h1
        by_cases hB : (sixGoalInsideMovesOutside (c t) a b).card = 0 ∧ ∃ j ∈ fiveQuietInner a b, c (t + 1) j ≠ c t j ∧ ¬ SeesOpaque (c t) j a ∧ ¬ SeesOpaque (c t) j b
        · obtain ⟨x, hx, h2⟩ := hB.2
          have := a2 ⟨x, fiveQuiet_inner.1 hx, h2⟩
          rw [ite_eq_left hB]; omega
        · rw [ite_eq_right hB]; omega
      · have h1 : (sixGoalInsideMovesOutside (c (t + 1)) a b).card ≠ 0 := fun h => h0 (sixGoalInsideMoves_noneOut.2 fun j j1 j2 => by
          by_contra o
          have e := (hE j (fiveQuiet_inner.2 ⟨j1, j2⟩)).1 o
          have := sixGoalInsideMoves_noneOut.1 h j j1 j2
          rw [ra, rb, e] at this; exact o this)
        have e2 : F (t + 1) = 0 := ite_eq_right h1
        rw [ite_eq_right fun h => h0 h.1]; omega
  have h1 := key T uT le_rfl
  have h2 := sixGoalInsideMoves_events hχ hr four H rest uT
  omega

/-- **The epochs before `Goal3` are at most a constant and 145 times the epochs with an odd move while exactly one robot is outside**, from any start, for every choice and all colours, while the ends rest. -/
theorem sixGoalInsideMoves_oneAccount (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) :
    N ≤ 5651246923 + 145 * ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), (t i ≤ r ∧ r < t (i + 1)) ∧ (sixGoalInsideMovesOutside (c r) a b).card = 1).card := by
  have mn : ∀ j, j ≤ N → t 0 ≤ t j := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  have h1 := sixGoalInsideMoves_oddAccount hχ hr four hE H rest hG
  have h2 := sixGoalInsideMoves_blindRounds hχ hr four H rest hG (mn N le_rfl)
  have h3 : ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesBlindRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card ≤ (sixGoalInsideMovesBlindRounds c a b (t 0) (t N)).card :=
    sixGoalInsideMoves_count (N := N) (t := t) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1) (fun i hi => (hE i hi).1) fun i hi => (Finset.mem_filter.1 hi).2
  have cover : ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)) ⊆
      ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesOddRounds c a b (t 0) (t N), (t i ≤ r ∧ r < t (i + 1)) ∧ (sixGoalInsideMovesOutside (c r) a b).card = 1) ∪
        (Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideMovesBlindRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1) := fun i hi => by
    obtain ⟨i1, r, hr', i2⟩ := Finset.mem_filter.1 hi
    obtain ⟨r1, r2, j, j1, j2, j3, j4⟩ := Finset.mem_filter.1 hr'
    by_cases h0 : (sixGoalInsideMovesOutside (c r) a b).card = 0
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨i1, r, Finset.mem_filter.2 ⟨r1, h0, j, j1, j3, j4.resolve_right ?_⟩, i2⟩)
      rintro ⟨-, ⟨d, hd, od⟩, -⟩
      exact od (sixGoalInsideMoves_noneOut.1 h0 d (fiveQuiet_inner.1 hd).1 (fiveQuiet_inner.1 hd).2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨i1, r, hr', i2, by omega⟩)
  have h4 := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

end BlindRounds

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
