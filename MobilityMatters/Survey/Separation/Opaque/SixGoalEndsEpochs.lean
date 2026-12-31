module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the epochs in which an end moves, first steps

Hub task #7737 (continues #7732, `Opaque/SixGoalEndsMove.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).

**PARTIAL.  None of the items (1), (2), (3) of the task is proved: there is no bound on the epochs in which an end moves before `Goal3`, and no run against one.  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.**  Proved, for every number of
robots: who can still be outside the disc after a way out; who can leave the disc in one round; and, under two conditions on the run, that the ways out are at most as many as the rounds in which somebody leaves the disc by its own move.  With at most four
robots between the ends: who can leave the disc in one round when all are in it (`_exit`); after a way out from near places nobody leaves the disc unless somebody has moved before, without exception, and no end moves in the next two rounds if none goes
in.  This bounds nothing in epochs.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly
lower.  "The disc" is the closed disc over the ends, `W` their distance.  `Departure`: an end goes in.  "Way out": an end moves (`SixGoalEndsMoveRound`) in a round without a `Departure`.  "Near": the square of the depth is at most `3 W` times
the distance to the column of each end.

## Status

| source | Lean name | status |
|---|---|---|
| near; the disc is near; a place less deep than a landing is near | `SixGoalEndsEpochsNear`, `sixGoalEndsEpochs_nearOf`, `_nearFlat` | DEFINED, PROVED, hypotheses: for `_nearOf` `a` is left of `b` and the place is in the disc; for `_nearFlat` `FiveSettledRunFlat` |
| near stays near if the ends go out; it becomes inside if they are then four times as far apart | `sixGoalEndsEpochs_nearOut`, `_inside` | PROVED, for places, hypotheses: near, the ends go out or rest, `a` keeps its level; for `_inside` also `a` left of `b` and the factor 4 |
| **a robot between the ends that sees an end and moves lands near** | `sixGoalEndsEpochs_landing` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, it sees an end and moves |
| the robot rests or sees an end | `SixGoalEndsEpochsSighted` | DEFINED |
| a round without a way in: the `Pair` stays, the ends rest or go out, `4 W` if one moves | `sixGoalEndsEpochs_ends` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair`, no `Departure` in this round |
| near stays near in such a round | `sixGoalEndsEpochs_near` | PROVED for every `n`, the same hypotheses, the robot is near, and rests or sees an end |
| **after a way out a robot is outside only if it rested and was not near, or moved and saw neither end** | `sixGoalEndsEpochs_left` | PROVED for every `n`, the same hypotheses, an end moves |
| a way out needs somebody outside | `SixGoalEndsEpochsOut`, `sixGoalEndsEpochs_needOut` | DEFINED, PROVED for every `n`, the same hypotheses, an end moves |
| somebody leaves the disc by its own move | `SixGoalEndsEpochsExit` | DEFINED |
| the ways out are paid by such rounds, one more if somebody is outside at the start | `sixGoalEndsEpochs_bill` | PROVED (CONDITIONAL: in the window no `Departure`, and each robot between the ends that moves sees an end), other hypotheses: `Chooser χ`, `Run`, a `Pair` at the start with all near |
| **from a `Pair` with nobody outside: at most as many rounds with a way out as such rounds** | `sixGoalEndsEpochs_count` | PROVED (CONDITIONAL: the same two), other hypotheses: `Chooser χ`, `Run`, a `Pair` at the start with nobody outside |
| the lower half of the disc over two level places `k`, `l` is in the disc over the ends if (depth)² ≤ (`k` to the left end) · (`l` to the right end) | `sixGoalEndsEpochs_over` | PROVED, for places, hypotheses: `k` left of `l`, both between the columns of the ends and not above their level, and that inequality |
| real numbers for the next row | `_colReal`, `_deepReal`, `_flankReal`, `_levelReal` | PROVED |
| **a robot that sees an end leaves the disc only from deeper than `W / 3` and more than `W / 3` from the column of each end** | `sixGoalEndsEpochs_exitSeen` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, it sees an end, it and all that it sees between the ends are in the disc, it lands outside |
| a robot below two level places, with somebody in sight below it in its column, lands in the disc over them or sinks, in its frame | `sixGoalEndsEpochs_sinkFrame` | PROVED, hypotheses: `Chooser χ`, at least one colour, the two places level and in sight, the robot lower and between their columns, not among the places in sight, somebody in sight below it in its column, it moves |
| a sink in the plane: short, and not away from the middle column of the ends of the view | `SixGoalEndsEpochsSink` | DEFINED |
| the view and the landing of a robot with somebody in sight on its left, on its right and above it; with somebody below it in its column it lands in the disc over the ends of its view or makes a `SixGoalEndsEpochsSink` | `SixGoalEndsEpochsView`, `sixGoalEndsEpochs_view` | DEFINED, PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, it is no outermost robot, it moves, and the three robots in sight |
| **a robot that sees neither end leaves the disc only below two level robots `k`, `l` for which the inequality above fails, or in a stack** | `SixGoalEndsEpochsStack`, `sixGoalEndsEpochs_exitBlind` | DEFINED, PROVED, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, at most four robots between the ends, it sees neither end, moves and lands outside |
| **in a stack a robot leaves the disc only from deeper than `W / 3` and more than `W / 3` from the column of each end** | `sixGoalEndsEpochs_stackDeep` | PROVED for every `n`, hypotheses: `Pair`, `SixGoalEndsEpochsStack`, `SixGoalEndsEpochsView` for the landing, the robot and all that it sees between the ends are in the disc, the landing is outside |
| **who leaves the disc in one round: a robot from the deep middle as in the last row, or one that sees neither end, below two level robots `k`, `l` for which the inequality of `_over` fails** | `sixGoalEndsEpochs_exit` | PROVED, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, at most four robots between the ends, all of them in the disc, one lands outside |
| near places after a way out: not deep; two level ones satisfy the inequality; not on the circle | `sixGoalEndsEpochs_shallow`, `_flat`, `_off` | PROVED, for places, hypotheses: near, the ends keep their level and are then four times as far apart; for `_shallow` and `_flat` `a` left of `b`; for `_flat` and `_off` the ends go out or rest; for `_flat` the two places level; for `_off` the place strictly between the columns |
| **a robot of the circle rests** | `sixGoalEndsEpochs_circleRests` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, not `Circle`, all between the ends in the disc, its place irrational, it sees an end |
| **after a way out nobody leaves the disc unless it, or one of the two level ends of its view, has moved since** | `sixGoalEndsEpochs_firstExit` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, at most four robots between the ends, an end moves and none goes in in round `r`, all near after it; later a `Pair`, the ends still at the same places, all in the disc, and somebody lands outside |
| **in the round right after a way out nobody leaves the disc** | `sixGoalEndsEpochs_nextRound` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, at most four robots between the ends, an end moves and none goes in in round `r`, all near after it |
| **after a way out no end moves in the next two rounds** | `sixGoalEndsEpochs_twoRounds` | PROVED, the hypotheses of the last row, and no end goes in in the next two rounds |
| (1) a bound on the epochs with a way out; (2) with a way in; (3) before `Goal3`; `FiveCircleFlagGoal χ 6 K` | no name | OPEN |

A row marked CONDITIONAL is an implication; its conditions are proved nowhere.  The number of rounds with `SixGoalEndsEpochsExit` is not bounded here.

## The argument

A robot that sees an end moves only if it is in the disc, and it lands in the disc or, when it sinks, at most a third of the way to the next column deeper; so the square of its depth is less than `4/3 W` times its distance to either column.
After a way out the ends are at least `4 W` apart, and then a place with `3 W` in place of `4/3 W` is in the disc.  So under the two conditions a way out leaves nobody outside, and the next way out needs a new exit.

*Who leaves the disc.*  A robot that sees an end sinks by less than a third of the distance to a robot below it in its column, or to the columns of the two robots on its level, and towards the middle column.  Not past the middle this never leads out of the
disc; past the middle only for a place in the middle third and deep.  A robot that sees neither end lands in the disc over `k`, `l`, and this is in the big disc iff the square of the depth of `k`, `l` is at most the product of their distances to
the ends (only this direction is proved).  Or `k` and `l` hide both ends and somebody is below it in its column (a stack): then `k`, `l` are at the same part of the ways to the ends, its view is a smaller copy of the ends seen from its place, so it
sinks towards the middle column of the ends too, and the numbers for a robot that sees an end apply.  Resting robots that were near satisfy the inequality after a way out, since the ends are then four times as far apart.

*Why four robots differ from three* (by hand).  A robot that sees neither end moves between two level robots `k`, `r` that are the ends of its view.  With three robots between the ends `k` and `r` hide the ends, and the landing is in the disc
(`FiveOutside.fiveOutside_landing`).  With four robots one of the ends may be hidden by the fourth robot; then the lower half of the circle over `k`, `r` need not be in the disc.

## A search, not a proof

A scratch program (C++, `ownscratch/lane7/t7737/game2.cpp`, floating point, two robots within `1e-9` of one column or level count as equal, hill climbing from random starts, about 6 CPU-minutes) plays the moves of four robots between resting ends
at `0` and `1`, as read by hand from the rule, from the places after a way out: all columns within a quarter, depth at most `1/6`, nobody on the circle.  It found no landing outside the disc; no robot that sank came deeper than `5/18`.
The program simplifies: rational places, legal views and dives are not in it, and it missed a line of moves that by hand reaches about `0.30`, so `5/18` is not the largest depth.  It proves nothing, and no theorem uses it.

## What is not covered

* (1), (2) and (3) of the task, in epochs or in rounds, also for starts with nobody outside the disc.
* A bound on the rounds with `SixGoalEndsEpochsExit`, and the claim of the search above.  `_firstExit` gives no bound: robots may move again after every way out.
* Whether the two cases of `_exit` occur in a run: a robot that gets into the deep middle, and two level robots `k`, `l` for which the inequality fails.
* `_nextRound` and `_twoRounds` if somebody is not near after the way out, which is so if it moved without seeing an end or was not near before (`_left`).
* Stacks with somebody outside the disc before the round.
* What happens from the first landing outside to the next way out; there the robots need not stay near.
* How deep a robot lands that sees neither end, if it lands outside, and how long a robot that is not near stays outside when it is hidden from an end.
* Rounds with a way in, and what is near after one.
* That the constants 3 and 4 are best possible.
* The algorithm as printed.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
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

noncomputable section

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b j z : Fin n} {r u T : ℕ}

/-! ## Near places -/

/-- **The place `y` is near the disc over `a`, `b`**: it is between their columns, and the square of its depth is at most `3 W` times its distance to the column of each end, `W` the distance of the ends.
The disc is near (`sixGoalEndsEpochs_nearOf`). -/
structure SixGoalEndsEpochsNear (a b y : P) : Prop where
  left : a 0 ≤ y 0
  right : y 0 ≤ b 0
  toA : (y 1 - a 1) ^ 2 ≤ 3 * (b 0 - a 0) * (y 0 - a 0)
  toB : (y 1 - a 1) ^ 2 ≤ 3 * (b 0 - a 0) * (b 0 - y 0)

/-- Every place of the disc is near. -/
theorem sixGoalEndsEpochs_nearOf {a b y : P} (hab : a 0 < b 0) (h : InDisc a b y) : SixGoalEndsEpochsNear a b y := by
  have h := (inDisc_iff hab).1 h
  have h0 := (sq_nonneg (y 1 - a 1)).trans h
  have k : 0 ≤ y 0 - a 0 ∧ 0 ≤ b 0 - y 0 := by
    rcases mul_nonneg_iff.1 h0 with k | ⟨k1, k2⟩
    · exact k
    · linarith
  obtain ⟨k1, k2⟩ := k
  exact ⟨by linarith, by linarith, by nlinarith [mul_nonneg k1 k1], by nlinarith [mul_nonneg k2 k2]⟩

/-- A place less deep than a landing (`FiveSettledRunFlat`) is near. -/
theorem sixGoalEndsEpochs_nearFlat {a b y : P} (h : FiveSettledRunFlat a b y) : SixGoalEndsEpochsNear a b y := by
  obtain ⟨y0, y1, -, f1, f2, -⟩ := h
  have e : (y 1 - a 1) ^ 2 = (a 1 - y 1) ^ 2 := by ring
  have k1 := mul_pos (show 0 < b 0 - a 0 by linarith) (sub_pos.2 y0)
  have k2 := mul_pos (show 0 < b 0 - a 0 by linarith) (sub_pos.2 y1)
  exact ⟨y0.le, y1.le, by rw [e]; linarith, by rw [e]; linarith⟩

/-- **Near becomes inside**: if the ends go out on their level and are then at least four times as far apart, a place that was near is in the new disc. -/
theorem sixGoalEndsEpochs_inside {a b a' b' y : P} (hab : a 0 < b 0) (h : SixGoalEndsEpochsNear a b y) (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (lev : a' 1 = a 1)
    (W : 4 * (b 0 - a 0) ≤ b' 0 - a' 0) : InDisc a' b' y := by
  obtain ⟨y0, y1, h1, h2⟩ := h
  refine (inDisc_iff (by linarith)).2 ?_
  rw [lev]
  have w := sub_pos.2 hab
  rcases le_total (y 0 - a' 0) (b 0 - a 0) with k | k
  · have := mul_le_mul (show y 0 - a 0 ≤ y 0 - a' 0 by linarith) (show 3 * (b 0 - a 0) ≤ b' 0 - y 0 by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total (b' 0 - y 0) (b 0 - a 0) with l | l
  · have := mul_le_mul (show 3 * (b 0 - a 0) ≤ y 0 - a' 0 by linarith) (show b 0 - y 0 ≤ b' 0 - y 0 by linarith) (by linarith) (by linarith)
    linarith
  · have := mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 l)
    have k3 := mul_le_mul_of_nonneg_left (show y 0 - a 0 ≤ b 0 - a 0 by linarith) w.le
    have k4 := mul_le_mul_of_nonneg_left W w.le
    nlinarith

/-- A near place stays near when the ends rest or go further out on their level. -/
theorem sixGoalEndsEpochs_nearOut {a b a' b' y : P} (h : SixGoalEndsEpochsNear a b y) (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (lev : a' 1 = a 1) : SixGoalEndsEpochsNear a' b' y := by
  obtain ⟨y0, y1, h1, h2⟩ := h
  have k1 := mul_le_mul (show 3 * (b 0 - a 0) ≤ 3 * (b' 0 - a' 0) by linarith) (show y 0 - a 0 ≤ y 0 - a' 0 by linarith) (by linarith) (by linarith)
  have k2 := mul_le_mul (show 3 * (b 0 - a 0) ≤ 3 * (b' 0 - a' 0) by linarith) (show b 0 - y 0 ≤ b' 0 - y 0 by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by rw [lev]; linarith, by rw [lev]; linarith⟩

/-! ## One robot -/

/-- **A robot between the ends that sees an end and moves lands near the disc**, for every number of robots, every choice, and wherever the others are. -/
theorem sixGoalEndsEpochs_landing {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b)
    (hj : j ∈ fiveQuietInner a b) (so : SeesOpaque p j a ∨ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) :
    SixGoalEndsEpochsNear (p a) (p b) (step5 χ n m col τ s p j) := by
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  rcases sixGoalUnseen_kind hχ hp H hs ja jb so hm with ⟨sa, sb, M⟩ | ⟨-, -, h, -⟩
  swap
  · exact sixGoalEndsEpochs_nearOf hab h
  rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
  swap
  · exact sixGoalEndsEpochs_nearOf hab h
  rcases fiveSettledRun_drop hχ hp H hs ja jb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
  · exact sixGoalEndsEpochs_nearOf hab (le_of_eq hO)
  obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hj sa hC hm
  have h1 := dh a j0.ne
  have h2 := dh b j1.ne'
  have s1 := M.short a j0.ne
  have s2 := M.short b j1.ne'
  rw [abs_of_neg (sub_neg.2 j0)] at h1 s1
  rw [abs_of_pos (sub_pos.2 j1)] at h2 s2
  have hD := (inDisc_iff hab).1 M.disc
  have low := M.low
  generalize step5 χ n m col τ s p j = x at *
  obtain ⟨t1, t2⟩ := abs_lt.1 s1
  obtain ⟨t3, t4⟩ := abs_lt.1 s2
  have e : (p j 0 - p a 0) + (p b 0 - p j 0) = p b 0 - p a 0 := by ring
  have e' : (p b 0 - p j 0) + (p j 0 - p a 0) = p b 0 - p a 0 := by ring
  have X := fiveSettledRun_sink (A := p j 0 - p a 0) (B := p b 0 - p j 0) (A' := x 0 - p a 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [e]; exact c1.imp (fun h => by linarith) id)
  have Y := fiveSettledRun_sink (A := p b 0 - p j 0) (B := p j 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [e']; exact c2.imp (fun h => by linarith) id)
  rw [e] at X; rw [e'] at Y
  exact sixGoalEndsEpochs_nearFlat ⟨by linarith, by linarith, low, X.1, Y.1, X.2⟩

/-! ## One round -/

/-- `z` rests in the round from `p` to `q`, or it sees an end in `p`. -/
def SixGoalEndsEpochsSighted (p q : Config n) (a b z : Fin n) : Prop := q z = p z ∨ SeesOpaque p z a ∨ SeesOpaque p z b

/-- What the ends do in a round without a way in. -/
theorem sixGoalEndsEpochs_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) :
    Pair (-1) (c (r + 1)) a b ∧ c (r + 1) a 0 ≤ c r a 0 ∧ c r b 0 ≤ c (r + 1) b 0 ∧ c (r + 1) a 1 = c r a 1 ∧
      (SixGoalEndsMoveRound (c r) (c (r + 1)) → 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0) := by
  have H1 := fiveSettledRun_right H
  have h1 : c (r + 1) a 0 ≤ c r a 0 := by
    by_contra h; exact D ⟨-1, a, Or.inr rfl, H.he, by linarith [not_le.1 h]⟩
  have h2 : c r b 0 ≤ c (r + 1) b 0 := by
    by_contra h; exact D ⟨1, b, Or.inl rfl, H1.he, by linarith [not_le.1 h]⟩
  obtain ⟨P, l⟩ := fiveInside_pair hχ hr H (by linarith) (by linarith)
  refine ⟨P, h1, h2, l, fun M => ?_⟩
  rcases sixGoalEndsMove_round hχ hr H with h | ⟨-, -, -, -, h⟩ | ⟨h, -⟩
  · exact absurd M h.1
  · unfold fiveFarWidth at h; linarith
  · exact absurd h D

/-- **Near stays near**: after a round without a way in, a robot that was near and rested, or that saw an end and moved, is near. -/
theorem sixGoalEndsEpochs_near (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (hz : z ∈ fiveQuietInner a b)
    (N : SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) (S : SixGoalEndsEpochsSighted (c r) (c (r + 1)) a b z) :
    SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) ∧ SixGoalEndsEpochsNear (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := by
  obtain ⟨-, h1, h2, l, -⟩ := sixGoalEndsEpochs_ends hχ hr H D
  have K : SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) := by
    by_cases e : c (r + 1) z = c r z
    · rw [e]; exact N
    · obtain ⟨s, hs, es⟩ := hr.step r
      have := sixGoalEndsEpochs_landing (m := m) (col := col) (τ := σ r) hχ (hr.inj r) hs H hz (S.resolve_left e) (by rw [← es]; exact e)
      rwa [← es] at this
  exact ⟨K, sixGoalEndsEpochs_nearOut K h1 h2 l⟩

/-- **After a way out: who is still outside.**  An end goes out and no end goes in.  A robot between the ends that is outside the new disc rested and was not near the old one, or it moved and saw neither end.  For every number of robots. -/
theorem sixGoalEndsEpochs_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1)))
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)) :
    (c (r + 1) z = c r z ∧ ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) ∨ (c (r + 1) z ≠ c r z ∧ ¬ SeesOpaque (c r) z a ∧ ¬ SeesOpaque (c r) z b) := by
  obtain ⟨-, h1, h2, l, W⟩ := sixGoalEndsEpochs_ends hχ hr H D
  have key : ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) := fun K => out (sixGoalEndsEpochs_inside (fiveQuiet_lt H) K h1 h2 l (W M))
  by_cases e : c (r + 1) z = c r z
  · exact Or.inl ⟨e, by rwa [e] at key⟩
  · refine Or.inr ⟨e, not_or.1 fun so => key ?_⟩
    obtain ⟨s, hs, es⟩ := hr.step r
    have := sixGoalEndsEpochs_landing (m := m) (col := col) (τ := σ r) hχ (hr.inj r) hs H hz so (by rw [← es]; exact e)
    rwa [← es] at this

/-- Some robot between the ends is outside the disc. -/
def SixGoalEndsEpochsOut (p : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p z)

/-- **An end goes out only if somebody is outside**; no other hypothesis on the places. -/
theorem sixGoalEndsEpochs_needOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) :
    SixGoalEndsEpochsOut (c r) a b := by
  have hab := fiveQuiet_lt H
  rcases sixGoalEndsMove_round hχ hr H with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd M h.1
  · rcases h with h | h
    · obtain ⟨-, j, ja, jb, -, out⟩ := (sixGoalEndsMove_outIff hχ hr H).1 h
      exact ⟨j, fiveQuiet_inner.2 ⟨ja, jb⟩, fun k => out ((inDisc_iff hab).1 k)⟩
    · obtain ⟨-, j, jb, ja, -, out⟩ := (sixGoalEndsMove_outIff hχ hr (Pair.swap H)).1 (by linarith)
      refine ⟨j, fiveQuiet_inner.2 ⟨ja, jb⟩, fun k => out ?_⟩
      have := (inDisc_iff hab).1 k
      unfold Cap
      rw [H.lev]; linarith
  · exact absurd h D

/-! ## The count -/

/-- **A robot opens the way for an end by its own move**: before the round nobody is outside the disc, after it somebody is. -/
def SixGoalEndsEpochsExit (p q : Config n) (a b : Fin n) : Prop := ¬ SixGoalEndsEpochsOut p a b ∧ SixGoalEndsEpochsOut q a b

/-- **The ways out are paid by exits.**  Conditional on the run: in the window no end goes in, and no robot between the ends moves that sees neither end. -/
theorem sixGoalEndsEpochs_bill (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (N : ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c u a) (c u b) (c u z)) (uT : u ≤ T)
    (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (S : ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsSighted (c r) (c (r + 1)) a b z) :
    Pair (-1) (c T) a b ∧ (∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c T a) (c T b) (c T z)) ∧
      ((Finset.Ico u T).filter fun r => SixGoalEndsMoveRound (c r) (c (r + 1))).card + (if SixGoalEndsEpochsOut (c T) a b then 1 else 0) ≤
        ((Finset.Ico u T).filter fun r => SixGoalEndsEpochsExit (c r) (c (r + 1)) a b).card + if SixGoalEndsEpochsOut (c u) a b then 1 else 0 := by
  induction T, uT using Nat.le_induction with
  | base => exact ⟨H, N, by simp⟩
  | succ r h ih =>
    obtain ⟨P, K, I⟩ := ih (fun x h1 h2 => D x h1 (by omega)) fun x h1 h2 => S x h1 (by omega)
    have d := D r h (by omega)
    have K' := fun z hz => sixGoalEndsEpochs_near hχ hr P d hz (K z hz) (S r h (by omega) z hz)
    obtain ⟨P', h1, h2, l, W⟩ := sixGoalEndsEpochs_ends hχ hr P d
    refine ⟨P', fun z hz => (K' z hz).2, ?_⟩
    have nr : r ∉ Finset.Ico u r := by simp
    have eI : Finset.Ico u (r + 1) = insert r (Finset.Ico u r) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [eI, Finset.filter_insert, Finset.filter_insert]
    have n1 : ∀ q : ℕ → Prop, r ∉ (Finset.Ico u r).filter q := fun q k => nr (Finset.mem_filter.1 k).1
    by_cases M : SixGoalEndsMoveRound (c r) (c (r + 1))
    · have o1 := sixGoalEndsEpochs_needOut hχ hr P d M
      have o2 : ¬ SixGoalEndsEpochsOut (c (r + 1)) a b := fun ⟨z, hz, k⟩ => k (sixGoalEndsEpochs_inside (fiveQuiet_lt P) (K' z hz).1 h1 h2 l (W M))
      have o3 : ¬ SixGoalEndsEpochsExit (c r) (c (r + 1)) a b := fun k => k.1 o1
      rw [ite_eq_left M, ite_eq_right o3, ite_eq_right o2, Finset.card_insert_of_notMem (n1 _)]
      rw [ite_eq_left o1] at I
      omega
    · rw [ite_eq_right M]
      by_cases E : SixGoalEndsEpochsExit (c r) (c (r + 1)) a b
      · rw [ite_eq_left E, ite_eq_left E.2, Finset.card_insert_of_notMem (n1 _)]
        rw [ite_eq_right E.1] at I
        omega
      · rw [ite_eq_right E]
        by_cases o2 : SixGoalEndsEpochsOut (c (r + 1)) a b
        · have o1 : SixGoalEndsEpochsOut (c r) a b := by by_contra k; exact E ⟨k, o2⟩
          rw [ite_eq_left o1] at I
          rw [ite_eq_left o2]; exact I
        · rw [ite_eq_right o2]; omega

/-- **From a `Pair` with nobody outside the disc: at most as many rounds with a way out as rounds in which somebody leaves the disc by its own move.**  The two conditions on the run are those of `sixGoalEndsEpochs_bill`. -/
theorem sixGoalEndsEpochs_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c u) a b) (N : ∀ z ∈ fiveQuietInner a b, InDisc (c u a) (c u b) (c u z)) (uT : u ≤ T)
    (D : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) (S : ∀ r, u ≤ r → r < T → ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsSighted (c r) (c (r + 1)) a b z) :
    ((Finset.Ico u T).filter fun r => SixGoalEndsMoveRound (c r) (c (r + 1))).card ≤ ((Finset.Ico u T).filter fun r => SixGoalEndsEpochsExit (c r) (c (r + 1)) a b).card := by
  have h := (sixGoalEndsEpochs_bill hχ hr H (fun z hz => sixGoalEndsEpochs_nearOf (fiveQuiet_lt H) (N z hz)) uT D S).2.2
  rw [ite_eq_right (show ¬ SixGoalEndsEpochsOut (c u) a b from fun ⟨z, hz, k⟩ => k (N z hz))] at h
  omega

/-! ## Who can leave the disc -/

/-- **The lower half of the disc over two level places is in the disc over the ends** if the square of their depth is at most the distance of the left one to the left end times that of the right one to the right end. -/
theorem sixGoalEndsEpochs_over {a b k l y : P} (ak : a 0 ≤ k 0) (lb : l 0 ≤ b 0) (kl : k 0 < l 0) (top : k 1 ≤ a 1) (h : InDisc k l y) (low : y 1 ≤ k 1)
    (d : (k 1 - a 1) ^ 2 ≤ (k 0 - a 0) * (b 0 - l 0)) : InDisc a b y := by
  have h := (inDisc_iff kl).1 h
  refine (inDisc_iff (by linarith)).2 ?_
  have h0 := (sq_nonneg (y 1 - k 1)).trans h
  obtain ⟨u0, v0⟩ : 0 ≤ y 0 - k 0 ∧ 0 ≤ l 0 - y 0 := by
    rcases mul_nonneg_iff.1 h0 with k | ⟨k1, k2⟩
    · exact k
    · constructor <;> linarith
  have p0 := sub_nonneg.2 ak
  have q0 := sub_nonneg.2 lb
  have t0 := sub_nonneg.2 low
  have d0 := sub_nonneg.2 top
  have e1 : y 1 - a 1 = -((a 1 - k 1) + (k 1 - y 1)) := by ring
  have e2 : y 0 - a 0 = (k 0 - a 0) + (y 0 - k 0) := by ring
  have e3 : b 0 - y 0 = (b 0 - l 0) + (l 0 - y 0) := by ring
  have d' : (a 1 - k 1) ^ 2 ≤ (k 0 - a 0) * (b 0 - l 0) := by linarith [show (a 1 - k 1) ^ 2 = (k 1 - a 1) ^ 2 by ring]
  have h' : (k 1 - y 1) ^ 2 ≤ (y 0 - k 0) * (l 0 - y 0) := by linarith [show (k 1 - y 1) ^ 2 = (y 1 - k 1) ^ 2 by ring]
  rw [e1, e2, e3]
  generalize y 0 - k 0 = u at *
  generalize l 0 - y 0 = v at *
  generalize k 0 - a 0 = P at *
  generalize b 0 - l 0 = Q at *
  generalize k 1 - y 1 = t at *
  generalize a 1 - k 1 = D at *
  have key : 2 * (D * t) ≤ P * v + u * Q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul d' h' (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (P * v - u * Q)]
  nlinarith

/-- A step down in a column, inwards or past the middle: `A`, `B` are the distances to the columns of the ends before, `A'`, `B'` after it, `e` the depth of a robot below. -/
theorem sixGoalEndsEpochs_colReal {A B A' B' d e d' : ℝ} (hA : 0 < A) (hB : 0 < B) (sum : A' + B' = A + B) (le : A ≤ A') (inw : B ≤ B' ∨ A + B ≤ 3 * B') (sA : 3 * (A' - A) < A) (sB : 3 * (A' - A) < B)
    (he : e ^ 2 ≤ A * B) (d0 : 0 < d) (de : d < e) (dn : 3 * (d' - d) < e - d) (d1 : 0 < d') (out : A' * B' < d' ^ 2) : A + B < 3 * d ∧ A + B < 3 * A ∧ A + B < 3 * B := by
  obtain rfl : B' = A + B - A' := by linarith
  have h1 : d' ^ 2 < e ^ 2 := by nlinarith
  have lt : A < A' := by
    rcases le.lt_or_eq with h | h
    · exact h
    · rw [← h] at out; nlinarith
  have h2 : B - A < A' - A := by
    by_contra h
    nlinarith [mul_nonneg (sub_pos.2 lt).le (sub_nonneg.2 (not_lt.1 h))]
  have h3 : A + B ≤ 3 * (A + B - A') := inw.resolve_left (by linarith)
  have hA3 : A + B < 3 * A := by linarith
  have hB3 : A + B < 3 * B := by linarith
  refine ⟨?_, hA3, hB3⟩
  by_contra h
  have h := not_lt.1 h
  have e2 : 2 * e ≤ A + B := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (A - B)]
  have k1 : 18 * d' < 7 * (A + B) := by linarith
  have k2 : (18 * d') ^ 2 < (7 * (A + B)) ^ 2 := by nlinarith
  have k3 : 2 * (A + B) ^ 2 ≤ 9 * (A' * (A + B - A')) := by nlinarith [mul_nonneg (show 0 ≤ 3 * A' - (A + B) by linarith) (sub_nonneg.2 h3)]
  nlinarith [sq_nonneg (A + B)]

/-- The bound on the depth in `sixGoalEndsEpochs_flankReal`. -/
theorem sixGoalEndsEpochs_deepReal {A B d h θ : ℝ} (h0 : 0 < h) (t0 : 0 ≤ θ) (t1 : 3 * θ < h) (dl : d ^ 2 ≤ (A - h) * (B + h)) (dr : d ^ 2 ≤ (A + h) * (B - h)) (d0 : 0 < d)
    (mA : A + B < 3 * A) (mB : A + B < 3 * B) (m : 3 * d ≤ A + B) (k0 : 9 * ((A + θ) * (A + B - (A + θ))) < (3 * d + h) ^ 2) : False := by
  obtain ⟨D, D0, D1, D2⟩ : ∃ D : ℝ, 0 ≤ D ∧ h * D + h ^ 2 ≤ A * B - d ^ 2 ∧ -D ≤ B - A := by
    rcases le_total A B with k | k
    · exact ⟨B - A, by linarith, by nlinarith, by linarith⟩
    · exact ⟨A - B, by linarith, by nlinarith, by linarith⟩
  have t2 : 9 * θ ^ 2 ≤ h ^ 2 := by nlinarith
  have δ' : -(h * D) ≤ 3 * (θ * (B - A)) := by
    have i1 := mul_le_mul_of_nonneg_left D2 t0
    have i2 := mul_le_mul_of_nonneg_right t1.le D0
    linarith
  have e0 : (A + θ) * (A + B - (A + θ)) = A * B + θ * (B - A) - θ ^ 2 := by ring
  rw [e0] at k0
  have g1 : h * (6 * D + 7 * h) < h * (6 * d) := by linarith [show (3 * d + h) ^ 2 = 9 * d ^ 2 + h * (6 * d) + h ^ 2 by ring, show h * (6 * D + 7 * h) = 6 * (h * D) + 7 * h ^ 2 by ring]
  have g2 : 6 * D + 7 * h < 6 * d := lt_of_mul_lt_mul_left g1 h0.le
  have g4 : 2 * (A + B) ^ 2 ≤ 9 * (A * B) := by nlinarith [mul_pos (sub_pos.2 mA) (sub_pos.2 mB)]
  have g5 : (6 * D + 7 * h) ^ 2 ≤ (2 * (A + B)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have g6 : 42 * (h * D) ≤ (A + B) ^ 2 := by linarith [sq_nonneg (6 * D - 7 * h), show (6 * D - 7 * h) ^ 2 = (6 * D + 7 * h) ^ 2 - 168 * (h * D) by ring, show (2 * (A + B)) ^ 2 = 4 * (A + B) ^ 2 by ring]
  have g7 : (7 * h) ^ 2 ≤ (2 * (A + B)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have g8 : (7 * (3 * d + h)) ^ 2 ≤ (9 * (A + B)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have g9 : 0 < (A + B) ^ 2 := by have : 0 < A + B := by linarith
                                  positivity
  linarith [show (7 * h) ^ 2 = 49 * h ^ 2 by ring, show (2 * (A + B)) ^ 2 = 4 * (A + B) ^ 2 by ring, show (7 * (3 * d + h)) ^ 2 = 49 * (3 * d + h) ^ 2 by ring, show (9 * (A + B)) ^ 2 = 81 * (A + B) ^ 2 by ring]

/-- The same for a step down between two robots of the disc on its level, `h` from their columns. -/
theorem sixGoalEndsEpochs_flankReal {A B A' B' d h d' : ℝ} (hA : 0 < A) (hB : 0 < B) (sum : A' + B' = A + B) (le : A ≤ A') (inw : B ≤ B' ∨ A + B ≤ 3 * B') (h0 : 0 < h) (sh : 3 * (A' - A) < h)
    (dl : d ^ 2 ≤ (A - h) * (B + h)) (dr : d ^ 2 ≤ (A + h) * (B - h)) (d0 : 0 < d) (dn : 3 * (d' - d) < h) (d1 : 0 < d') (out : A' * B' < d' ^ 2) : A + B < 3 * d ∧ A + B < 3 * A ∧ A + B < 3 * B := by
  obtain rfl : B' = A + B - A' := by linarith
  obtain ⟨θ, rfl⟩ : ∃ θ, A' = A + θ := ⟨A' - A, by ring⟩
  have t0 : 0 ≤ θ := by linarith
  have t1 : 3 * θ < h := by linarith
  have q1 : (3 * d') ^ 2 < (3 * d + h) ^ 2 := by nlinarith
  have t2 : 9 * θ ^ 2 ≤ h ^ 2 := by nlinarith
  have AB : 2 * d ≤ A + B := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (A - B - 2 * h)]
  -- the middle third
  have mid : A + B < 3 * A ∧ A + B < 3 * B := by
    rcases le_total A B with k | k
    · -- a step towards the farther end
      have m1 : 0 ≤ θ * (B - A) := mul_nonneg t0 (sub_nonneg.2 k)
      have m2 : 9 * (h * (B - A)) + 8 * h ^ 2 < h * (6 * d + h) := by nlinarith
      have m3 : 9 * (B - A) + 7 * h < 6 * d := by
        by_contra m
        nlinarith [mul_nonneg h0.le (sub_nonneg.2 (not_lt.1 m))]
      constructor <;> linarith
    · have hB3 : A + B < 3 * B := by
        rcases t0.eq_or_lt with i | i
        · subst i
          have m2 : 9 * (h * (A - B)) + 9 * h ^ 2 < h * (6 * d + h) := by nlinarith
          have m3 : 9 * (A - B) + 8 * h < 6 * d := by
            by_contra m
            nlinarith [mul_nonneg h0.le (sub_nonneg.2 (not_lt.1 m))]
          linarith
        · have := inw.resolve_left (by linarith)
          linarith
      exact ⟨by linarith, hB3⟩
  refine ⟨?_, mid⟩
  by_contra m
  have k0 : 9 * ((A + θ) * (A + B - (A + θ))) < (3 * d + h) ^ 2 := by linarith
  exact sixGoalEndsEpochs_deepReal h0 t0 t1 dl dr d0 mid.1 mid.2 (not_lt.1 m) k0

/-- A smaller distance on the level is also in the disc. -/
theorem sixGoalEndsEpochs_levelReal {A B d h h1 : ℝ} (h0 : 0 < h) (hh : h ≤ h1) (d0 : d ^ 2 ≤ A * B) (d1 : d ^ 2 ≤ (A - h1) * (B + h1)) : d ^ 2 ≤ (A - h) * (B + h) := by
  rcases le_total 0 (A - B - h) with k | k
  · nlinarith [mul_nonneg h0.le k]
  · nlinarith [mul_nonneg (sub_nonneg.2 hh) (neg_nonneg.2 k), mul_nonneg (h0.le.trans hh) (sub_nonneg.2 hh)]

/-! ## The view of a robot that sees neither end -/

/-- **With somebody below it in its column a robot below two level places goes into the disc over them, or it sinks** (`sinkBy`), in its frame: towards the middle column. -/
theorem sixGoalEndsEpochs_sinkFrame {A B y v : P} {V : Finset (P × Fin m)} (hm : 0 < m) (hχ : Chooser χ) (hl : A 1 = B 1) (hab : A 0 < B 0) (ha : A ∈ V.image Prod.fst) (hb : B ∈ V.image Prod.fst)
    (hy : y ∉ V.image Prod.fst) (hlt : y 1 < A 1) (hv : v ∈ V.image Prod.fst) (v0 : v 0 = y 0) (v1 : v 1 < y 1) (y0 : A 0 < y 0) (y1 : y 0 < B 0)
    (hne : midRule5By χ A B y V (V.image Prod.fst) ≠ y) :
    InDisc A B (midRule5By χ A B y V (V.image Prod.fst)) ∨
      ((∃ w, 0 < w ∧ w < 1 ∧ midRule5By χ A B y V (V.image Prod.fst) 0 = y 0 + w * (inward A B y * (horiz y (V.image Prod.fst) / 3))) ∧
        y 1 - min (near y (V.image Prod.fst)) (horiz y (V.image Prod.fst)) / 3 < midRule5By χ A B y V (V.image Prod.fst) 1) := by
  by_cases hC : OnCirc A B y
  · have M := fiveQuiet_frame hm hχ hl hab ha hb hy hlt (fun _ => ⟨v, hv, fun e => by rw [e] at v0; linarith, fun e => by rw [e] at v0; linarith, v1.trans hlt, fun h => by
      unfold OnCirc at h hC
      rw [v0] at h
      nlinarith [mul_pos (sub_pos.2 v1) (show 0 < 2 * A 1 - v 1 - y 1 by linarith)]⟩) hne
    rcases M.kind with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd hC h
    · exact Or.inl h
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ y 0 := ⟨A, ha, y0.ne⟩
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : A 1 < y 1 ∨ ∃ q, Above A B (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_right hC] at hne ⊢
  unfold looseRule5By at hne ⊢
  by_cases d1 : InDisc A B y
  swap
  · rw [ite_eq_left d1] at hne; exact absurd rfl hne
  rw [ite_eq_right (not_not.2 d1)] at hne ⊢
  split_ifs at hne ⊢ with d2 d3
  · exact absurd rfl hne
  · obtain ⟨w, hw, e⟩ := aim5_param (S := V.image Prod.fst) (z := y) hχ
      fun w => !₂[y 0 + w.1 * (inward A B y * (horiz y (V.image Prod.fst) / 3)), y 1 - w.2 * (min (near y (V.image Prod.fst)) (horiz y (V.image Prod.fst)) / 3)]
    have e' : sinkBy χ A B y (V.image Prod.fst) =
      !₂[y 0 + w.1 * (inward A B y * (horiz y (V.image Prod.fst) / 3)), y 1 - w.2 * (min (near y (V.image Prod.fst)) (horiz y (V.image Prod.fst)) / 3)] := e
    exact Or.inr ⟨⟨w.1, hw.1.1, hw.1.2, by rw [e']; simp⟩, (sink_low (a := A) (b := B) hχ hc hy).2⟩
  · exact absurd (Or.inl ⟨v, hv, v0, v1⟩) d3

/-- **A sink**, in the plane, of `z` to `x` below the ends `k`, `l` of its view: shorter than a third of the way to every other column, down by less than a third of that and of the distance to each robot in sight in its column, and not away from
the middle column of `k` and `l`. -/
structure SixGoalEndsEpochsSink (p : Config n) (z k l : Fin n) (x : P) : Prop where
  wide : ∀ r, p r 0 ≠ p z 0 → 3 * |x 0 - p z 0| < |p r 0 - p z 0|
  deep : ∀ r, p r 0 ≠ p z 0 → 3 * (p z 1 - x 1) < |p r 0 - p z 0|
  near : ∀ v, v ≠ z → SeesOpaque p z v → p v 0 = p z 0 → 3 * (p z 1 - x 1) < |p v 1 - p z 1|
  left : 2 * p z 0 < p k 0 + p l 0 → p z 0 ≤ x 0
  right : p k 0 + p l 0 < 2 * p z 0 → x 0 ≤ p z 0

/-- **What a robot `z` sees that moves and has somebody in sight on its left, on its right and above it, and where it lands**: `k` and `l` are the ends of its view.  It is on their level; or it lands in the disc over them; or it sinks because
there is somebody below it in its column or on both sides on its level. -/
structure SixGoalEndsEpochsView (p : Config n) (z k l : Fin n) (x : P) : Prop where
  sk : SeesOpaque p z k
  sl : SeesOpaque p z l
  ck : p k 0 < p z 0
  cl : p z 0 < p l 0
  lev : p k 1 = p l 1
  kind : p z 1 = p k 1 ∨ (p z 1 < p k 1 ∧ x 1 < p k 1 ∧ (InDisc (p k) (p l) x ∨ (∃ v, v ≠ z ∧ SeesOpaque p z v ∧ p v 0 = p z 0 ∧ p v 1 < p z 1) ∨
    ∃ v w, SeesOpaque p z v ∧ SeesOpaque p z w ∧ p v 1 = p z 1 ∧ p w 1 = p z 1 ∧ p v 0 < p z 0 ∧ p z 0 < p w 0))
  sink : p z 1 < p k 1 → (∃ v, v ≠ z ∧ SeesOpaque p z v ∧ p v 0 = p z 0 ∧ p v 1 < p z 1) → InDisc (p k) (p l) x ∨ SixGoalEndsEpochsSink p z k l x

theorem sixGoalEndsEpochs_view {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z)
    (hL : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p y 0 < p z 0) (hR : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 0 < p y 0) (hU : ∃ y, y ≠ z ∧ SeesOpaque p z y ∧ p z 1 < p y 1)
    (hm : step5 χ n m col τ s p z ≠ p z) : ∃ k l, SixGoalEndsEpochsView p z k l (step5 χ n m col τ s p z) := by
  have hσ : z ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  have e1 : step5 χ n m col τ s p z = Program.flip (s z) (rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z)) := by
    rw [← dest5 (hs z)]; exact ite_eq_left hσ
  have hx : Program.flip (s z) (step5 χ n m col τ s p z) = rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) := by
    rw [e1]; exact Program.flip_flip (hs z) _
  have hne : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) ≠ fl (s z) p z := fun h => hm (by rw [e1, h]; exact Program.flip_flip (hs z) _)
  have hq := fl_inj (hs z) hp
  have sv : ∀ i, SeesOpaque (fl (s z) p) z i ↔ SeesOpaque p z i := fun i => sees_flip (hs z) p z i
  have hT := fivePairRounds_mid (col := col) (hs z) hp n1 n2
  have mem : ∀ i, i ≠ z → SeesOpaque p z i → fl (s z) p i ∈ (globalView col (fl (s z) p) z).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have s0 : s z ≠ 0 := by rcases hs z with h | h <;> rw [h] <;> norm_num
  obtain ⟨y1, z1, v1, l1⟩ := hL
  obtain ⟨y2, z2, v2, l2⟩ := hR
  obtain ⟨y3, z3, v3, l3⟩ := hU
  obtain ⟨L, L1, L2, L3⟩ := mem_vis.1 (left_mem ⟨_, mem y1 z1 v1⟩).1
  obtain ⟨R, R1, R2, R3⟩ := mem_vis.1 (right_mem ⟨_, mem y1 z1 v1⟩).1
  obtain ⟨f1, f2, f3, f4⟩ := sixGoalCircle_viewFrame (χ := χ) (col := col) (q := fl (s z) p) (i := z) (Fin.pos (col z)) hχ hq hT
    (by rcases hs z with h | h
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩)
    (by rcases hs z with h | h
        · exact ⟨_, mem y2 z2 v2, by simp only [flip_zero', h]; linarith⟩
        · exact ⟨_, mem y1 z1 v1, by simp only [flip_zero', h]; linarith⟩)
    ⟨_, mem y3 z3 v3, by simpa only [flip_one'] using l3⟩ hne L3.symm R3.symm
  have sL := (sv L).1 L2
  have sR := (sv R).1 R2
  -- the landing in the frame
  have land : fl (s z) p z 1 = fl (s z) p L 1 ∨ (fl (s z) p z 1 < fl (s z) p L 1 ∧ Program.flip (s z) (step5 χ n m col τ s p z) 1 < fl (s z) p L 1 ∧
      (InDisc (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) (step5 χ n m col τ s p z)) ∨ FiveQuietWhy (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst))) := by
    rcases f4 with h | ⟨g1, g2, g3, g4⟩
    · exact Or.inl h
    refine Or.inr ⟨g1, ?_⟩
    rw [hx]
    by_cases hnc : OnCirc (fl (s z) p L) (fl (s z) p R) (fl (s z) p z) → ∃ w, Loose (fl (s z) p L) (fl (s z) p R) ((globalView col (fl (s z) p) z).image Prod.fst) w
    · have M := g4 hnc
      refine ⟨M.low, ?_⟩
      rcases M.kind with ⟨-, -, h | h⟩ | ⟨-, h, -⟩
      exacts [Or.inl (le_of_eq h), Or.inr h.1, Or.inl h]
    · push Not at hnc
      obtain ⟨c1, c2⟩ := hnc
      have eL : leftEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p L := L3.symm
      have eR : rightEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p R := R3.symm
      have er : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) =
          midRule5By χ (fl (s z) p L) (fl (s z) p R) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) := by
        unfold rule5By; rw [ite_eq_right hT, eL, eR]
      have F := (fiveQuiet_full (χ := χ) (col := col) (Fin.pos (col z)) hq f3 (f1.trans f2) L1.symm R1.symm L2 R2 g1 c1 fun y hy => by
        by_cases ya : y = fl (s z) p L
        · exact Or.inl ya
        by_cases yb : y = fl (s z) p R
        · exact Or.inr (Or.inl yb)
        have ly := g3 y hy ya yb
        refine Or.inr (Or.inr ⟨?_, ly⟩)
        by_contra h
        exact c2 y ⟨hy, ya, yb, ly, h⟩).resolve_left (by rw [← er]; exact hne)
      rw [er]
      exact ⟨F.1, Or.inl (F.2.elim le_of_eq fun h => h.2)⟩
  have sunk : p z 1 < p L 1 → (∃ v, v ≠ z ∧ SeesOpaque p z v ∧ p v 0 = p z 0 ∧ p v 1 < p z 1) →
      InDisc (fl (s z) p L) (fl (s z) p R) (Program.flip (s z) (step5 χ n m col τ s p z)) ∨ SixGoalEndsEpochsSink p z L R (step5 χ n m col τ s p z) := by
    rintro g1 ⟨v, vz, sv', v0, v1⟩
    have eL : leftEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p L := L3.symm
    have eR : rightEnd ((globalView col (fl (s z) p) z).image Prod.fst) = fl (s z) p R := R3.symm
    have er : rule5By χ (fl (s z) p z) (globalView col (fl (s z) p) z) =
        midRule5By χ (fl (s z) p L) (fl (s z) p R) (fl (s z) p z) (globalView col (fl (s z) p) z) ((globalView col (fl (s z) p) z).image Prod.fst) := by
      unfold rule5By; rw [ite_eq_right hT, eL, eR]
    have F := sixGoalEndsEpochs_sinkFrame (V := globalView col (fl (s z) p) z) (Fin.pos (col z)) hχ f3 (f1.trans f2) (mem L L1 sL) (mem R R1 sR) (own_not hq) (by simpa only [flip_one'] using g1)
      (mem v vz sv') (by simp only [flip_zero', v0]) (by simpa only [flip_one'] using v1) f1 f2 (by rw [← er]; exact hne)
    rw [← er, ← hx] at F
    refine F.imp id fun ⟨⟨w, w0, w1, e⟩, lo⟩ => ?_
    have H0 := horiz_pos (z := fl (s z) p z) ⟨_, mem L L1 sL, f1.ne⟩
    have sabs : |s z| = 1 := by rcases hs z with h | h <;> rw [h] <;> norm_num
    have ho : ∀ r, p r 0 ≠ p z 0 → horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ≤ |p r 0 - p z 0| := fun r hr => by
      have h3 := FiveDistinct.horiz_all (col := col) hq (i := z) (r := r) (by simp only [flip_zero']; exact fun h => hr (mul_left_cancel₀ s0 h))
      simpa only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] using h3
    have hn : ∀ v, v ≠ z → SeesOpaque p z v → p v 0 = p z 0 → near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) ≤ |p v 1 - p z 1| := fun v h1 h2 h3 => by
      have h4 := fiveQuiet_near (z := fl (s z) p z) (mem v h1 h2) (by simp only [flip_zero', h3])
      simpa only [flip_one'] using h4
    have I : inward (fl (s z) p L) (fl (s z) p R) (fl (s z) p z) = if (s z * p L 0 + s z * p R 0) / 2 < s z * p z 0 then -1 else 1 := by
      unfold inward midX; simp only [flip_zero']
    have m1 := min_le_left (near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst)) (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst))
    have m2 := min_le_right (near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst)) (horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst))
    simp only [flip_zero'] at e
    simp only [flip_one'] at lo
    generalize step5 χ n m col τ s p z = x at *
    generalize horiz (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) = d at *
    generalize near (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) = N at *
    generalize inward (fl (s z) p L) (fl (s z) p R) (fl (s z) p z) = i at *
    obtain ⟨k, k0, k1, e⟩ : ∃ k, 0 < k ∧ k < d / 3 ∧ s z * x 0 = s z * p z 0 + i * k := ⟨w * (d / 3), by positivity, by nlinarith, by rw [e]; ring⟩
    have E : 3 * |x 0 - p z 0| < d ∧ (2 * p z 0 < p L 0 + p R 0 → p z 0 ≤ x 0) ∧ (p L 0 + p R 0 < 2 * p z 0 → x 0 ≤ p z 0) := by
      have a1 : |x 0 - p z 0| < d / 3 := by
        rcases hs z with h | h <;> rw [h] at e I <;> split_ifs at I <;> rw [I] at e <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
      refine ⟨by linarith, fun h' => ?_, fun h' => ?_⟩ <;> rcases hs z with h | h <;> rw [h] at e I <;> split_ifs at I <;> rw [I] at e <;> linarith
    exact ⟨fun r hr => E.1.trans_le (ho r hr), fun r hr => by linarith [ho r hr], fun v h1 h2 h3 => by linarith [hn v h1 h2 h3], E.2.1, E.2.2⟩
  simp only [flip_zero'] at f1 f2
  simp only [flip_one'] at f3 land
  have why : FiveQuietWhy (fl (s z) p z) ((globalView col (fl (s z) p) z).image Prod.fst) → (∃ v, v ≠ z ∧ SeesOpaque p z v ∧ p v 0 = p z 0 ∧ p v 1 < p z 1) ∨
      ∃ v w, SeesOpaque p z v ∧ SeesOpaque p z w ∧ p v 1 = p z 1 ∧ p w 1 = p z 1 ∧ p v 0 < p z 0 ∧ p z 0 < p w 0 := fun h => by
    rcases h with ⟨y, hy, h1, h2⟩ | ⟨⟨y, hy, h1, h2⟩, y', hy', h1', h2'⟩
    · obtain ⟨v, v1, v2, rfl⟩ := mem_vis.1 hy
      simp only [flip_zero', flip_one'] at h1 h2
      exact Or.inl ⟨v, v1, (sv v).1 v2, mul_left_cancel₀ s0 h1, h2⟩
    · obtain ⟨v, v1, v2, rfl⟩ := mem_vis.1 hy
      obtain ⟨w, w1, w2, rfl⟩ := mem_vis.1 hy'
      simp only [flip_zero', flip_one'] at h1 h2 h1' h2'
      right
      rcases hs z with h | h <;> rw [h] at h2 h2'
      · exact ⟨v, w, (sv v).1 v2, (sv w).1 w2, h1, h1', by linarith, by linarith⟩
      · exact ⟨w, v, (sv w).1 w2, (sv v).1 v2, h1', h1, by linarith, by linarith⟩
  have dv := fiveQuiet_disc_flip (hs z) (p L) (p R) (step5 χ n m col τ s p z)
  rcases hs z with h | h
  · refine ⟨L, R, sL, sR, by rw [h] at f1; linarith, by rw [h] at f2; linarith, f3, land.imp id fun ⟨g1, g2, g3⟩ => ⟨g1, g2, g3.imp dv.1 why⟩, fun h1 h2 => (sunk h1 h2).imp dv.1 id⟩
  · refine ⟨R, L, sR, sL, by rw [h] at f2; linarith, by rw [h] at f1; linarith, f3.symm, land.imp (fun h => h.trans f3) fun ⟨g1, g2, g3⟩ => ⟨by rw [← f3]; exact g1, by rw [← f3]; exact g2, g3.imp (fun h => (fiveQuiet_disc_swap f3).1 (dv.1 h)) why⟩,
      fun h1 h2 => (sunk (by rw [f3]; exact h1) h2).imp (fun h => (fiveQuiet_disc_swap f3).1 (dv.1 h)) fun S => ⟨S.wide, S.deep, S.near, fun h => S.left (by linarith), fun h => S.right (by linarith)⟩⟩

/-! ## Who leaves the disc in one round -/

/-- **A robot that sees an end leaves the disc only from the deep middle**: if it and all that it sees are in the disc and it lands outside, it was deeper than a third of the distance `W` of the ends, and more than `W / 3` from the column of each end. -/
theorem sixGoalEndsEpochs_exitSeen {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b)
    (so : SeesOpaque p j a ∨ SeesOpaque p j b) (D : InDisc (p a) (p b) (p j)) (all : ∀ k ∈ fiveQuietInner a b, SeesOpaque p j k → InDisc (p a) (p b) (p k))
    (out : ¬ InDisc (p a) (p b) (step5 χ n m col τ s p j)) :
    p b 0 - p a 0 < 3 * (p a 1 - p j 1) ∧ p b 0 - p a 0 < 3 * (p j 0 - p a 0) ∧ p b 0 - p a 0 < 3 * (p b 0 - p j 0) := by
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have jl := fiveQuiet_low H hj
  have hm : step5 χ n m col τ s p j ≠ p j := fun h => out (by rw [h]; exact D)
  rcases sixGoalUnseen_kind hχ hp H hs ja jb so hm with ⟨sa, sb, M⟩ | ⟨-, -, h, -⟩
  swap
  · exact absurd h out
  rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
  swap
  · exact absurd h out
  rcases fiveSettledRun_drop hχ hp H hs ja jb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨why, dv, dh⟩
  · exact absurd (le_of_eq hO) out
  obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hj sa hC hm
  have s1 := M.short a j0.ne
  have s2 := M.short b j1.ne'
  rw [abs_of_neg (sub_neg.2 j0)] at s1
  rw [abs_of_pos (sub_pos.2 j1)] at s2
  have hD := (inDisc_iff hab).1 D
  have low := M.low
  have short := M.short
  have ho := fun h => out ((inDisc_iff hab).2 h)
  generalize step5 χ n m col τ s p j = x at *
  have ho : (x 0 - p a 0) * (p b 0 - x 0) < (p a 1 - x 1) ^ 2 := by
    have := not_le.1 ho
    linarith [show (x 1 - p a 1) ^ 2 = (p a 1 - x 1) ^ 2 by ring]
  have hD : (p a 1 - p j 1) ^ 2 ≤ (p j 0 - p a 0) * (p b 0 - p j 0) := by linarith [show (p j 1 - p a 1) ^ 2 = (p a 1 - p j 1) ^ 2 by ring]
  obtain ⟨t1, t2⟩ := abs_lt.1 s1
  obtain ⟨t3, t4⟩ := abs_lt.1 s2
  have inner : ∀ k, p k 1 < p a 1 → k ∈ fiveQuietInner a b := fun k h => fiveQuiet_inner.2 ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, fun e => by rw [e, H.lev] at h; exact lt_irrefl _ h⟩
  have disc : ∀ k, SeesOpaque p j k → p k 1 < p a 1 → (p a 1 - p k 1) ^ 2 ≤ (p k 0 - p a 0) * (p b 0 - p k 0) := fun k h1 h2 => by
    have := (inDisc_iff hab).1 (all k (inner k h2) h1)
    linarith [show (p k 1 - p a 1) ^ 2 = (p a 1 - p k 1) ^ 2 by ring]
  rcases why with ⟨k, kj, sk, k0, k1⟩ | ⟨k, l, sk, sl, k1, l1, k0, l0⟩
  · have dk := disc k sk (k1.trans jl)
    have dn := dv k kj sk k0
    rw [abs_of_neg (sub_neg.2 k1)] at dn
    rw [k0] at dk
    rcases le_total (p j 0) (x 0) with h | h
    · have R := sixGoalEndsEpochs_colReal (A := p j 0 - p a 0) (B := p b 0 - p j 0) (A' := x 0 - p a 0) (B' := p b 0 - x 0) (d := p a 1 - p j 1) (e := p a 1 - p k 1) (d' := p a 1 - x 1) (by linarith) (by linarith)
        (by ring) (by linarith) (c2.imp (fun h => by linarith) fun h => by linarith) (by linarith) (by linarith) dk (by linarith) (by linarith) (by linarith) (by linarith) ho
      exact ⟨by linarith [R.1], by linarith [R.2.1], by linarith [R.2.2]⟩
    · have R := sixGoalEndsEpochs_colReal (B := p j 0 - p a 0) (A := p b 0 - p j 0) (B' := x 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p j 1) (e := p a 1 - p k 1) (d' := p a 1 - x 1) (by linarith) (by linarith)
        (by ring) (by linarith) (c1.imp (fun h => by linarith) fun h => by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨by linarith [R.1], by linarith [R.2.2], by linarith [R.2.1]⟩
  · have dk := disc k sk (by rw [k1]; exact jl)
    have dl := disc l sl (by rw [l1]; exact jl)
    rw [k1] at dk
    rw [l1] at dl
    have hk := dh k k0.ne
    have hl := dh l l0.ne'
    have sk' := short k k0.ne
    have sl' := short l l0.ne'
    rw [abs_of_neg (sub_neg.2 k0)] at hk sk'
    rw [abs_of_pos (sub_pos.2 l0)] at hl sl'
    obtain ⟨r1, r2⟩ := abs_lt.1 sk'
    obtain ⟨r3, r4⟩ := abs_lt.1 sl'
    obtain ⟨h, h0, hh1, hh2, u1, u2, u3⟩ : ∃ h, 0 < h ∧ h ≤ p j 0 - p k 0 ∧ h ≤ p l 0 - p j 0 ∧ 3 * (x 0 - p j 0) < h ∧ 3 * (p j 0 - x 0) < h ∧ 3 * (p j 1 - x 1) < h := by
      rcases le_total (p j 0 - p k 0) (p l 0 - p j 0) with g | g
      · exact ⟨_, by linarith, le_rfl, g, by linarith, by linarith, by linarith⟩
      · exact ⟨_, by linarith, g, le_rfl, by linarith, by linarith, by linarith⟩
    have E1 := sixGoalEndsEpochs_levelReal (A := p j 0 - p a 0) (B := p b 0 - p j 0) (d := p a 1 - p j 1) h0 hh1 hD (by linarith)
    have E2 := sixGoalEndsEpochs_levelReal (A := p b 0 - p j 0) (B := p j 0 - p a 0) (d := p a 1 - p j 1) h0 hh2 (by linarith) (by linarith)
    rcases le_total (p j 0) (x 0) with g | g
    · have R := sixGoalEndsEpochs_flankReal (A := p j 0 - p a 0) (B := p b 0 - p j 0) (A' := x 0 - p a 0) (B' := p b 0 - x 0) (d := p a 1 - p j 1) (h := h) (d' := p a 1 - x 1) (by linarith) (by linarith)
        (by ring) (by linarith) (c2.imp (fun h => by linarith) fun h => by linarith) h0 (by linarith) E1 (by linarith) (by linarith) (by linarith) (by linarith) ho
      exact ⟨by linarith [R.1], by linarith [R.2.1], by linarith [R.2.2]⟩
    · have R := sixGoalEndsEpochs_flankReal (B := p j 0 - p a 0) (A := p b 0 - p j 0) (B' := x 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p j 1) (h := h) (d' := p a 1 - x 1) (by linarith) (by linarith)
        (by ring) (by linarith) (c1.imp (fun h => by linarith) fun h => by linarith) h0 (by linarith) E2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨by linarith [R.1], by linarith [R.2.2], by linarith [R.2.1]⟩

/-- `k` and `l` hide both ends from `z`, and another robot is below `z` in its column. -/
def SixGoalEndsEpochsStack (p : Config n) (a b z k l : Fin n) : Prop :=
  StageInside.Between p z k a ∧ StageInside.Between p z l b ∧ ∃ v ∈ fiveQuietInner a b, SeesOpaque p z v ∧ p v 0 = p z 0 ∧ p v 1 < p z 1

/-- **A robot that sees neither end leaves the disc in two ways only**, with at most four robots between the ends: the ends `k`, `l` of its view are level, higher than it, and deep, the square of their depth is more than the distance of `k` to the left
end times that of `l` to the right end; or `SixGoalEndsEpochsStack`.  Nothing is assumed about who is in the disc. -/
theorem sixGoalEndsEpochs_exitBlind {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4)
    (hz : z ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p z a) (nb : ¬ SeesOpaque p z b) (hm : step5 χ n m col τ s p z ≠ p z) (out : ¬ InDisc (p a) (p b) (step5 χ n m col τ s p z)) :
    ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsEpochsView p z k l (step5 χ n m col τ s p z) ∧ p z 1 < p k 1 ∧
      ((p k 0 - p a 0) * (p b 0 - p l 0) < (p k 1 - p a 1) ^ 2 ∨ SixGoalEndsEpochsStack p a b z k l) := by
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  obtain ⟨n1, n2⟩ := mid_not_outer H za zb
  obtain ⟨h, hh, hz1, ha1, B, sh⟩ := fiveQuiet_hider hp H (Or.inl zl) na
  obtain ⟨h', hh', hz2, hb2, B', sh'⟩ := fiveQuiet_hider hp H (Or.inl zl) nb
  have up : p h 0 < p z 0 ∧ p z 1 < p h 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B
    constructor <;> nlinarith
  have up' : p z 0 < p h' 0 ∧ p z 1 < p h' 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B'
    rw [H.lev] at e1
    constructor <;> nlinarith
  obtain ⟨k, l, V⟩ := sixGoalEndsEpochs_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, hz1, sh, up.1⟩ ⟨h', hz2, sh', up'.1⟩ ⟨h, hz1, sh, up.2⟩ hm
  have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ V.sk), fun e => nb (e ▸ V.sk)⟩
  have hl : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ V.sl), fun e => nb (e ▸ V.sl)⟩
  have ck := V.ck
  have cl := V.cl
  have lev := V.lev
  have ne0 : ∀ {i j : Fin n}, p i 0 < p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have ne1 : ∀ {i j : Fin n}, p i 1 < p j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  rcases V.kind with e | ⟨g1, g2, g3⟩
  · exact (sixGoalCircle_five four hz hk hl hh hh' (ne0 ck).symm (ne0 cl) (ne1 up.2) (ne1 up'.2) (ne0 (ck.trans cl)) (ne1 (by rw [← e]; exact up.2)) (ne0 (ck.trans up'.1)) (ne0 (up.1.trans cl)).symm
      (ne1 (by rw [← lev, ← e]; exact up'.2)) (ne0 (up.1.trans up'.1))).elim
  refine ⟨k, hk, l, hl, V, g1, ?_⟩
  obtain ⟨k0, -⟩ := fiveQuiet_strict H hk
  obtain ⟨-, l0⟩ := fiveQuiet_strict H hl
  have kt := fiveQuiet_low H hk
  rcases g3 with g | ⟨v, vz, sv, v0, v1⟩ | ⟨v, w, sv, sw, v1, w1, v0, w0⟩
  · left
    by_contra d
    exact out (sixGoalEndsEpochs_over k0.le l0.le (ck.trans cl) kt.le g g2.le (not_lt.1 d))
  · right
    have hv : v ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ sv), fun e => nb (e ▸ sv)⟩
    have hkh : h = k := by
      by_contra e
      exact sixGoalCircle_five four hz hk hl hv hh (ne0 ck).symm (ne0 cl) vz.symm (ne1 up.2) (ne0 (ck.trans cl)) (ne1 (v1.trans g1)).symm (Ne.symm e) (ne0 (by rw [v0]; exact cl)).symm (ne0 (up.1.trans cl)).symm (ne1 (v1.trans up.2))
    have hlh : h' = l := by
      by_contra e
      exact sixGoalCircle_five four hz hk hl hv hh' (ne0 ck).symm (ne0 cl) vz.symm (ne1 up'.2) (ne0 (ck.trans cl)) (ne1 (v1.trans g1)).symm (ne0 (ck.trans up'.1)) (ne0 (by rw [v0]; exact cl)).symm (Ne.symm e) (ne1 (v1.trans up'.2))
    exact ⟨hkh ▸ B, hlh ▸ B', v, hv, sv, v0, v1⟩
  · have hv : v ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ sv), fun e => nb (e ▸ sv)⟩
    have hw : w ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ sw), fun e => nb (e ▸ sw)⟩
    exact (sixGoalCircle_five four hz hk hl hv hw (ne0 ck).symm (ne0 cl) (ne0 v0).symm (ne0 w0) (ne0 (ck.trans cl)) (ne1 (by rw [v1]; exact g1)).symm (ne0 (ck.trans w0)) (ne0 (v0.trans cl)).symm
      (ne1 (by rw [w1, ← lev]; exact g1)).symm (ne0 (v0.trans w0))).elim

/-- **In a stack a robot leaves the disc only from the deep middle**, as a robot that sees an end (`sixGoalEndsEpochs_exitSeen`).  `k` and `l` are at the same part of the ways from `z` to the ends, so the middle column of `k`, `l` is on the same side of `z`
as that of the ends, and `z` sinks as it would if it saw the ends. -/
theorem sixGoalEndsEpochs_stackDeep {k l : Fin n} {x : P} (H : Pair (-1) p a b) (hz : z ∈ fiveQuietInner a b) (S : SixGoalEndsEpochsStack p a b z k l) (V : SixGoalEndsEpochsView p z k l x) (D : InDisc (p a) (p b) (p z))
    (all : ∀ y ∈ fiveQuietInner a b, SeesOpaque p z y → InDisc (p a) (p b) (p y)) (out : ¬ InDisc (p a) (p b) x) :
    p b 0 - p a 0 < 3 * (p a 1 - p z 1) ∧ p b 0 - p a 0 < 3 * (p z 0 - p a 0) ∧ p b 0 - p a 0 < 3 * (p b 0 - p z 0) := by
  have hab := fiveQuiet_lt H
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  obtain ⟨⟨t, t0, t1, k0, k1⟩, ⟨t', -, -, l0, l1⟩, v, hv, sv, v0, v1⟩ := S
  have lev := V.lev
  have et : t' = t := by
    have h := lev
    rw [k1, l1, H.lev] at h
    exact (mul_right_cancel₀ (sub_pos.2 zl).ne' (add_left_cancel h)).symm
  subst et
  have up : p z 1 < p k 1 := by rw [k1]; linarith [mul_pos t0 (sub_pos.2 zl)]
  have ka : p k 1 < p a 1 := by rw [k1]; linarith [mul_pos (sub_pos.2 t1) (sub_pos.2 zl)]
  have hD := (inDisc_iff hab).1 D
  have hx : x 1 < p k 1 := by
    rcases V.kind with h | h
    · exact absurd h up.ne
    · exact h.2.1
  rcases V.sink up ⟨v, fun e => by rw [e] at v1; exact lt_irrefl _ v1, sv, v0, v1⟩ with g | S
  · refine absurd ((inDisc_iff hab).2 ?_) out
    have hk : (p z 1 - p k 1) ^ 2 ≤ (p z 0 - p k 0) * (p l 0 - p z 0) := by
      rw [k1, k0, l0]
      linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg t')]
    exact ((fiveQuiet_homo H.lev.symm zl t0 t1 k0 k1 l0 l1 lev hk).2 (fun e => out (by rw [e]; exact D)) ((inDisc_iff (V.ck.trans V.cl)).1 g)).le
  have hv' := (inDisc_iff hab).1 (all v hv sv)
  rw [v0] at hv'
  have ho := not_le.1 fun h => out ((inDisc_iff hab).2 h)
  have wa := S.wide a z0.ne
  have wb := S.wide b z1.ne'
  have dn := S.near v (fun e => by rw [e] at v1; exact lt_irrefl _ v1) sv v0
  rw [abs_of_neg (sub_neg.2 z0)] at wa
  rw [abs_of_pos (sub_pos.2 z1)] at wb
  rw [abs_of_neg (sub_neg.2 v1)] at dn
  have a1 := le_abs_self (x 0 - p z 0)
  have a2 := neg_abs_le (x 0 - p z 0)
  have mid : p k 0 + p l 0 = 2 * p z 0 + t' * (p a 0 + p b 0 - 2 * p z 0) := by rw [k0, l0]; ring
  have e1 : ∀ y : P, (y 1 - p a 1) ^ 2 = (p a 1 - y 1) ^ 2 := fun y => by ring
  rw [e1] at hD hv' ho
  rcases le_total (p z 0) (x 0) with h | h
  · have inw : p b 0 - p z 0 ≤ p b 0 - x 0 ∨ (p z 0 - p a 0) + (p b 0 - p z 0) ≤ 3 * (p b 0 - x 0) := by
      rcases h.eq_or_lt with e | e
      · left; linarith
      right
      by_contra q
      have := S.right (by rw [mid]; linarith [mul_pos t0 (show 0 < 2 * p z 0 - (p a 0 + p b 0) by linarith)])
      linarith
    have R := sixGoalEndsEpochs_colReal (A := p z 0 - p a 0) (B := p b 0 - p z 0) (A' := x 0 - p a 0) (B' := p b 0 - x 0) (d := p a 1 - p z 1) (e := p a 1 - p v 1) (d' := p a 1 - x 1) (by linarith) (by linarith)
      (by ring) (by linarith) inw (by linarith) (by linarith) hv' (by linarith) (by linarith) (by linarith) (by linarith) ho
    exact ⟨by linarith [R.1], by linarith [R.2.1], by linarith [R.2.2]⟩
  · have inw : p z 0 - p a 0 ≤ x 0 - p a 0 ∨ (p b 0 - p z 0) + (p z 0 - p a 0) ≤ 3 * (x 0 - p a 0) := by
      rcases h.eq_or_lt with e | e
      · left; linarith
      right
      by_contra q
      have := S.left (by rw [mid]; linarith [mul_pos t0 (show 0 < (p a 0 + p b 0) - 2 * p z 0 by linarith)])
      linarith
    have R := sixGoalEndsEpochs_colReal (B := p z 0 - p a 0) (A := p b 0 - p z 0) (B' := x 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p z 1) (e := p a 1 - p v 1) (d' := p a 1 - x 1) (by linarith) (by linarith)
      (by ring) (by linarith) inw (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [R.1], by linarith [R.2.2], by linarith [R.2.1]⟩

/-- **Who leaves the disc in one round**, with everybody in it and at most four robots between the ends.  A robot from the deep middle: deeper than a third of the distance `W` of the ends and more than `W / 3` from the column of each end; or a robot that sees
neither end, below two level robots `k`, `l` for which the square of the depth is more than the distance of `k` to the left end times that of `l` to the right end. -/
theorem sixGoalEndsEpochs_exit {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4)
    (all : ∀ y ∈ fiveQuietInner a b, InDisc (p a) (p b) (p y)) (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (step5 χ n m col τ s p z)) :
    (p b 0 - p a 0 < 3 * (p a 1 - p z 1) ∧ p b 0 - p a 0 < 3 * (p z 0 - p a 0) ∧ p b 0 - p a 0 < 3 * (p b 0 - p z 0)) ∨
      (¬ SeesOpaque p z a ∧ ¬ SeesOpaque p z b ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsEpochsView p z k l (step5 χ n m col τ s p z) ∧ p z 1 < p k 1 ∧
        (p k 0 - p a 0) * (p b 0 - p l 0) < (p k 1 - p a 1) ^ 2) := by
  by_cases so : SeesOpaque p z a ∨ SeesOpaque p z b
  · exact Or.inl (sixGoalEndsEpochs_exitSeen hχ hp hs H hz so (all z hz) (fun k hk _ => all k hk) out)
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, hk, l, hl, V, g, X⟩ := sixGoalEndsEpochs_exitBlind hχ hp hs H four hz na nb (fun h => out (by rw [h]; exact all z hz)) out
  rcases X with X | X
  · exact Or.inr ⟨na, nb, k, hk, l, hl, V, g, X⟩
  · exact Or.inl (sixGoalEndsEpochs_stackDeep H hz X V (all z hz) (fun y hy _ => all y hy) out)

/-! ## After a way out -/

/-- A near place is not deep once the ends are four times as far apart. -/
theorem sixGoalEndsEpochs_shallow {a b a' b' y : P} (hab : a 0 < b 0) (h : SixGoalEndsEpochsNear a b y) (lev : a' 1 = a 1) (W : 4 * (b 0 - a 0) ≤ b' 0 - a' 0) : 3 * (a' 1 - y 1) < b' 0 - a' 0 := by
  obtain ⟨-, -, h1, h2⟩ := h
  rw [lev]
  have w := sub_pos.2 hab
  refine lt_of_lt_of_le ?_ W
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  nlinarith [mul_pos w w]

/-- For two near level places the square of their depth is at most the product of the distances of the left one to the left end and of the right one to the right end, once the ends are four times as far apart. -/
theorem sixGoalEndsEpochs_flat {a b a' b' k l : P} (hab : a 0 < b 0) (hk : SixGoalEndsEpochsNear a b k) (hl : SixGoalEndsEpochsNear a b l) (kl : k 1 = l 1) (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (lev : a' 1 = a 1)
    (W : 4 * (b 0 - a 0) ≤ b' 0 - a' 0) : (k 1 - a' 1) ^ 2 ≤ (k 0 - a' 0) * (b' 0 - l 0) := by
  have h1 := hk.toA
  have h2 := hl.toB
  have p0 := hk.left
  have q0 := hl.right
  rw [← kl] at h2
  rw [lev]
  have w := sub_pos.2 hab
  have e1 : k 0 - a' 0 = (k 0 - a 0) + (a 0 - a' 0) := by ring
  have e2 : b' 0 - l 0 = (b 0 - l 0) + (b' 0 - b 0) := by ring
  rw [e1, e2]
  have P0 := sub_nonneg.2 p0
  have Q0 := sub_nonneg.2 q0
  have u0 := sub_nonneg.2 ha
  have v0 := sub_nonneg.2 hb
  have uv : 3 * (b 0 - a 0) ≤ (a 0 - a' 0) + (b' 0 - b 0) := by linarith
  generalize k 0 - a 0 = P at *
  generalize b 0 - l 0 = Q at *
  generalize a 0 - a' 0 = u at *
  generalize b' 0 - b 0 = v at *
  generalize b 0 - a 0 = S at *
  generalize (k 1 - a 1) ^ 2 = d at *
  have d0 : d ≤ P * v + u * Q := by
    by_contra h
    have h := not_le.1 h
    have i1 := mul_le_mul_of_nonneg_right h1 v0
    have i2 := mul_le_mul_of_nonneg_right h2 u0
    have i3 : d * (3 * S) ≤ d * (u + v) := mul_le_mul_of_nonneg_left uv ((by positivity : 0 ≤ P * v + u * Q).trans h.le)
    have i4 := mul_lt_mul_of_pos_right h (show 0 < 3 * S by linarith)
    linarith
  nlinarith [mul_nonneg P0 Q0, mul_nonneg u0 v0]

/-- **After a way out nobody who was near is on the circle.** -/
theorem sixGoalEndsEpochs_off {a b a' b' y : P} (h : SixGoalEndsEpochsNear a b y) (y0 : a 0 < y 0) (y1 : y 0 < b 0) (ha : a' 0 ≤ a 0) (hb : b 0 ≤ b' 0) (lev : a' 1 = a 1) (W : 4 * (b 0 - a 0) ≤ b' 0 - a' 0) :
    ¬ OnCirc a' b' y := by
  have hab := y0.trans y1
  intro hC
  have hC := (onCirc_iff (by linarith)).1 hC
  obtain ⟨-, -, h1, h2⟩ := h
  rw [lev] at hC
  have w := sub_pos.2 hab
  rcases le_total (y 0 - a' 0) (b 0 - a 0) with k | k
  · have i1 : 3 * (b 0 - a 0) * (y 0 - a 0) < (b' 0 - y 0) * (y 0 - a' 0) := by
      rcases k.lt_or_eq with k | k
      · exact mul_lt_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · exact mul_lt_mul' (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total (b' 0 - y 0) (b 0 - a 0) with l | l
  · have i1 : 3 * (b 0 - a 0) * (b 0 - y 0) < (y 0 - a' 0) * (b' 0 - y 0) := by
      rcases l.lt_or_eq with l | l
      · exact mul_lt_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · exact mul_lt_mul' (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have := mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 l)
    have k3 := mul_lt_mul_of_pos_left (show y 0 - a 0 < b 0 - a 0 by linarith) w
    have k4 := mul_le_mul_of_nonneg_left W w.le
    nlinarith

/-- **With everybody in the disc a robot of the circle rests**, at an irrational place and before the full semicircle, unless it sees neither end. -/
theorem sixGoalEndsEpochs_circleRests {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (nC : ¬ Circle p)
    (all : ∀ k ∈ fiveQuietInner a b, InDisc (p a) (p b) (p k)) (hj : j ∈ fiveQuietInner a b) (hC : OnCirc (p a) (p b) (p j)) (ir : ¬ FiveSingleBlindRat (p a) (p b) (p j))
    (so : SeesOpaque p j a ∨ SeesOpaque p j b) : step5 χ n m col τ s p j = p j := by
  by_contra hm
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨ea, eb⟩ := fiveQuiet_onEnds H.lev.symm
  have disc : ∀ u, InDisc (p a) (p b) (p u) := fun u => by
    by_cases ua : u = a
    · rw [ua]; exact le_of_eq ea
    by_cases ub : u = b
    · rw [ub]; exact le_of_eq eb
    exact all u (fiveQuiet_inner.2 ⟨ua, ub⟩)
  rcases sixGoalUnseen_kind hχ hp H hs ja jb so hm with ⟨-, -, M⟩ | ⟨-, on, -⟩
  · rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h | ⟨u, -, -, h, -⟩⟩
    exacts [h hC, ir h, h (disc u)]
  · refine nC (fiveFourWhole_circle H fun g ga gb => ?_)
    suffices h : OnCirc (p a) (p b) (p g) by
      have := (onCirc_iff hab).1 h
      rw [this]; ring
    by_cases gj : g = j
    · rw [gj]; exact hC
    by_cases sg : SeesOpaque p j g
    · exact on g ga gb gj sg
    obtain ⟨l, hl, lj, -, ⟨t, t0, t1, l0, l1⟩, sl⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hj)) sg
    obtain ⟨la, lb⟩ := fiveQuiet_inner.1 hl
    exact absurd (on l la lb lj sl) (seg_in (disc j) (disc g) (hp.ne (Ne.symm gj)) t0 t1 l0 l1).2

/-- **After a way out nobody leaves the disc unless somebody has moved before**, with at most four robots between the ends.  In round `r` an end goes out and no end goes in, and after it all robots between the ends are at places near the old ends.
In a later round `v`, with the ends at rest since `r + 1` and everybody in the disc, `z` lands outside.  Then `z` has moved since `r + 1`; or it sees neither end, and one of the two level ends of its view has moved since `r + 1`. -/
theorem sixGoalEndsEpochs_firstExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1)))
    (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (N : ∀ y ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) y)) {v : ℕ} (H' : Pair (-1) (c v) a b)
    (ra : c v a = c (r + 1) a) (rb : c v b = c (r + 1) b) (all : ∀ y ∈ fiveQuietInner a b, InDisc (c v a) (c v b) (c v y)) (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (c v a) (c v b) (c (v + 1) z)) :
    c v z ≠ c (r + 1) z ∨
      (¬ SeesOpaque (c v) z a ∧ ¬ SeesOpaque (c v) z b ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsEpochsView (c v) z k l (c (v + 1) z) ∧ c v z 1 < c v k 1 ∧
        (c v k ≠ c (r + 1) k ∨ c v l ≠ c (r + 1) l)) := by
  obtain ⟨-, h1, h2, lev, W⟩ := sixGoalEndsEpochs_ends hχ hr H D
  have W := W M
  have hab := fiveQuiet_lt H
  obtain ⟨s, hs, es⟩ := hr.step v
  rw [es] at out ⊢
  rcases sixGoalEndsEpochs_exit hχ (hr.inj v) hs H' four all hz out with ⟨X, -⟩ | ⟨na, nb, k, hk, l, hl, V, g, X⟩
  · refine Or.inl fun e => ?_
    have Y := sixGoalEndsEpochs_shallow hab (N z hz) lev W
    rw [ra, rb, e] at X
    linarith
  · refine Or.inr ⟨na, nb, k, hk, l, hl, V, g, ?_⟩
    by_cases ek : c v k = c (r + 1) k
    swap
    · exact Or.inl ek
    by_cases el : c v l = c (r + 1) l
    swap
    · exact Or.inr el
    have Y := sixGoalEndsEpochs_flat hab (N k hk) (N l hl) (by rw [← ek, ← el]; exact V.lev) h1 h2 lev W
    rw [ra, rb, ek, el] at X
    linarith

/-- **In the round right after a way out nobody leaves the disc**, with at most four robots between the ends. -/
theorem sixGoalEndsEpochs_nextRound (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1)))
    (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (N : ∀ y ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) y)) (hz : z ∈ fiveQuietInner a b) :
    InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 2) z) := by
  by_contra out
  obtain ⟨P, h1, h2, lev, W⟩ := sixGoalEndsEpochs_ends hχ hr H D
  rcases sixGoalEndsEpochs_firstExit hχ hr four H D M N P rfl rfl (fun y hy => sixGoalEndsEpochs_inside (fiveQuiet_lt H) (N y hy) h1 h2 lev (W M)) hz out with h | ⟨-, -, k, -, l, -, -, -, h | h⟩
  exacts [h rfl, h rfl, h rfl]

/-- **After a way out no end moves in the next two rounds**, with at most four robots between the ends, all near after it, and if no end goes in. -/
theorem sixGoalEndsEpochs_twoRounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1)))
    (M : SixGoalEndsMoveRound (c r) (c (r + 1))) (N : ∀ y ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) y)) (D1 : ¬ Departure (c (r + 1)) (c (r + 2)))
    (D2 : ¬ Departure (c (r + 2)) (c (r + 3))) : ¬ SixGoalEndsMoveRound (c (r + 1)) (c (r + 2)) ∧ ¬ SixGoalEndsMoveRound (c (r + 2)) (c (r + 3)) := by
  obtain ⟨P, h1, h2, lev, W⟩ := sixGoalEndsEpochs_ends hχ hr H D
  have R : ¬ SixGoalEndsMoveRound (c (r + 1)) (c (r + 2)) := fun h => by
    obtain ⟨z, hz, k⟩ := sixGoalEndsEpochs_needOut hχ hr P D1 h
    exact k (sixGoalEndsEpochs_inside (fiveQuiet_lt H) (N z hz) h1 h2 lev (W M))
  refine ⟨R, fun h => ?_⟩
  obtain ⟨P', -⟩ := sixGoalEndsEpochs_ends hχ hr P D1
  obtain ⟨z, hz, k⟩ := sixGoalEndsEpochs_needOut hχ hr P' D2 h
  rw [sixGoalEndsMove_who P] at R
  obtain ⟨ea, eb⟩ := not_or.1 R
  have ea : c (r + 2) a = c (r + 1) a := not_not.1 ea
  have eb : c (r + 2) b = c (r + 1) b := not_not.1 eb
  rw [ea, eb] at k
  exact k (sixGoalEndsEpochs_nextRound hχ hr four H D M N hz)

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
