module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays

/-!
# Six robots: how deep the robots are between two ways in, what comes before a way in, and which low landings do harm

Hub task #8059 (continues #8040, `Opaque/SixGoalEndsPairStays.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  It stays OPEN whether a `Pair` can be lost again and again without `Goal3`** (item (1) of the task), **and whether low landings can come for ever** (item (3)); no bound and no such run is given.  Item (2) is answered in part.  Proved for every choice:

* **Between two ways in the robots are never deep** (`SixGoalEndsPairReturnsDepth.next`, `.run`).  From a `Pair` in which nobody is deeper than `W / 3`, all stay at most `7 W / 6` deep as long as no end goes in, and after each way out nobody is deeper than `W / 3` again.
* **So a loss needs one of two things** (`_before`, `_often`): a robot deeper than `W / 3` already at the new `Pair`, or a round before the loss in which the ends rest and the configuration is in `SixGoalEndsPairReturnsLeft`, a condition on ONE state.  Neither is excluded.
* **Where the four robots are after a way in of ONE end** (item (2), `_after`): a next `Pair` comes, with no way in before it, and in its round `v + 1` each is at most `W / 3` deep, or the new end did not see it in round `v`, or it moved from round `v` to `v + 1`.  In the proof `v + 1` is the first round of this `Pair`; the statement does not say so.
* **Low landings below two level NEAR robots do no harm** (item (3), `_settle`): the next way out takes the robot into the disc, however late it comes.  Left are low landings below a pair of which one robot is NOT near, and sinks from outside the disc above a robot of the own column (`SixGoalEndsPairReturnsLow`).

"The disc" is the closed disc over the ends, "the circle" its boundary, `W` the distance of the ends in the same round.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; "deep" is measured from their level.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  `Departure`: an end goes in.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most three times `W` times the distance to the column of each end.  "Low landing": `SixGoalEndsReturnLow`.  "Blind": sees neither end.  "Heir place": the place of the circle at the angle `brk m` on either side, `m` the number of colours of the palette;
"sharp": a rational place of the circle at least as deep.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsPairReturns` or `SixGoalEndsPairReturns`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).  "Four" stands for: at most four robots between the ends.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **what a run without `Goal3` does, any start**: two losses as in `Loss` after every round; or one `Pair` for ever, and then the landings of `Low` again and again, or from some round on every way out leaves in the disc each robot that is not in `Under`, and is in `SixGoalEndsMovingFewLeft` if all were near before it and it has no low landing | `_run` | PROVED for six robots.  Run; never `Goal3` from `T` on |
| **ends that go in again and again: two losses as in `Loss` after every round** | `_often` | PROVED for six robots.  Run; never `Circle` from `T` on; `Departure` again and again; the round is `T` or later |
| two losses one after the other, a `Pair` from round `v` between them up to the second one, and in round `v` a robot deeper than `W / 3`, or later a round with resting ends in `Left` | `Loss` | DEFINED |
| **from a `Pair` with nobody deeper than `W / 3`: before the next loss there is a round with resting ends in `Left`** | `_before` | PROVED.  Run; four; the `Pair` in round `v` and all at most `W / 3` deep in it; `Departure` in round `t`, none from `v` to before `t`; no `Circle` from `v` to before `t` |
| the state before a robot comes to a heir place: a robot on a sharp place that sees both ends, nobody off the circle and another sharp place that is taken, with a robot outside the disc hidden from it by one of the circle; or a blind robot below two level robots | `Left` | DEFINED, a condition on one configuration |
| **who comes to a heir place while the ends rest** | `_comes` | PROVED.  Run; four; `Pair (-1)`, no `Circle` before the round; both ends rest; the robot is on a heir place after the round, not before |
| an end goes in only if a robot is on a heir place | `_taken` | PROVED for every `n`.  `Run`; `Pair (-1)`, `Departure` |
| `j` is on a heir place; it is deeper than `W / 3` | `Heir`, `Heir.deep` | DEFINED; PROVED for every `n`.  `0 < m`, `a` left of `b`, `Heir` |
| **the state of the depths**: all at most `7 W / 6` deep, level pairs with a robot below them at most `2 W / 3` | `Depth` | DEFINED, a condition on one configuration |
| **it lasts a round, and after a way out all are at most `W / 3` deep** | `Depth.next` | PROVED.  Run; four; `Depth`, no `Departure` in the round (for the second part: an end moves) |
| it lasts up to the next `Departure` | `Depth.run` | PROVED.  Run; four; `Depth`; no `Departure` in these rounds |
| it holds if all are at most `W / 3` deep | `_shallow` | PROVED for every `n`.  `Pair (-1)`, that hypothesis |
| one robot in one round: rests, lands at most `2 W / 3` deep, or is blind below two level robots | `_mover` | PROVED.  Run; four; `Pair (-1)`, the robot between the ends |
| a robot that sees an end lands at most `2 W / 3` deep | `_sighted` | PROVED for every `n`, one round of the program.  `Chooser χ`, distinct places, signs, `Pair (-1)`, the robot between the ends, sees an end, moves |
| **the next `Pair` after ONE end went in, and how deep the others are in one of its rounds** (the statement does not say that it is the first one) | `_after` | PROVED for every `n`.  Run; `Pair o`; `e` goes in, `f` does not |
| **without the landings of `Low`: from some round on all are in `Over`, and every way out leaves in the disc each robot that is not in `Under`** | `_settle` | PROVED.  Run; four; the same `Pair` from `T` on; ways out again and again; no `Low` from `T` on |
| one robot in one round without `Low` | `_over` | PROVED.  Run; four; the `Pair` before and after the round; no `Low` in it; the robot between the ends moves or is in `Over` |
| near, or in the disc over two level near places | `Over` | DEFINED |
| **it lasts when the ends go out, and a way out takes it into the disc** | `Over.out`, `Over.inside` | PROVED, for places.  The ends go out on their level; for `.inside` `A` is left of `B` and the new distance is at least four times the old one |
| the robot moves, is blind, and is below two level robots of which one is not near | `Under` | DEFINED |
| **the low landings that are left** | `Low` | DEFINED |
| they are low landings | `_smaller` | PROVED for every `n`.  `Low` |
| a lower robot in the column, one that is seen; a place of the disc is at most `W / 2` deep; the first round with a `Departure` | `_below`, `_disc`, `_first` | PROVED.  `_below`: distinct places, `Pair (-1)`, both robots between the ends, same column, one lower.  `_disc`: `A` left of `B`, the place in the disc.  `_first`: `Departure` again and again |
| whether a `Pair` can be lost again and again, or low landings can come for ever, without `Goal3` | no name | OPEN |

## The proof

* **Depth.**  A robot that sees an end lands at most `2 W / 3` deep.  A blind one is below two level robots `k`, `l`, at most `2 W / 3` deep; it lands in the disc over them, so at most `2 / 3 + 1 / 2 = 7 / 6`, or sinks and stays above another robot.
  Let `k`, `l` be level and deeper than `2 W / 3` after a round, `z` lower.  Each of the three has rested, or was blind below a level pair of the round before.  Take the highest of the three that moved.  The two robots above it are none of the three: one that rested is too deep for an upper pair, one that moved is not higher.
  So there are five robots between the ends, but there are four.  If none of the three moved, the state before the round is contradicted.  After a way out the ends are four times as far apart, and `7 / 6` is less than `4 / 3`.
* **Losses.**  An end goes in only if a robot is on its heir place, which is deeper than `W / 3`.  So nobody is there at the start and after a way out.  A robot comes there while the ends rest: blind; or, as the place is rational, by a long move along the circle, which needs two sharp places.  The circle is not full, so somebody outside is hidden from it.
* **The next `Pair`.**  The other end `f` stays alone on top until the new end `u` climbs to its level.  In this climb `u` sees `f` and one more robot, and goes out by three times the width and height of what it sees.
* **Low landings.**  By `sixGoalEndsNever_inside` a place over two near level PLACES is in the disc after a way out.  The two robots need not be there any more: near places stay near when the ends go out.  So this lasts from the landing on.

`_taken` and `_settle` take over the text of `FiveDepartureBoundInv.stay` and `sixGoalEndsReturn_settle` with small changes; the rounds in `_after` are those of `FiveDepartureBoundPhase`, which is stated for five robots.

## What is not covered

* **Item (1): whether a `Pair` can be lost again and again without `Goal3`**, for two colours or more.  No bound on the number of losses, and no run with infinitely many.  `_often` only says what must come between two losses; it is not shown that `Left`, or a `Pair` with a robot deeper than `W / 3`, comes again and again in a run, nor that it does not.
* The two cases of `Left`.  The second one (a blind robot below two level robots) is a common state; that this robot then lands on a heir place is not part of `Left`, and not excluded.
* **Item (2), what is left**: robots that the new end did not see in the round before the one of `_after`, or that moved in it: no bound on their depth.  The next `Pair` after BOTH ends went in: nothing is said about the depths.
* **Item (3): whether low landings can come for ever**; so also those of `Low`: below a pair of which one robot is not near, and sinks from outside above a robot of the own column.  Neither excluded nor shown by a run.
* That `Low` is strictly smaller than `SixGoalEndsReturnLow` in some run: only the containment is proved, no example is given.
* A way out in whose own round a robot of `Under` lands: this robot may be outside the disc after it.
* Whether a `Pair` can stay for ever without `Goal3`; the residual of one end, `SixGoalEndsMovingFewLeft` (another task); late ways out before which not all four are near, or with a low landing in their round: `_run` gives only who is in the disc after them.
* Losses after the full semicircle.
* A bound on the number of epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* More than four robots between the ends, except where "every `n`" is written.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns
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

noncomputable section

open Classical

/-! ## How deep the robots are while no end goes in -/

section Depth

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f j u v z : Fin n} {r t T : ℕ}

/-- A place of the disc is at most half as deep as the ends are apart. -/
theorem sixGoalEndsPairReturns_disc {A B x : P} (hab : A 0 < B 0) (h : InDisc A B x) : 2 * (A 1 - x 1) ≤ B 0 - A 0 := by
  rw [inDisc_iff hab] at h
  by_contra k
  push Not at k
  nlinarith [sq_nonneg (x 0 - A 0 - (B 0 - x 0))]

/-- **A robot that sees an end lands at most two thirds of the distance of the ends deep**, for every number of robots. -/
theorem sixGoalEndsPairReturns_sighted {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b)
    (hj : j ∈ fiveQuietInner a b) (so : SeesOpaque p j a ∨ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) :
    3 * (p a 1 - step5 χ n m col τ s p j 1) ≤ 2 * (p b 0 - p a 0) := by
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have disc : InDisc (p a) (p b) (step5 χ n m col τ s p j) → 3 * (p a 1 - step5 χ n m col τ s p j 1) ≤ 2 * (p b 0 - p a 0) := fun h => by
    have := sixGoalEndsPairReturns_disc hab h
    linarith
  rcases sixGoalUnseen_kind hχ hp H hs ja jb so hm with ⟨sa, sb, M⟩ | ⟨-, -, h, -⟩
  swap
  · exact disc h
  rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
  swap
  · exact disc h
  rcases fiveSettledRun_drop hχ hp H hs ja jb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
  · exact disc (le_of_eq hO)
  have h1 := dh a j0.ne
  have h2 := dh b j1.ne'
  rw [abs_of_neg (sub_neg.2 j0)] at h1
  rw [abs_of_pos (sub_pos.2 j1)] at h2
  have := sixGoalEndsPairReturns_disc hab M.disc
  linarith

/-- **The state of the depths**: two level ends `a`, `b` with all others lower; all are at most `7 / 6` of the distance of the ends deep; and two level robots between the ends that have a robot between the ends below their level are at most `2 / 3` of it deep. -/
structure SixGoalEndsPairReturnsDepth (p : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  all : ∀ j ∈ fiveQuietInner a b, 6 * (p a 1 - p j 1) ≤ 7 * (p b 0 - p a 0)
  top : ∀ k ∈ fiveQuietInner a b, ∀ l ∈ fiveQuietInner a b, ∀ z ∈ fiveQuietInner a b, k ≠ l → p k 1 = p l 1 → p z 1 < p k 1 → 3 * (p a 1 - p k 1) ≤ 2 * (p b 0 - p a 0)

/-- It holds if nobody is deeper than a third of the distance of the ends. -/
theorem sixGoalEndsPairReturns_shallow (H : Pair (-1) p a b) (h : ∀ j ∈ fiveQuietInner a b, 3 * (p a 1 - p j 1) ≤ p b 0 - p a 0) : SixGoalEndsPairReturnsDepth p a b := by
  have hab := fiveQuiet_lt H
  exact ⟨H, fun j hj => by linarith [h j hj], fun k hk _ _ _ _ _ _ _ => by linarith [h k hk]⟩

/-- A lower robot in the column of `z`: one that `z` sees. -/
theorem sixGoalEndsPairReturns_below (hp : Function.Injective p) (H : Pair (-1) p a b) (hz : z ∈ fiveQuietInner a b) (hv : v ∈ fiveQuietInner a b) (h0 : p v 0 = p z 0) (h1 : p v 1 < p z 1) :
    ∃ w ∈ fiveQuietInner a b, w ≠ z ∧ SeesOpaque p z w ∧ p w 0 = p z 0 ∧ p w 1 < p z 1 := by
  by_cases s : SeesOpaque p z v
  · exact ⟨v, hv, fun h => by rw [h] at h1; exact lt_irrefl _ h1, s, h0, h1⟩
  obtain ⟨w, hw, wz, -, ⟨t, t0, -, e0, e1⟩, sw⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hz)) s
  refine ⟨w, hw, wz, sw, by rw [e0, h0]; ring, ?_⟩
  rw [e1]
  nlinarith

/-- **One robot in one round**: it rests; or it lands at most `2 / 3` of the distance of the ends deep; or it sees no end, is below two level robots `k`, `l`, and lands in the disc over them or above another robot. -/
theorem sixGoalEndsPairReturns_mover (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (hj : j ∈ fiveQuietInner a b) :
    c (r + 1) j = c r j ∨ 3 * (c r a 1 - c (r + 1) j 1) ≤ 2 * (c r b 0 - c r a 0) ∨
      ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c r k 0 < c r l 0 ∧ c r k 1 = c r l 1 ∧ c r j 1 < c r k 1 ∧
        (InDisc (c r k) (c r l) (c (r + 1) j) ∨ ∃ v ∈ fiveQuietInner a b, c r v 1 < c (r + 1) j 1) := by
  by_cases hm : c (r + 1) j = c r j
  · exact Or.inl hm
  right
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm ⊢
  by_cases so : SeesOpaque (c r) j a ∨ SeesOpaque (c r) j b
  · exact Or.inl (sixGoalEndsPairReturns_sighted hχ (hr.inj r) hs H hj so hm)
  obtain ⟨na, nb⟩ := not_or.1 so
  right
  obtain ⟨k, hk, l, hl, h1, h2, h3, h4, -, h | ⟨⟨v, hv, v0, v1⟩, S⟩⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hj na nb hm
  · exact ⟨k, hk, l, hl, h1.trans h2, h3, h4, Or.inl h⟩
  obtain ⟨w, hw, wz, sw, w0, w1⟩ := sixGoalEndsPairReturns_below (hr.inj r) H hj hv v0 v1
  have := S.near w wz sw w0
  rw [abs_of_neg (by linarith)] at this
  exact ⟨k, hk, l, hl, h1.trans h2, h3, h4, Or.inr ⟨w, hw, by linarith⟩⟩

/-- **The state of the depths lasts as long as no end goes in, and after a way out nobody is deeper than a third of the distance of the ends.** -/
theorem SixGoalEndsPairReturnsDepth.next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (D : SixGoalEndsPairReturnsDepth (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) :
    SixGoalEndsPairReturnsDepth (c (r + 1)) a b ∧ (SixGoalEndsMoveRound (c r) (c (r + 1)) → ∀ j ∈ fiveQuietInner a b, 3 * (c (r + 1) a 1 - c (r + 1) j 1) ≤ c (r + 1) b 0 - c (r + 1) a 0) := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  obtain ⟨H', h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H nd
  have M := fun j (hj : j ∈ fiveQuietInner a b) => sixGoalEndsPairReturns_mover hχ hr four H hj
  have all : ∀ j ∈ fiveQuietInner a b, 6 * (c r a 1 - c (r + 1) j 1) ≤ 7 * (c r b 0 - c r a 0) := fun j hj => by
    rcases M j hj with h | h | ⟨k, hk, l, hl, kl, lev, low, h | ⟨v, hv, h⟩⟩
    · rw [h]; exact D.all j hj
    · linarith
    · have k1 := D.top k hk l hl j hj (fun h => by rw [h] at kl; exact lt_irrefl _ kl) lev low
      have k2 := sixGoalEndsPairReturns_disc kl h
      have k3 := (fiveQuiet_strict H hk).1
      have k4 := (fiveQuiet_strict H hl).2
      linarith
    · linarith [D.all v hv]
  refine ⟨⟨H', fun j hj => by rw [l1]; linarith [all j hj], fun k hk l hl z hz kl lev low => ?_⟩, fun m j hj => by rw [l1]; linarith [all j hj, W m]⟩
  rw [l1]
  by_contra deep
  push Not at deep
  -- the three robots `k`, `l`, `z` are deep after the round
  have tri : ∀ x ∈ ({k, l, z} : Finset (Fin n)), x ∈ fiveQuietInner a b ∧ 2 * (c r b 0 - c r a 0) < 3 * (c r a 1 - c (r + 1) x 1) := fun x hx => by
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
    -- an upper robot of the round before is none of the three
    have out : ∀ y ∈ fiveQuietInner a b, c r x 1 < c r y 1 → 3 * (c r a 1 - c r y 1) ≤ 2 * (c r b 0 - c r a 0) → y ∉ ({k, l, z} : Finset (Fin n)) := fun y _ y1 y2 y3 => by
      by_cases ym : c (r + 1) y = c r y
      · have := (tri y y3).2
        rw [ym] at this; linarith
      · exact absurd (hmax y (Finset.mem_filter.2 ⟨y3, ym⟩)) (not_le.2 y1)
    have t1 := D.top k' hk' l' hl' x xi ne' lev' low'
    have o1 := out k' hk' low' t1
    have o2 := out l' hl' (by linarith) (by linarith)
    have sub : insert k' (insert l' ({k, l, z} : Finset (Fin n))) ⊆ fiveQuietInner a b := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hk'
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hl'
      · exact (tri y hy).1
    have card := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_insert.1 h).elim ne' o1), Finset.card_insert_of_notMem o2, Finset.card_eq_three.2 ⟨k, l, z, kl, kz, lz, rfl⟩] at card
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

/-- The state of the depths in all rounds up to the next way in. -/
theorem SixGoalEndsPairReturnsDepth.run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (D : SixGoalEndsPairReturnsDepth (c r) a b)
    (nd : ∀ k, r ≤ k → k < T → ¬ Departure (c k) (c (k + 1))) : ∀ k, r ≤ k → k ≤ T → SixGoalEndsPairReturnsDepth (c k) a b := fun k h => by
  induction k, h using Nat.le_induction with
  | base => exact fun _ => D
  | succ k h ih => exact fun h' => ((ih (by omega)).next hχ hr four (nd k h (by omega))).1

/-! ## Where the robots are after an end has gone in -/

/-- **The pair after a way in of one end**, for every number of robots.  Only `e` goes in.  Then a `Pair` of the other end `f` and a robot `u` comes, with no end going in before it, and in its round `v + 1` each other robot is at most a third of the distance of the new ends deep, or `u` did not see it
in round `v`, or it moved from round `v` to `v + 1`.  The proof takes the first round of this `Pair`, in which `u` has just climbed to the level of `f`; the statement does not record that. -/
theorem sixGoalEndsPairReturns_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∃ u v, FiveAfterBothNext o (c r) e f u ∧ r + 1 ≤ v ∧ Pair o (c (v + 1)) u f ∧ (∀ k, r + 1 ≤ k → k < v + 1 → ¬ Departure (c k) (c (k + 1))) ∧ (∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v + 1 ≤ T) ∧
      ∀ l, l ≠ u → l ≠ f → 3 * (c (v + 1) f 1 - c (v + 1) l 1) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 ∨ ¬ SeesOpaque (c v) u l ∨ c (v + 1) l ≠ c v l := by
  obtain ⟨u, w, U, h1, Pw, nd, hT⟩ := fiveDepartureCount_one hχ hr H he hf
  have ho := H.ho
  have ho' := fiveInside_neg ho
  have uf := U.nf
  have hb0 := fiveInside_broad H
  have hbr := run_broad hχ hr hb0
  -- the end `f` is alone on top until then
  have hex : ∃ v, r + 1 ≤ v ∧ Pair o (c v) u f := ⟨w, h1, Pw⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hmin : ∀ k, r + 1 ≤ k → k < Nat.find hex → ¬ Pair o (c k) u f := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  have hle : Nat.find hex ≤ w := Nat.find_min' hex ⟨h1, Pw⟩
  generalize Nat.find hex = v at g1 g2 hmin hle
  have low1 := (fiveDepartures_one hχ hr H he hf).2
  have back : ∀ k, r + 1 ≤ k → k ≤ v → ∀ g o', (o' = 1 ∨ o' = -1) → Outer o' (c v) g → Outer o' (c k) g := fun k hk hkv g o' h' hg => by
    obtain ⟨x, hx⟩ := exists_outer (hr.inj k) g h'
    have := fiveDepartureCount_outer (T := v) hχ hr (hbr k (by omega)) h' hx (fun i i1 i2 => nd i (by omega) (by omega)) v hkv le_rfl
    rwa [outer_unique hg this]
  have st : ∀ k, r + 1 ≤ k → k < v → ∀ j, j ≠ f → c k j 1 < c k f 1 := fun k h => by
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
  have hv : r + 1 < v := by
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
  refine ⟨u, v, U, by omega, g2, fun k k1 k2 => nd k k1 (by omega), fun T hE => hle.trans (hT T hE), fun l lu lf => ?_⟩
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

end Depth

/-! ## How a robot comes to a heir place -/

section Heir

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f j u v y z : Fin n} {r t T : ℕ}

/-- `j` is on the circle over the ends, at the height of the heir places. -/
def SixGoalEndsPairReturnsHeir (m : ℕ) (p : Config n) (a b j : Fin n) : Prop := OnCirc (p a) (p b) (p j) ∧ p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)

/-- **The state before a robot comes to a heir place while the ends rest**, a condition on ONE configuration.  Either (`long`) `y` is on a sharp place of the circle, sees both ends and nobody off the circle, another sharp place in its sight is taken, and a robot `w` of the circle hides from it a robot
`z` outside the disc; or (`blind`) `y` sees neither end and is below two level robots. -/
def SixGoalEndsPairReturnsLeft (m : ℕ) (p : Config n) (a b : Fin n) : Prop := ∃ y ∈ fiveQuietInner a b,
  (SeesOpaque p y a ∧ SeesOpaque p y b ∧ FiveDepartureBoundSharp m (p a) (p b) (p y) ∧ (∀ k ∈ fiveQuietInner a b, k ≠ y → SeesOpaque p y k → OnCirc (p a) (p b) (p k)) ∧
    (∃ l ∈ fiveQuietInner a b, l ≠ y ∧ SeesOpaque p y l ∧ FiveDepartureBoundSharp m (p a) (p b) (p l)) ∧
    ∃ w ∈ fiveQuietInner a b, ∃ z ∈ fiveQuietInner a b, w ≠ y ∧ z ≠ y ∧ w ≠ z ∧ OnCirc (p a) (p b) (p w) ∧ ¬ InDisc (p a) (p b) (p z) ∧ StageInside.Between p y w z) ∨
  (¬ SeesOpaque p y a ∧ ¬ SeesOpaque p y b ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 0 < p y 0 ∧ p y 0 < p l 0 ∧ p k 1 = p l 1 ∧ p y 1 < p k 1)

/-- A heir place is deeper than a third of the distance of the ends. -/
theorem SixGoalEndsPairReturnsHeir.deep (hm : 0 < m) (hab : p a 0 < p b 0) (h : SixGoalEndsPairReturnsHeir m p a b j) : p b 0 - p a 0 < 3 * (p a 1 - p j 1) := by
  have hs := fiveDepartureBound_sin hm
  have hR := fiveDepartureBound_radius hab
  rw [h.2, hR]
  nlinarith

/-- **If an end of a `Pair` goes in, a robot is on a heir place**, for every number of robots. -/
theorem sixGoalEndsPairReturns_taken (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (h : Departure (c r) (c (r + 1))) : ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c r) a b j := by
  have hab := fiveQuiet_lt H
  have hR := fiveDepartureBound_radius hab
  have hm : 0 < m := Fin.pos (col a)
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at h
  have key : ∀ j, j ≠ a → j ≠ b → fiveAfterBothIn (-1) (c r) a b (c r j) = 0 → c r j 1 = c r a 1 - radius (c r a) (c r b) * Real.sin (brk m) → ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c r) a b j := fun j ja jb h1 h2 => by
    refine ⟨j, fiveQuiet_inner.2 ⟨ja, jb⟩, (onCirc_iff hab).2 ?_, h2⟩
    unfold fiveAfterBothIn at h1; linarith
  rcases fiveDepartures_who H h with h | h
  · obtain ⟨j, ja, jb, -, hh, -⟩ := fivePairRounds_heirs (hr.inj r) H hs h
    refine key j ja jb (fiveAfterBoth_heir H hm hh).1 ?_
    rw [hh.2, hR]; unfold fiveFarWidth; ring
  · obtain ⟨j, jb, ja, -, hh, -⟩ := fivePairRounds_heirs (hr.inj r) (Pair.swap H) hs (by linarith)
    refine key j ja jb ?_ ?_
    · rw [← fiveAfterBoth_swap H]; exact (fiveAfterBoth_heir (Pair.swap H) hm hh).1
    · rw [hh.2, hR, H.lev]; unfold fiveFarWidth; ring

/-- **A robot that comes to a heir place while the ends rest**, before the full semicircle: the configuration before the round is in `SixGoalEndsPairReturnsLeft`. -/
theorem sixGoalEndsPairReturns_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (nC : ¬ Circle (c r)) (ea : c (r + 1) a = c r a) (eb : c (r + 1) b = c r b)
    (hj : j ∈ fiveQuietInner a b) (h : SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j) (h' : ¬ SixGoalEndsPairReturnsHeir m (c r) a b j) : SixGoalEndsPairReturnsLeft m (c r) a b := by
  have hab := fiveQuiet_lt H
  have hm0 : 0 < m := Fin.pos (col a)
  have hm : c (r + 1) j ≠ c r j := fun e => h' (by unfold SixGoalEndsPairReturnsHeir at h ⊢; rwa [ea, eb, e] at h)
  obtain ⟨hC, hh⟩ := h
  rw [ea, eb] at hC hh
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm hC hh
  refine ⟨j, hj, ?_⟩
  by_cases so : SeesOpaque (c r) j a ∨ SeesOpaque (c r) j b
  swap
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, hk, l, hl, h1, h2, h3, h4, -⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hj na nb hm
    exact Or.inr ⟨na, nb, k, hk, l, hl, h1, h2, h3, h4⟩
  left
  rcases sixGoalUnseen_kind hχ (hr.inj r) H hs ja jb so hm with ⟨-, -, M⟩ | ⟨cj, all, -⟩
  · exact absurd (fiveDepartureBound_ratHeir hm0 hab hh) (M.rat hC)
  obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := σ r) hχ (hr.inj r) H hs ja jb so).resolve_left hm
  have low : step5 χ n m col (σ r) s (c r) j 1 < c r a 1 := by
    have := fiveDepartureBound_sin hm0
    rw [hh, fiveDepartureBound_radius hab]
    nlinarith
  have F : FiveQuietFull (c r) a b j (step5 χ n m col (σ r) s (c r) j) := ⟨sa, sb, cj, fun k hk kj => all k (fiveQuiet_inner.1 hk).1 (fiveQuiet_inner.1 hk).2 kj, low, Or.inl hC⟩
  obtain ⟨S, L⟩ := fiveDepartureBound_heirMove (hr.inj r) H hs F hj hm hC hh
  exact ⟨sa, sb, S, F.all, L, fiveDepartureBound_hider (hr.inj r) H nC hj F⟩

/-- **What comes before a loss.**  From a `Pair` in which nobody is deeper than a third of the distance of the ends: if an end goes in in round `t`, no end before it, and there is no full semicircle before it, then in some round `s` from `v` to before `t` the ends rest and the configuration is in `SixGoalEndsPairReturnsLeft`. -/
theorem sixGoalEndsPairReturns_before {v : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c v) a b) (hv : ∀ j ∈ fiveQuietInner a b, 3 * (c v a 1 - c v j 1) ≤ c v b 0 - c v a 0) (vt : v ≤ t)
    (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (hd : Departure (c t) (c (t + 1))) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) :
    ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairReturnsLeft m (c s) a b := by
  have hm : 0 < m := Fin.pos (col a)
  have D := (sixGoalEndsPairReturns_shallow H hv).run hχ hr four nd
  have hex : ∃ k, v ≤ k ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := ⟨t, vt, sixGoalEndsPairReturns_taken hr (D t vt le_rfl).pair hd⟩
  obtain ⟨g1, j, hj, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨vt, sixGoalEndsPairReturns_taken hr (D t vt le_rfl).pair hd⟩
  have hmin : ∀ k, v ≤ k → k < Nat.find hex → ¬ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  generalize Nat.find hex = x at g1 g2 hle hmin
  have vx : v < x := lt_of_le_of_ne g1 fun h => by
    subst h
    linarith [g2.deep hm (fiveQuiet_lt H), hv j hj]
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  have Ds := D s (by omega) (by omega)
  obtain ⟨Dn, W⟩ := Ds.next hχ hr four (nd s (by omega) (by omega))
  have rest : ¬ SixGoalEndsMoveRound (c s) (c (s + 1)) := fun M => by linarith [g2.deep hm (fiveQuiet_lt Dn.pair), W M j hj]
  rw [sixGoalEndsMove_who Ds.pair] at rest
  push Not at rest
  exact ⟨s, by omega, by omega, rest.1, rest.2, sixGoalEndsPairReturns_comes hχ hr four Ds.pair (nC s (by omega) (by omega)) rest.1 rest.2 hj g2 fun h => hmin s (by omega) (by omega) ⟨j, hj, h⟩⟩

end Heir

/-! ## Low landings under two near robots -/

section Low

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b z : Fin n} {r T : ℕ}

/-- The place `x` is near for the ends `A`, `B`, or in the disc over two level places that are near. -/
def SixGoalEndsPairReturnsOver (A B x : P) : Prop := SixGoalEndsEpochsNear A B x ∨ ∃ K L : P, SixGoalEndsEpochsNear A B K ∧ SixGoalEndsEpochsNear A B L ∧ K 0 < L 0 ∧ K 1 = L 1 ∧ InDisc K L x

/-- It stays so when the ends go out on their level. -/
theorem SixGoalEndsPairReturnsOver.out {A B A' B' x : P} (h : SixGoalEndsPairReturnsOver A B x) (ha : A' 0 ≤ A 0) (hb : B 0 ≤ B' 0) (lev : A' 1 = A 1) : SixGoalEndsPairReturnsOver A' B' x :=
  h.imp (fun h => sixGoalEndsEpochs_nearOut h ha hb lev) fun ⟨K, L, h1, h2, h3⟩ => ⟨K, L, sixGoalEndsEpochs_nearOut h1 ha hb lev, sixGoalEndsEpochs_nearOut h2 ha hb lev, h3⟩

/-- **A way out takes such a place into the disc**, however long ago the robot came there. -/
theorem SixGoalEndsPairReturnsOver.inside {A B A' B' x : P} (h : SixGoalEndsPairReturnsOver A B x) (hab : A 0 < B 0) (ha : A' 0 ≤ A 0) (hb : B 0 ≤ B' 0) (lev : A' 1 = A 1) (W : 4 * (B 0 - A 0) ≤ B' 0 - A' 0) : InDisc A' B' x := by
  rcases h with h | ⟨K, L, h1, h2, h3, h4, h5⟩
  · exact sixGoalEndsEpochs_inside hab h ha hb lev W
  · exact sixGoalEndsNever_inside h1 h2 h3 h4 h5 hab ha hb lev W

/-- `z` moves, sees neither end, and is below two level robots of which one is not near. -/
def SixGoalEndsPairReturnsUnder (p q : Config n) (a b z : Fin n) : Prop := q z ≠ p z ∧ ¬ SeesOpaque p z a ∧ ¬ SeesOpaque p z b ∧ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b,
  p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧ (¬ SixGoalEndsEpochsNear (p a) (p b) (p k) ∨ ¬ SixGoalEndsEpochsNear (p a) (p b) (p l))

/-- **The low landings that are left**: the robot was outside the disc with a lower robot in its column; or it is not near after the round, and was below two level robots of which ONE WAS NOT NEAR. -/
def SixGoalEndsPairReturnsLow (p q : Config n) (a b : Fin n) : Prop := ∃ z ∈ fiveQuietInner a b, q z ≠ p z ∧
  ((¬ InDisc (p a) (p b) (p z) ∧ ∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1) ∨ (¬ SixGoalEndsEpochsNear (q a) (q b) (q z) ∧ SixGoalEndsPairReturnsUnder p q a b z))

/-- They are low landings in the sense of `SixGoalEndsReturn.lean`. -/
theorem sixGoalEndsPairReturns_smaller (h : SixGoalEndsPairReturnsLow p q a b) : SixGoalEndsReturnLow p q a b := by
  obtain ⟨z, hz, hm, h⟩ := h
  exact ⟨z, hz, hm, h.imp id fun h => h.1⟩

/-- **One robot in one round without such a landing**: if it moves, or was in `SixGoalEndsPairReturnsOver`, it is there after the round; and if an end moved, it is in the disc, or it landed below two level robots of which one was not near. -/
theorem sixGoalEndsPairReturns_over (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (L : ¬ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) (hz : z ∈ fiveQuietInner a b)
    (h : c (r + 1) z ≠ c r z ∨ SixGoalEndsPairReturnsOver (c r a) (c r b) (c r z)) :
    SixGoalEndsPairReturnsOver (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∧ (SixGoalEndsMoveRound (c r) (c (r + 1)) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) := by
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have hab := fiveQuiet_lt H
  have old : SixGoalEndsPairReturnsOver (c r a) (c r b) (c (r + 1) z) → SixGoalEndsPairReturnsOver (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∧
      (SixGoalEndsMoveRound (c r) (c (r + 1)) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) := fun h => ⟨h.out h1 h2 l1, fun M => Or.inl (h.inside hab h1 h2 l1 (W M))⟩
  by_cases e : c (r + 1) z = c r z
  · exact old (by rw [e]; exact h.resolve_left fun h => h e)
  rcases sixGoalEndsReturn_land hχ hr four H hz e with N | ⟨na, nb, k, hk, l, hl, k0, l0, lev, low, x | x⟩
  · exact old (Or.inl N)
  · by_cases N : SixGoalEndsEpochsNear (c r a) (c r b) (c r k) ∧ SixGoalEndsEpochsNear (c r a) (c r b) (c r l)
    · exact old (Or.inr ⟨_, _, N.1, N.2, k0.trans l0, lev, x⟩)
    have U : SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z := ⟨e, na, nb, k, hk, l, hl, k0, l0, lev, low, not_and_or.1 N⟩
    exact ⟨Or.inl (by_contra fun far => L ⟨z, hz, e, Or.inr ⟨far, U⟩⟩), fun _ => Or.inr U⟩
  · exact absurd ⟨z, hz, e, Or.inl x⟩ L

/-- **Without such landings every robot is in `SixGoalEndsPairReturnsOver` from some round on, and every later way out leaves in the disc each robot that did not land in this very round below two level robots of which one was not near.** -/
theorem sixGoalEndsPairReturns_settle (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (Q : ∀ r, T ≤ r → Pair (-1) (c r) a b)
    (M : ∀ U, T ≤ U → ∃ r, U ≤ r ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) (L : ∀ r, T ≤ r → ¬ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → (∀ z ∈ fiveQuietInner a b, SixGoalEndsPairReturnsOver (c r a) (c r b) (c r z)) ∧
      (SixGoalEndsMoveRound (c r) (c (r + 1)) → ∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) := by
  have one : ∀ z ∈ fiveQuietInner a b, ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsPairReturnsOver (c r a) (c r b) (c r z) := fun z hz => by
    by_cases h : ∃ u, T ≤ u ∧ c (u + 1) z ≠ c u z
    · obtain ⟨u, Tu, hu⟩ := h
      refine ⟨u + 1, by omega, fun r h => ?_⟩
      induction r, h using Nat.le_induction with
      | base => exact (sixGoalEndsPairReturns_over hχ hr four (Q u Tu) (Q (u + 1) (by omega)) (L u Tu) hz (Or.inl hu)).1
      | succ r h ih => exact (sixGoalEndsPairReturns_over hχ hr four (Q r (by omega)) (Q (r + 1) (by omega)) (L r (by omega)) hz (Or.inr ih)).1
    · push Not at h
      obtain ⟨S, TS, hS⟩ := sixGoalEndsReturn_absorb hχ hr Q hz M fun r Tr => by
        induction r, Tr using Nat.le_induction with
        | base => rfl
        | succ r Tr ih => exact (h r Tr).trans ih
      exact ⟨S, TS, fun r h => Or.inl (sixGoalEndsEpochs_nearOf (fiveQuiet_lt (Q r (TS.trans h))) (hS r h))⟩
  choose! S TS hS using one
  refine ⟨max T ((fiveQuietInner a b).sup S), le_max_left _ _, fun r h => ?_⟩
  have Tr : T ≤ r := (le_max_left _ _).trans h
  have N : ∀ z ∈ fiveQuietInner a b, SixGoalEndsPairReturnsOver (c r a) (c r b) (c r z) := fun z hz => hS z hz r ((Finset.le_sup hz).trans ((le_max_right _ _).trans h))
  exact ⟨N, fun m z hz => (sixGoalEndsPairReturns_over hχ hr four (Q r Tr) (Q (r + 1) (by omega)) (L r Tr) hz (Or.inr (N z hz))).2 m⟩

end Low

/-! ## Runs of six robots without `Goal3` -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {S T : ℕ}

/-- **Two losses, one after the other, from round `S` on, and what is between them.**  An end goes in in round `u` and the next time in round `t`; from round `v` in between `a`, `b` are a `Pair`; and in round `v` a robot is deeper than a third of the distance of the ends, or in a round `s` between `v` and `t` the ends rest and
the configuration is in `SixGoalEndsPairReturnsLeft`. -/
def SixGoalEndsPairReturnsLoss (m : ℕ) (c : ℕ → Config 6) (S : ℕ) : Prop := ∃ u v t a b, S ≤ u ∧ u < v ∧ v ≤ t ∧ Departure (c u) (c (u + 1)) ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, v ≤ k → k ≤ t → Pair (-1) (c k) a b) ∧ Departure (c t) (c (t + 1)) ∧
  ((∃ j ∈ fiveQuietInner a b, c v b 0 - c v a 0 < 3 * (c v a 1 - c v j 1)) ∨ ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairReturnsLeft m (c s) a b)

/-- The first round from `x` on in which an end goes in. -/
theorem sixGoalEndsPairReturns_first {x : ℕ} (D : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) : ∃ t, x ≤ t ∧ Departure (c t) (c (t + 1)) ∧ ∀ k, x ≤ k → k < t → ¬ Departure (c k) (c (k + 1)) :=
  ⟨Nat.find (D x), (Nat.find_spec (D x)).1, (Nat.find_spec (D x)).2, fun _ h1 h2 h => Nat.find_min (D x) h2 ⟨h1, h⟩⟩

/-- **Ends that go in again and again, without the full semicircle**: after every round there are two losses as in `SixGoalEndsPairReturnsLoss`. -/
theorem sixGoalEndsPairReturns_often (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ∀ r, T ≤ r → ¬ Circle (c r)) (D : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) (TS : T ≤ S) : SixGoalEndsPairReturnsLoss m c S := by
  have keep : ∀ {x t : ℕ} {a b : Fin 6}, Pair (-1) (c x) a b → (∀ k, x ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) → ∀ k, x ≤ k → k ≤ t → Pair (-1) (c k) a b := fun {x t a b} P nd k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => P
    | succ k h ih => exact fun h' => sixGoalEndsPairStays_round hχ hr (ih (by omega)) (nd k h (by omega))
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 109 S
  obtain ⟨x, x1, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr S V trivial hV
  obtain ⟨u, u1, hu, nu⟩ := sixGoalEndsPairReturns_first (x := x) D
  obtain ⟨a', b', P1⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  obtain ⟨v, a, b, v1, P, nv, -⟩ := FiveDepartureCount.fiveDepartureCount_next hχ hr (keep P1 nu u u1 le_rfl) hu
  obtain ⟨t, t1, ht, nt⟩ := sixGoalEndsPairReturns_first (x := v) D
  refine ⟨u, v, t, a, b, by omega, by omega, t1, hu, fun k k1 k2 => ?_, keep P nt, ht, ?_⟩
  · by_cases h : k < v
    · exact nv k k1 h
    · exact nt k (not_lt.1 h) k2
  by_cases deep : ∃ j ∈ fiveQuietInner a b, c v b 0 - c v a 0 < 3 * (c v a 1 - c v j 1)
  · exact Or.inl deep
  push Not at deep
  exact Or.inr (sixGoalEndsPairReturns_before hχ hr (sixGoalEndsNever_card P.ne.symm).le P deep t1 nt ht fun k k1 _ => nC k (by omega))

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: losses as in `SixGoalEndsPairReturnsLoss` again and again; or one `Pair` stays for ever, and then the low landings of `SixGoalEndsPairReturnsLow` come again and again, or from some round on every way out leaves in the disc each robot that did not
land in this round below two level robots of which one was not near, and is in `SixGoalEndsMovingFewLeft` if all four were near before it and no landing in it is low. -/
theorem sixGoalEndsPairReturns_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, T ≤ S → SixGoalEndsPairReturnsLoss m c S) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) ∨ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) →
        (∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) ∧
        ((∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b)) := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))
  · exact Or.inl fun S TS => sixGoalEndsPairReturns_often hχ hr (fun r h C => never r h (Or.inl C)) h TS
  right
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, Q⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  have TS : T ≤ S := (le_max_right _ _).trans h1
  by_cases g : ∀ U, ∃ r, U ≤ r ∧ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b
  · exact ⟨a, b, S, TS, Q, Or.inl g⟩
  push Not at g
  obtain ⟨U, hU⟩ := g
  have SU : S ≤ max U S := le_max_right _ _
  obtain ⟨V, hV, G⟩ := sixGoalEndsPairReturns_settle (T := max U S) hχ hr (sixGoalEndsNever_card (Q S le_rfl).ne.symm).le (fun r h => Q r (SU.trans h)) (fun X h => sixGoalEndsReturn_busy hχ hr never X (TS.trans (SU.trans h)))
    fun r h => hU r ((le_max_left _ _).trans h)
  refine ⟨a, b, V, by omega, fun r h => Q r (by omega), Or.inr fun r h M => ⟨(G r h).2 M, fun N L => ?_⟩⟩
  refine (sixGoalEndsPairStays_out hχ hr (Q r (by omega)) (Q (r + 1) (by omega)) N L M).resolve_left ?_
  rintro ⟨t, t1, t2, -⟩
  exact never t (by omega) t2

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns
