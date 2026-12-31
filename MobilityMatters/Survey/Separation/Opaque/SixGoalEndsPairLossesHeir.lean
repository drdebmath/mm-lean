module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCall

/-!
# Six robots: the robot that becomes the end need not be the one on the heir place

Hub task #8148 (continues #8133, `Opaque/SixGoalEndsPairLossesCall.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  Settled is one step of item (1): `SixGoalEndsPairLossesShutCall` DOES come in a run from a tame `Pair` with ends of two colours, and gap (a) of #8133 is REAL.**  Whether a whole `Loss` (two losses, one after the other) comes is OPEN, and so are items (2), (3) and (4).

* **Gap (a)** was: may another robot of the circle slide up past the height of the heir place in the round in which the heir comes?  It may (`_call`): there are a choice, a start and an admitted run in which the robot `2` comes to the left heir place in round `0`, the robot `3` slides past it in the same round, and in round `1` the left end goes in.
  The outermost robot of that side is then `3`, NOT the heir.  The heir has the colour of the right end, as a robot has that follows its own code; the robot `3` has the other colour.  So the claim "the new end is the heir, hence the new ends have one colour" is REFUTED as a step of a proof.
* **For EVERY choice** the state comes from a start in which a robot is on a place that is not of its colour (`_wrong`).  There the heir itself is the outermost robot, and nobody slides.

In both runs round `0` and round `1` have everything that `SixGoalEndsPairLossesCallLoss` asks of its SECOND loss (`Way`): tame, nobody on a heir place in round `0`, the ends rest in it, `SixGoalEndsPairLossesCallLong` in it, `SixGoalEndsPairLossesShutCall` in round `1`, one end and not both goes in.
**What they do not have is the first loss before it**: both start at round `0`.  So they are no example for `Loss`, and they do not show that ends go in again and again.

"Heir place": the place of the circle over the ends at the angle `brk m` on either side.  "Outermost robot": `FiveAfterBothNext`, the one that is an end once the end `e` is in.  `Departure`, "loss": an end goes in.  "Tame": `SixGoalEndsPairLossesCasesTame`.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.

## Status

All names start with `sixGoalEndsPairLossesHeir` or `SixGoalEndsPairLossesHeir`; the table leaves this out.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.  `Num`, `Out`: the bounds and equations for the coordinates, both proved to hold (`_num`, `_out`).  `Shape`: the conditions on the coordinates under which nobody is inside the circle and all columns differ.

| statement | name | status and hypotheses |
|---|---|---|
| **an admitted run with `Way` in round `0`, in which the new outermost robot is not the heir, is above it and outside of it, and the heir has the colour of the right end; the two are level in round `0`** | `_call` | PROVED, six robots, two colours, ONE choice (`Eager`), which is a `Chooser`.  No hypothesis |
| **an admitted run with `Way` in round `0`, in which the heir is the outermost robot** | `_wrong` | PROVED, six robots, two colours.  `Chooser χ` |
| what `SixGoalEndsPairLossesCallLoss` asks of its second loss, with `v = s`, `t = s + 1`, and the heir `h` | `Way` | DEFINED |
| both rounds, from a first round that ends in given places | `_way` | PROVED.  `Chooser χ`; every colour on two robots; `col 0 ≠ col 1`, `col 1 ≠ col 3`; `Num`, `Out`; `c`, `s` are cosine and sine of `brk 2`; the active robots are at least one; the first step gives `Cfg (-c) s y₀ y₁ u v x y`; `(y₀, y₁)` on the unit circle, `0 < y₁`, `-1 < y₀ ≤ -c₁`, `y₀ ≠ -c`; `z` outermost on the left, `col z ≠ col 1` |
| the state after the round is `SixGoalEndsPairLossesShutCall` | `_state` | PROVED.  `Num`, `Out`, `Shape`; `y₀ < 0`; `c`, `s` as above; `col 0 ≠ col 1`; `z` outermost on the left, `col z ≠ col 1` |
| before the round nobody is on a heir place; after it only the robot `2` | `_nobody`; `_only` | PROVED.  `_nobody`: `Num`, `Out`, `s` as above.  `_only`: `Num`, `Shape`, `y₀ < 0`, `s` as above |
| **the robot `2` reads its command and goes to the left heir place** | `_told` | PROVED for every choice.  `Num`, `Out` at the angles `Ang`, `Low`; `c`, `s` as above; `col 0 ≠ col 1`; `2` is active |
| **the robot `3` sees the robot outside the disc and slides past the height of the heir place** | `_past` | PROVED for the choice `Eager`.  `Num`, `Out`; `s₁` is the sine of `Ang`; `col 0 ≠ col 1`; `3` is active |
| **the left end goes in** | `_goes` | PROVED for every choice.  `Shape`, `Out`; `c`, `s` as above; `col 1 ≠ col 3`; `0` is active |
| one leader with the command "the next place on the other side", obeyed | `_obeys` | PROVED, `n` robots; hypotheses in its statement, among them `Reads`, `GridB`, two colours in sight, one leader, ends of two colours |
| the choice that takes a first number above `9/10` where it may; it is a `Chooser`; its slide goes more than `9/10` of the longest step | `Eager`; `_chooser`; `_eager`, `_slide` | DEFINED; PROVED, no hypothesis; PROVED, for `_slide`: level ends in sight, `z` on their circle, below them and not in its own view |
| the longest step is between `0.0117` and `0.03` | `_long` | PROVED.  Bounds for `c₁`, `s₁`, `x`, `y`; the places of the robots `0`, `3`, `5`; the columns of the others; `0` and `5` in sight |
| the places; numbers and the robot outside the disc | `Cfg`, `Ang`, `Low`, `Num`, `Out`; `_num`, `_out` | DEFINED; PROVED, no hypothesis for `_num`, `Num` for `_out` |
| the shape before and after the round | `Shape`; `_before`, `_after` | DEFINED; PROVED.  `Num`, `Out`; for `_after` also the conditions on `(y₀, y₁)` of `_way` |
| the schedule | `Sched`; `_sched` | DEFINED; PROVED.  The first set is not empty |

The other lemmas (`_cfg`, `_chord`, `_hides`, `_chart`, `_unit`, `_cp`, `_step`, `_dist` and those in the namespace of `Shape`) are PROVED steps with their hypotheses in the statement.

## The argument

The ends are `(-1, 0)` (robot `0`) and `(1, 0)` (robot `1`), of two colours, `m = 2`, so the heir places are at the angle `3π/8`.  The robots `2` and `3` are on the right and the left place number `1`, at the angle `59π/156`, that is `π/312` below the heir places.  The robot `4` is almost at the bottom, on the code point that says "place `1`: go on by `2`".
The robot `5` is outside the disc, where the line from the robot `0` through the left heir place meets the line from the robot `2` through the robot `4`.

* **Round `0`.**  The robot `4` hides `5` from `2`.  So `2` sees only robots of the circle, reads the command and goes to the left heir place.  The robot `3` sees `5`, is on a rational place, and so slides upwards.  Its longest step is at least `0.0117`; the column of the heir place is less than `0.0094` away.  A choice above `9/10` passes it.
* **Round `1`.**  The heir hides `5` from the left end.  So the end sees a closed circle with a heir on its side and two colours, and goes in.

In `_wrong` only `2` is active in round `0`.

A float computation of seconds, not used in any proof, gave the coordinates and the ratio `0.79` of the needed step to the longest one.  Everything marked PROVED is a proof in Lean.  No search or simulation was made.

## What is not covered

* **Whether a whole `Loss` comes in a run**: the first loss before these two rounds, and a run with infinitely many losses.  After the loss of `_call` the new ends are the robots `3` and `1`, of two colours, so `sixGoalEndsPairLossesShut_last` does not end the losses there; what follows is not examined.
* Whether the start of `_call` comes from an EARLIER round: the leader (robot `4`), the robot `5` and the two level robots are places of a start, not derived.
* **`_call` for other choices.**  At these places the slide must be longer than about `0.79` of the longest step (float).  Whether a choice with short slides has another example with the heir of the "right" colour is open.
* **Gap (b) of #8133**: a hidden robot outside the disc may dive.
* **Item (2)**: that every fair run reaches `Goal3`, or a run with infinitely many losses.
* **Item (3)**: the way in at round `T` itself, and both ends in.
* **Item (4)**: whether `Goal3` can be lost from `Last3`; nothing new here.
* Any bound on the number of epochs or losses; any other number of robots or colours, except for the lemmas named above.
* The algorithm as printed, and Theorem 1 of the paper.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesHeir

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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases
open MobilityMatters.Survey.Separation.Opaque.FiveGoal (FiveGoalHull)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique noH_of_gw Opened PTwo0 One two_round one_round none_round)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (Fall Hang Rises Lands Arc5 exists_fall first_round fresh5)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp Lead kp_step led_round num_of lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl)
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings (sixGoalEndsFarLandings_run sixGoalEndsFarLandings_finite)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest (sevenEndsFourBest_twice)

open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCall
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack (sixGoalComeBack_sameEnds)

noncomputable section

open Classical

/-! ## The numbers -/

section Numbers

/-- The plane angle of the grid point with index `1`, in the view of five robots with two colours. -/
def sixGoalEndsPairLossesHeirAng : ℝ := 59 * Real.pi / 156
/-- The plane angle of the code "the robot at index `1` of this half goes to the opposite heir place", in the same view. -/
def sixGoalEndsPairLossesHeirLow : ℝ := Real.pi / 2 - 5 * Real.pi / 7254

/-- The six numbers of the places: `c`, `s` for the heir places, `c₁`, `s₁` for the grid point, `u`, `v` for the leader. -/
structure SixGoalEndsPairLossesHeirNum (c s c₁ s₁ u v : ℝ) : Prop where
  h0 : c ^ 2 + s ^ 2 = 1
  h1 : c₁ ^ 2 + s₁ ^ 2 = 1
  h2 : u ^ 2 + v ^ 2 = 1
  c0 : 0.38268 < c ∧ c < 0.38269
  s0 : 0.92387 < s ∧ s < 0.92389
  c1 : 0.37333 < c₁ ∧ c₁ < 0.37338
  s1 : 0.92766 < s₁ ∧ s₁ < 0.92770
  u0 : 0.00216 < u ∧ u < 0.00217
  v0 : 0.99999 < v ∧ v < 1

/-- **The numbers of the places.** -/
theorem sixGoalEndsPairLossesHeir_num : SixGoalEndsPairLossesHeirNum (Real.cos (brk 2)) (Real.sin (brk 2)) (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng)
    (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have eb : brk 2 = Real.pi / 2 - Real.pi / 8 := by unfold brk; push_cast; ring
  have ec : Real.cos (brk 2) = Real.sin (Real.pi / 8) := by rw [eb, Real.cos_pi_div_two_sub]
  have es : Real.sin (brk 2) = Real.cos (Real.pi / 8) := by rw [eb, Real.sin_pi_div_two_sub]
  have q1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have q0 := Real.sqrt_nonneg 2
  have q2 : 1.4142135 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have q3 : √2 < 1.4142136 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c0 : 0.38268 < Real.cos (brk 2) ∧ Real.cos (brk 2) < 0.38269 := by
    rw [ec, Real.sin_pi_div_eight]
    constructor
    · have : 0.76536 < √(2 - √2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
      linarith
    · have : √(2 - √2) < 0.76538 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
      linarith
  have s0 : 0.92387 < Real.sin (brk 2) ∧ Real.sin (brk 2) < 0.92389 := by
    rw [es, Real.cos_pi_div_eight]
    constructor
    · have : 1.84774 < √(2 + √2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
      linarith
    · have : √(2 + √2) < 1.84778 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
      linarith
  have ea : sixGoalEndsPairLossesHeirAng = brk 2 + Real.pi / 312 := by unfold sixGoalEndsPairLossesHeirAng; rw [eb]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = Real.pi / 312 := ⟨_, rfl⟩
  have g1 : 0.010069 < g := by rw [hg]; linarith
  have g2 : g < 0.01007 := by rw [hg]; linarith
  have g3 := Real.sin_lt (x := g) (by linarith)
  have g4 := Real.sin_gt_sub_cube (x := g) (by linarith)
  have g5 := Real.one_sub_sq_div_two_le_cos (x := g)
  have g6 := Real.sin_sq_add_cos_sq g
  have g7 : g ^ 3 < 0.0000011 := by
    have : g ^ 3 < 0.01007 ^ 3 := pow_lt_pow_left₀ g2 (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have g8 : g ^ 2 < 0.0001015 := by nlinarith only [g1, g2]
  have g9 : Real.cos g < 0.99995 := by nlinarith only [g6, g4, g7, g1, g5, g8]
  have g4' : 0.010068 < Real.sin g := by linarith
  have g3' : Real.sin g < 0.01007 := by linarith
  have g5' : 0.999949 < Real.cos g := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 5 * Real.pi / 7254 := ⟨_, rfl⟩
  have d1 : 0.002165 < d := by rw [hd]; linarith
  have d2 : d < 0.002166 := by rw [hd]; linarith
  have d3 := Real.sin_lt (x := d) (by linarith)
  have d4 := Real.sin_gt_sub_cube (x := d) (by linarith)
  have d5 := Real.one_sub_sq_div_two_le_cos (x := d)
  have d6 := Real.sin_sq_add_cos_sq d
  have d7 : d ^ 3 < 0.0000001 := by
    have : d ^ 3 < 0.002166 ^ 3 := pow_lt_pow_left₀ d2 (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have eu : Real.cos sixGoalEndsPairLossesHeirLow = Real.sin d := by unfold sixGoalEndsPairLossesHeirLow; rw [← hd, Real.cos_pi_div_two_sub]
  have ev : Real.sin sixGoalEndsPairLossesHeirLow = Real.cos d := by unfold sixGoalEndsPairLossesHeirLow; rw [← hd, Real.sin_pi_div_two_sub]
  obtain ⟨c1, c2⟩ := c0
  obtain ⟨s1, s2⟩ := s0
  refine ⟨by linarith [Real.sin_sq_add_cos_sq (brk 2)], by linarith [Real.sin_sq_add_cos_sq sixGoalEndsPairLossesHeirAng], by linarith [Real.sin_sq_add_cos_sq sixGoalEndsPairLossesHeirLow],
    ⟨c1, c2⟩, ⟨s1, s2⟩, ?_, ?_, ?_, ?_⟩
  · rw [ea, Real.cos_add, ← hg]
    have a1 := mul_lt_mul'' c1 g5' (by norm_num) (by norm_num)
    have a2 := mul_lt_mul'' c2 g9 (by linarith) (by linarith)
    have a3 := mul_lt_mul'' s1 g4' (by norm_num) (by norm_num)
    have a4 := mul_lt_mul'' s2 g3' (by linarith) (by linarith)
    norm_num at a1 a2 a3 a4 ⊢
    constructor <;> linarith
  · rw [ea, Real.sin_add, ← hg]
    have a1 := mul_lt_mul'' s1 g5' (by norm_num) (by norm_num)
    have a2 := mul_lt_mul'' s2 g9 (by linarith) (by linarith)
    have a3 := mul_lt_mul'' c1 g4' (by norm_num) (by norm_num)
    have a4 := mul_lt_mul'' c2 g3' (by linarith) (by linarith)
    norm_num at a1 a2 a3 a4 ⊢
    constructor <;> linarith
  · rw [eu]; constructor <;> linarith
  · rw [ev]
    have d8 : d ^ 2 < 0.000005 := by nlinarith only [d1, d2]
    have d9 : 0.002 < Real.sin d := by linarith
    refine ⟨by linarith, ?_⟩
    by_contra h
    nlinarith only [d6, d9, not_lt.1 h]

/-- **The robot outside the disc**: its place `z` is on the line from the left end behind the left heir place, and on the line from the right grid point behind the leader. -/
structure SixGoalEndsPairLossesHeirOut (c s c₁ s₁ u v x y : ℝ) : Prop where
  x0 : -0.2938 < x ∧ x < -0.2929
  y0 : 1.0572 < y ∧ y < 1.0580
  far : 1 < x ^ 2 + y ^ 2
  heir : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ -c = -1 + t * (x - -1) ∧ -s = 0 + t * (-y - 0)
  lead : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ u = c₁ + t * (x - c₁) ∧ -v = -s₁ + t * (-y - -s₁)

theorem sixGoalEndsPairLossesHeir_out {c s c₁ s₁ u v : ℝ} (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) : ∃ x y, SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y := by
  obtain ⟨-, -, -, ⟨c1, c2⟩, ⟨s1, s2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := N
  obtain ⟨w, hw⟩ : ∃ w, w = v - s₁ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c₁ - u := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (1 + c₁) * w + s₁ * r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (1 - c) * w + s * r := ⟨_, rfl⟩
  have w1 : 0.07229 < w := by rw [hw]; linarith
  have w2 : w < 0.07234 := by rw [hw]; linarith
  have r1 : 0.37116 < r := by rw [hr]; linarith
  have r2 : r < 0.37122 := by rw [hr]; linarith
  have b1 := mul_lt_mul'' (show 0.61731 < 1 - c by linarith) w1 (by norm_num) (by norm_num)
  have b2 := mul_lt_mul'' (show 1 - c < 0.61732 by linarith) w2 (by linarith) (by linarith)
  have b3 := mul_lt_mul'' s1 r1 (by norm_num) (by norm_num)
  have b4 := mul_lt_mul'' s2 r2 (by linarith) (by linarith)
  have b5 := mul_lt_mul'' (show 0.75601 < c₁ + c by linarith) w1 (by norm_num) (by norm_num)
  have b6 := mul_lt_mul'' (show c₁ + c < 0.75607 by linarith) w2 (by linarith) (by linarith)
  have b7 := mul_lt_mul'' (show 0.00377 < s₁ - s by linarith) r1 (by norm_num) (by norm_num)
  have b8 := mul_lt_mul'' (show s₁ - s < 0.00383 by linarith) r2 (by linarith) (by linarith)
  norm_num at b1 b2 b3 b4 b5 b6 b7 b8
  have hk : A = B + (c₁ + c) * w + (s₁ - s) * r := by rw [hA, hB]; ring
  have B0 : 0.3874 < B := by rw [hB]; linarith
  have B1 : B < 0.3877 := by rw [hB]; linarith
  have t3 : 1.1444 * B < A := by linarith
  have t4 : A < 1.1450 * B := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = A / B := ⟨_, rfl⟩
  have tB : t * B = A := by rw [ht]; exact div_mul_cancel₀ _ (by linarith)
  have t1 : 1.1444 < t := by rw [ht, lt_div_iff₀ (by linarith)]; exact t3
  have t2 : t < 1.1450 := by rw [ht, div_lt_iff₀ (by linarith)]; exact t4
  have a1 := mul_lt_mul'' t1 (show 0.61731 < 1 - c by linarith) (by norm_num) (by norm_num)
  have a2 := mul_lt_mul'' t2 (show 1 - c < 0.61732 by linarith) (by linarith) (by linarith)
  have a3 := mul_lt_mul'' t1 s1 (by norm_num) (by norm_num)
  have a4 := mul_lt_mul'' t2 s2 (by linarith) (by linarith)
  norm_num at a1 a2 a3 a4
  refine ⟨-1 + t * (1 - c), t * s, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ⟨1 / t, by positivity, by rw [div_lt_one (by linarith)]; linarith, by field_simp; ring, by field_simp; ring⟩, ?_⟩
  · have := mul_self_nonneg (-1 + t * (1 - c))
    have := mul_lt_mul'' a3 a3 (by norm_num) (by norm_num)
    norm_num at this; linarith
  have neg : -1 + t * (1 - c) - c₁ < 0 := by linarith
  refine ⟨(u - c₁) / (-1 + t * (1 - c) - c₁), div_pos_of_neg_of_neg (by linarith) neg, by rw [div_lt_one_of_neg neg]; linarith, by rw [div_mul_cancel₀ _ neg.ne]; ring, ?_⟩
  rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff neg.ne]
  rw [hA, hB, hw, hr] at tB
  linear_combination -tB

end Numbers

/-! ## The six places -/

section Places

variable {m : ℕ} {k₀ k₁ y₀ y₁ u v x y : ℝ}

/-- **The six places**: the ends `0`, `1` at `(-1, 0)`, `(1, 0)`; the robot `2` that obeys; the robot `3` that slides; the leader `4`; the robot `5` outside the disc. -/
def sixGoalEndsPairLossesHeirCfg (k₀ k₁ y₀ y₁ u v x y : ℝ) : Config 6 := ![!₂[-1, 0], !₂[1, 0], !₂[k₀, -k₁], !₂[y₀, -y₁], !₂[u, -v], !₂[x, -y]]

/-- The properties of the six numbers that hold before and after the round. -/
structure SixGoalEndsPairLossesHeirShape (k₀ k₁ y₀ y₁ u v x y : ℝ) : Prop where
  ck : k₀ ^ 2 + k₁ ^ 2 = 1
  cy : y₀ ^ 2 + y₁ ^ 2 = 1
  cl : u ^ 2 + v ^ 2 = 1
  far : 1 < x ^ 2 + y ^ 2
  hk : 0 < k₁
  hy : 0 < y₁
  hl : 0 < v
  hz : 0 < y ∧ y < 1.06
  xz : -1 < x ∧ x < 1
  ky : k₀ ≠ y₀
  kl : k₀ ≠ u
  kz : k₀ ≠ x
  yl : y₀ ≠ u
  yz : y₀ ≠ x
  lz : u ≠ x

theorem sixGoalEndsPairLossesHeir_cfg (k₀ k₁ y₀ y₁ u v x y : ℝ) :
    (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0 0 = -1 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0 1 = 0) ∧ (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1 0 = 1 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1 1 = 0) ∧
    (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 0 = k₀ ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 1 = -k₁) ∧ (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 0 = y₀ ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 1 = -y₁) ∧
    (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 0 = u ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 1 = -v) ∧ (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 0 = x ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 1 = -y) := by
  simp [sixGoalEndsPairLossesHeirCfg]

/-- Two robots of the unit circle see each other, if nobody is inside it. -/
theorem sixGoalEndsPairLossesHeir_chord {n : ℕ} {p : Config n} {i j : Fin n} (hp : Function.Injective p) (ij : i ≠ j) (hi : p i 0 ^ 2 + p i 1 ^ 2 = 1) (hj : p j 0 ^ 2 + p j 1 ^ 2 = 1) (h : ∀ l, 1 ≤ p l 0 ^ 2 + p l 1 ^ 2) : SeesOpaque p i j :=
  Distinct.sees_of fun l li lj b b0 b1 e0 e1 => by
    have hl := h l
    have e : p l 0 ^ 2 + p l 1 ^ 2 = 1 - b * (1 - b) * ((p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2) := by
      rw [← e0, ← e1]; linear_combination (1 - b) * hi + b * hj
    have pos : 0 < (p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2 := by
      by_contra hn
      have q0 := sq_nonneg (p j 0 - p i 0)
      have q1 := sq_nonneg (p j 1 - p i 1)
      refine ij (hp (P_ext ?_ ?_))
      · have : p j 0 - p i 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
        linarith
      · have : p j 1 - p i 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
        linarith
    have := mul_pos (mul_pos b0 (sub_pos.2 b1)) pos
    linarith

namespace SixGoalEndsPairLossesHeirShape

variable (S : SixGoalEndsPairLossesHeirShape k₀ k₁ y₀ y₁ u v x y)
include S

theorem cols : (-1 < k₀ ∧ k₀ < 1) ∧ (-1 < y₀ ∧ y₀ < 1) ∧ (-1 < u ∧ u < 1) := by
  have key : ∀ {p q : ℝ}, p ^ 2 + q ^ 2 = 1 → 0 < q → -1 < p ∧ p < 1 := fun {p q} h hq => abs_lt.1 ((sq_lt_one_iff_abs_lt_one p).1 (by have := pow_pos hq 2; linarith))
  exact ⟨key S.ck S.hk, key S.cy S.hy, key S.cl S.hl⟩

theorem inj : Function.Injective (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) := fun i j h => by
  obtain ⟨⟨a0, -⟩, ⟨b0, -⟩, ⟨c0, -⟩, ⟨d0, -⟩, ⟨e0, -⟩, ⟨f0, -⟩⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  obtain ⟨⟨k1, k2⟩, ⟨g1, g2⟩, ⟨l1, l2⟩⟩ := S.cols
  obtain ⟨z1, z2⟩ := S.xz
  have g := congrArg (fun q : P => q 0) h
  have n1 := S.ky; have n2 := S.kl; have n3 := S.kz; have n4 := S.yl; have n5 := S.yz; have n6 := S.lz
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, b0, c0, d0, e0, f0] at g; first | linarith | exact n1 g | exact n2 g | exact n3 g | exact n4 g | exact n5 g | exact n6 g | exact n1 g.symm | exact n2 g.symm | exact n3 g.symm | exact n4 g.symm | exact n5 g.symm | exact n6 g.symm)

/-- The norms: `5` is outside the unit circle, all others are on it. -/
theorem norm : (∀ i, i ≠ 5 → sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 1 ^ 2 = 1) ∧
    1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 1 ^ 2 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  constructor
  · intro i hi
    fin_cases i
    · show sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0 0 ^ 2 + _ = _; rw [a0]; simp only [Fin.zero_eta, a1]; norm_num
    · show sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1 1 ^ 2 = _; rw [b0, b1]; norm_num
    · show sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 1 ^ 2 = _; rw [c0, c1, neg_sq]; exact S.ck
    · show sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 1 ^ 2 = _; rw [d0, d1, neg_sq]; exact S.cy
    · show sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 0 ^ 2 + sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 1 ^ 2 = _; rw [e0, e1, neg_sq]; exact S.cl
    · exact absurd rfl hi
  · rw [f0, f1, neg_sq]; exact S.far

/-- All robots of the circle see each other. -/
theorem sees {i j : Fin 6} (hi : i ≠ 5) (hj : j ≠ 5) (ij : i ≠ j) : SeesOpaque (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) i j :=
  sixGoalEndsPairLossesHeir_chord S.inj ij (S.norm.1 i hi) (S.norm.1 j hj) fun l => by
    by_cases h : l = 5
    · rw [h]; exact S.norm.2.le
    · exact (S.norm.1 l h).ge

/-- Between the ends: columns and heights. -/
theorem between : ∀ i, i ≠ 0 → i ≠ 1 → (-1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 0 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 0 < 1) ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 1 < 0 ∧ -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y i 1 := by
  obtain ⟨-, -, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  obtain ⟨hk, hy, hl⟩ := S.cols
  have key : ∀ {p q : ℝ}, p ^ 2 + q ^ 2 = 1 → 0 < q → -q < 0 ∧ -1.06 < -q := fun {p q} h hq => ⟨by linarith, by nlinarith [sq_nonneg p]⟩
  intro i i0 i1
  fin_cases i
  · exact absurd rfl i0
  · exact absurd rfl i1
  · show (-1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 0 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 0 < 1) ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 1 < 0 ∧ -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 2 1
    rw [c0, c1]; exact ⟨hk, key S.ck S.hk⟩
  · show (-1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 0 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 0 < 1) ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 1 < 0 ∧ -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 3 1
    rw [d0, d1]; exact ⟨hy, key S.cy S.hy⟩
  · show (-1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 0 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 0 < 1) ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 1 < 0 ∧ -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 4 1
    rw [e0, e1]; exact ⟨hl, key S.cl S.hl⟩
  · show (-1 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 0 ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 0 < 1) ∧ sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 1 < 0 ∧ -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5 1
    rw [f0, f1]; exact ⟨S.xz, by linarith [S.hz.1], by linarith [S.hz.2]⟩

omit S in
/-- The circle over the ends is the unit circle. -/
theorem circ (q : P) : (OnCirc (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) q ↔ q 0 ^ 2 + q 1 ^ 2 = 1) ∧
    (InDisc (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) q ↔ q 0 ^ 2 + q 1 ^ 2 ≤ 1) ∧
    midX (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) = 0 ∧ radius (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) = 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  have M : midX (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) = 0 := by unfold midX; rw [a0, b0]; norm_num
  have R : radius (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) = 1 := by unfold radius; rw [a0, b0]; norm_num
  unfold OnCirc InDisc
  rw [M, R, a1, sub_zero, sub_zero, one_pow]
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩

theorem pair : Pair (-1) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  refine ⟨Or.inr rfl, fun j hj => Or.inl ?_, fun j hj => Or.inl ?_, by rw [a0, b0]; norm_num, by rw [a1, b1], fun j h0 h1 => by rw [a1]; exact (S.between j h0 h1).2.1⟩
  · by_cases h : j = 1
    · rw [h, a0, b0]; norm_num
    · rw [a0]; linarith [(S.between j hj h).1.1]
  · by_cases h : j = 0
    · rw [h, a0, b0]; norm_num
    · rw [b0]; linarith [(S.between j h hj).1.2]

/-- The state is tame. -/
theorem tame : SixGoalEndsPairLossesCasesTame (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  have d : ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, -1.06 < sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y j 1 := fun j hj => (S.between j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2).2.2
  refine ⟨0, le_rfl, by rw [a0, b0]; norm_num, S.pair, fun j hj => ?_, fun j hj _ _ _ _ _ _ _ => ?_⟩ <;>
  · have := d j hj; rw [a0, b0, a1]; norm_num at this ⊢; linarith

end SixGoalEndsPairLossesHeirShape

end Places

/-! ## Who reads the command for the opposite heir place goes there -/

section Obeys

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i l : Fin n}

/-- **The only leader shows "the robot at your index goes to the opposite heir place"**: the robot goes there.  `told_moves` with the target.  Its own colour does not occur. -/
theorem sixGoalEndsPairLossesHeir_obeys (H : Reads E w col B a b i) (hm : 0 < m) (hG : GridB E w B) (hk : 1 < E.k) (hA : ¬ E.Arc (w i)) (hl : l ∈ B) (hlA : E.Arc (w l)) (hs : side (w l) = side (w i))
    (hc : E.code (w l) = E.mv (E.idx (w i)) (E.I + 2)) (hS : ¬ E.SameEnds) (one : ∀ x ∈ B, E.Arc (w x) → x = l) (g : Prop) : act3 E g = .go (heirPt E (-side (w i))) := by
  have hli : l ≠ i := fun e => hA (e ▸ hlA)
  have hla := H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩
  have ht : E.I + 2 < E.M := by unfold View.M; omega
  have hT : ∃ t, E.Told2 t := by
    refine ⟨E.I + 2, ThreeWaiting.inner_empty H, ht, ⟨_, hla, by rw [H.me]; exact hs, by rw [H.me]; exact hc⟩, Or.inr ⟨hS, by omega, Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨hla, fun o ho => ?_⟩⟩⟩⟩
    obtain ⟨x, x1, -, x3, rfl⟩ := H.mem_arcs.1 ho
    rw [one x x1 x3]
  have ht0 : Nat.find hT = E.I + 2 := by
    obtain ⟨-, h1, ⟨o, ho, o1, o2⟩, -⟩ := Nat.find_spec hT
    obtain ⟨x, x1, -, x3, rfl⟩ := H.mem_arcs.1 ho
    rw [H.me] at o2
    rw [one x x1 x3] at o2
    exact (mv_inj h1 ht (o2.symm.trans hc)).2
  rw [ThreeWaiting.act3_grid hm hk (H.gridOK.2 hG), ite_eq_right (by rw [H.me]; exact hA), ite_eq_left ⟨_, hla⟩]
  unfold follow3
  rw [dite_eq_left hT, ht0, H.me, ite_eq_left (by omega), ite_eq_right (by omega)]

end Obeys

/-! ## A choice that takes long steps -/

section Eager

/-- **The choice**: two numbers with the wanted property, the first above `9 / 10` if there are such; otherwise the choice of the library. -/
def sixGoalEndsPairLossesHeirEager : Choice := fun A => if h : ∃ w : ℝ × ℝ, Unit2 w ∧ 9 / 10 < w.1 ∧ A w then h.choose else chooseTwo A

theorem sixGoalEndsPairLossesHeir_chooser : Chooser sixGoalEndsPairLossesHeirEager := by
  constructor
  · intro A
    unfold sixGoalEndsPairLossesHeirEager
    split_ifs with h
    · exact h.choose_spec.1
    · exact chooseTwo_unit A
  · intro A ex
    unfold sixGoalEndsPairLossesHeirEager
    split_ifs with h
    · exact h.choose_spec.2.2
    · exact chooseTwo_spec ex

theorem sixGoalEndsPairLossesHeir_eager {A : ℝ × ℝ → Prop} (h : ∃ w : ℝ × ℝ, Unit2 w ∧ 9 / 10 < w.1 ∧ A w) : 9 / 10 < (sixGoalEndsPairLossesHeirEager A).1 ∧ (sixGoalEndsPairLossesHeirEager A).1 < 1 := by
  unfold sixGoalEndsPairLossesHeirEager
  rw [dite_eq_left h]
  exact ⟨h.choose_spec.2.1, h.choose_spec.1.1.2⟩

/-- **With this choice a shift takes more than `9 / 10` of the longest step.**  `slide_good`, with the interval `(9 / 10, 1)`. -/
theorem sixGoalEndsPairLossesHeir_slide {S : Finset P} {a b z : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    ∃ w : ℝ, 9 / 10 < w ∧ w < 1 ∧ slide5By sixGoalEndsPairLossesHeirEager a b z S = lower a b (z 0 + away a b z * w * slideStep a b z S) := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have h3 := horiz_pos ⟨a, ha, h1.ne⟩
  have h4 := slideStep_pos hab ha hz h1 hlt
  have h5 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hs0 : away a b z ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |t * (away a b z * slideStep a b z S)| < horiz z S / 3 := by
    intro t ht
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos ht.1, abs_of_pos h4]
    nlinarith [ht.1, ht.2]
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have ha' := horiz_le ha h1.ne
  have hb' := horiz_le hb h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  have hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2 ≤ radius a b ^ 2 := fun t ht => by
    obtain ⟨h6, h7⟩ := abs_lt.1 (hn t ht)
    refine sq_le_sq' ?_ ?_ <;> rw [hr] <;> unfold midX <;> linarith
  have C := good_countable (S := S) (z := z) (bent_lower (a := a) (b := b) (x := z 0) (h := away a b z * slideStep a b z S) (mul_ne_zero hs0 h4.ne') hin)
    (fun t ht => by simpa [lower] using ⟨ht.1.ne', hs0, h4.ne'⟩)
    (fun t ht => by
      have := hn t ht
      simp only [lower, Matrix.cons_val_zero, add_sub_cancel_left]; linarith)
    fun _ t ht => by
      have h6 := hin t ht
      have h7 := away_sq (a := a) (b := b) (z := z) (mul_pos ht.1 h4)
      rw [show away a b z * (t * slideStep a b z S) = t * (away a b z * slideStep a b z S) by ring] at h7
      have h8 : √(radius a b ^ 2 - (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2) < a 1 - z 1 := by
        rw [Real.sqrt_lt' (by linarith)]
        unfold OnCirc at hC; nlinarith
      show z 1 < a 1 - √(radius a b ^ 2 - (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2)
      linarith
  obtain ⟨t, ht, hg⟩ : ∃ t ∈ Set.Ioo (9 / 10 : ℝ) 1, Good S z (lower a b (z 0 + t * (away a b z * slideStep a b z S))) := by
    by_contra h
    push Not at h
    have hc : (Set.Ioo (9 / 10 : ℝ) 1).Countable := C.mono fun t ht => by
      have h1 := ht.1
      exact ⟨⟨by linarith, ht.2⟩, h t ht⟩
    exact not_le_of_gt Cardinal.aleph0_lt_continuum ((Cardinal.mk_Ioo_real (by norm_num)).symm.le.trans hc.le_aleph0)
  have ex : ∃ w : ℝ × ℝ, Unit2 w ∧ 9 / 10 < w.1 ∧ Good5 S z (lower a b (z 0 + away a b z * w.1 * slideStep a b z S)) := by
    refine ⟨(t, t ^ 2), unit2_sq ⟨by linarith [ht.1], ht.2⟩, ht.1, good5_of_good ?_⟩
    simp only
    rw [show away a b z * t * slideStep a b z S = t * (away a b z * slideStep a b z S) by ring]
    exact hg
  obtain ⟨e1, e2⟩ := sixGoalEndsPairLossesHeir_eager ex
  exact ⟨_, e1, e2, rfl⟩

end Eager

/-! ## The start and the state after the round -/

section Round

variable {c s c₁ s₁ u v x y y₀ y₁ : ℝ} {col : Fin 6 → Fin 2} {χ : Choice} {τ : Set (Fin 6)}

theorem sixGoalEndsPairLossesHeir_before (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) : SixGoalEndsPairLossesHeirShape c₁ s₁ (-c₁) s₁ u v x y := by
  obtain ⟨-, h1, h2, -, -, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := N
  obtain ⟨⟨x1, x2⟩, ⟨g1, g2⟩, far, -, -⟩ := O
  exact ⟨h1, by rw [neg_sq]; exact h1, h2, far, by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by intro h; linarith, by intro h; linarith, by intro h; linarith, by intro h; linarith, by intro h; linarith, by intro h; linarith⟩

theorem sixGoalEndsPairLossesHeir_after (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (hy : y₀ ^ 2 + y₁ ^ 2 = 1) (y1 : 0 < y₁) (_ : -1 < y₀) (r : y₀ ≤ -c₁) (ne : y₀ ≠ -c) :
    SixGoalEndsPairLossesHeirShape (-c) s y₀ y₁ u v x y := by
  obtain ⟨h0, -, h2, ⟨c1, c2⟩, ⟨s1, s2⟩, ⟨d1, d2⟩, -, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := N
  obtain ⟨⟨x1, x2⟩, ⟨g1, g2⟩, far, -, -⟩ := O
  exact ⟨by rw [neg_sq]; exact h0, hy, h2, far, by linarith, y1, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ne.symm, by intro h; linarith, by intro h; linarith, by intro h; linarith, by intro h; linarith, by intro h; linarith⟩

/-- A robot strictly between two others hides them from each other. -/
theorem sixGoalEndsPairLossesHeir_hides {n : ℕ} {p : Config n} {i l j : Fin n} (li : l ≠ i) (lj : l ≠ j) (h : StageInside.Between p i l j) : ¬ SeesOpaque p i j := fun k => by
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  refine k l li lj ⟨1 - t, t, sub_pos.2 t1, t0, by ring, P_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e0]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [e1]; ring

/-- Who sees both ends and is one of the robots of the circle: nobody else but `5` can be off it. -/
theorem SixGoalEndsPairLossesHeirShape.all {k₀ k₁ : ℝ} (S : SixGoalEndsPairLossesHeirShape k₀ k₁ y₀ y₁ u v x y) {j : Fin 6} (h : j ≠ 5) :
    OnCirc (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y j) := (SixGoalEndsPairLossesHeirShape.circ _).1.2 (S.norm.1 j h)

theorem SixGoalEndsPairLossesHeirShape.off {k₀ k₁ : ℝ} (S : SixGoalEndsPairLossesHeirShape k₀ k₁ y₀ y₁ u v x y) :
    ¬ OnCirc (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5) ∧
    ¬ InDisc (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5) := by
  have h := S.norm.2
  obtain ⟨h1, h2, -, -⟩ := SixGoalEndsPairLossesHeirShape.circ (k₀ := k₀) (k₁ := k₁) (y₀ := y₀) (y₁ := y₁) (u := u) (v := v) (x := x) (y := y) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 5)
  exact ⟨fun k => by linarith [h1.1 k], fun k => by linarith [h2.1 k]⟩

theorem SixGoalEndsPairLossesHeirShape.base {k₀ k₁ : ℝ} (S : SixGoalEndsPairLossesHeirShape k₀ k₁ y₀ y₁ u v x y) : Base (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  refine ⟨by rw [a1, b1], fun r hr => ?_, fun r hr => ?_, fun r h0 h1 => by rw [a1]; exact (S.between r h0 h1).2.1.ne, by decide⟩
  · by_cases h : r = 1
    · rw [h, a0, b0]; norm_num
    · rw [a0]; exact (S.between r hr h).1.1
  · by_cases h : r = 0
    · rw [h, a0, b0]; norm_num
    · rw [b0]; exact (S.between r h hr).1.2

theorem SixGoalEndsPairLossesHeirShape.bod {k₀ k₁ : ℝ} (S : SixGoalEndsPairLossesHeirShape k₀ k₁ y₀ y₁ u v x y) : Bod (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y) 0 1 = {2, 3, 4} := by
  have key : ∀ j : Fin 6, (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 5) ↔ j ∈ ({2, 3, 4} : Finset (Fin 6)) := by decide
  ext j
  rw [mem_bod, ← key]
  exact ⟨fun h => ⟨h.1, h.2.1, fun k => S.off.1 (k ▸ h.2.2)⟩, fun h => ⟨h.1, h.2.1, S.all h.2.2⟩⟩

/-! ### The chart of a view of five robots with two colours -/

theorem sixGoalEndsPairLossesHeir_chart {R : View 2} (h : R.n = 5) : R.I = 20 ∧ R.M = 23 ∧ R.G = 464 ∧ warp R (((1 : ℕ) : ℝ) * R.alpha) = sixGoalEndsPairLossesHeirAng ∧
    warp R (Real.pi / 2 - R.alpha * (((49 : ℕ) : ℝ) + 1) / ((R.G : ℝ) + 1)) = sixGoalEndsPairLossesHeirLow := by
  have hp := Real.pi_pos
  have hI : R.I = 20 := by unfold View.I; rw [h]
  have hM : R.M = 23 := by unfold View.M; rw [hI]
  have hG : R.G = 464 := by unfold View.G; rw [hI, hM]
  have ha : R.alpha = Real.pi / 40 := by unfold View.alpha; rw [hI]; push_cast; ring
  have hb : brk 2 = 3 * Real.pi / 8 := by unfold brk; push_cast; ring
  have hw : ∀ t, Real.pi / 80 < t → warp R t = 3 * Real.pi / 8 + (t - Real.pi / 80) * (10 / 39) := fun t ht => by
    unfold warp
    rw [ha, hb, ite_eq_right (by linarith)]
    have : (Real.pi / 2 - 3 * Real.pi / 8) / (Real.pi / 2 - Real.pi / 40 / 2) = 10 / 39 := by
      rw [div_eq_div_iff (by linarith) (by norm_num)]; ring
    rw [this]; ring
  refine ⟨hI, hM, hG, ?_, ?_⟩
  · rw [hw _ (by rw [ha]; push_cast; linarith), ha]; unfold sixGoalEndsPairLossesHeirAng; push_cast; ring
  · rw [hG, hw _ (by rw [ha]; push_cast; linarith), ha]; unfold sixGoalEndsPairLossesHeirLow; push_cast; ring

/-- The unit coordinates are the coordinates. -/
theorem sixGoalEndsPairLossesHeir_unit {k₀ k₁ : ℝ} (q : P) : Program.unit (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) q = (q 0, q 1) := by
  obtain ⟨⟨-, a1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg k₀ k₁ y₀ y₁ u v x y
  obtain ⟨-, -, M, R⟩ := SixGoalEndsPairLossesHeirShape.circ (k₀ := k₀) (k₁ := k₁) (y₀ := y₀) (y₁ := y₁) (u := u) (v := v) (x := x) (y := y) q
  unfold Program.unit
  rw [M, R, a1]; simp

theorem sixGoalEndsPairLossesHeir_cp {k₀ k₁ t θ e : ℝ} {R : View 2} {q : P} (he : e = 1 ∨ e = -1) (h : warp R t = θ) (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) (q0 : q 0 = e * Real.cos θ) (q1 : q 1 = -Real.sin θ) :
    cp R (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 0) (sixGoalEndsPairLossesHeirCfg k₀ k₁ y₀ y₁ u v x y 1) q = polar e t 1 := by
  unfold cp
  rw [sixGoalEndsPairLossesHeir_unit, show ((q 0, q 1) : ℝ × ℝ) = polar e θ 1 by rw [q0, q1]; simp [polar], bend_polar (unwarp_half (by norm_num)) he h0 h1, ← h, ThreeGrid.unwarp_warp (by norm_num)]

/-- In the frame with sign `1` an active robot goes where its rule says. -/
theorem sixGoalEndsPairLossesHeir_step {n m : ℕ} {col : Fin n → Fin m} {τ : Set (Fin n)} {p : Config n} {i : Fin n} (h : i ∈ τ) : step5 χ n m col τ (fun _ => 1) p i = rule5By χ (p i) (globalView col p i) := by
  have e : step5 χ n m col τ (fun _ => 1) p i = Program.flip 1 (rule5By χ (fl 1 p i) (globalView col (fl 1 p) i)) := by
    rw [← FiveLifts.dest5 (Or.inl rfl)]; exact ite_eq_left h
  rw [e, FiveLifts.fl_one, InnerPoint.flip_one]

/-- **The robot `2` reads the command and goes to the left heir place**, for every choice, whatever its colour is. -/
theorem sixGoalEndsPairLossesHeir_told (N : SixGoalEndsPairLossesHeirNum c s (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow))
    (O : SixGoalEndsPairLossesHeirOut c s (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y) (ec : c = Real.cos (brk 2)) (es : s = Real.sin (brk 2))
    (hc : col 0 ≠ col 1) (h2 : (2 : Fin 6) ∈ τ) :
    step5 χ 6 2 col τ (fun _ => 1) (sixGoalEndsPairLossesHeirCfg (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (-Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y) 2 =
      !₂[-c, -s] := by
  have S := sixGoalEndsPairLossesHeir_before N O
  have hπ := Real.pi_pos
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩⟩ := sixGoalEndsPairLossesHeir_cfg (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (-Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y
  rw [sixGoalEndsPairLossesHeir_step h2]
  have cpk := fun (R : View 2) (q : P) (e t θ : ℝ) => sixGoalEndsPairLossesHeir_cp (k₀ := Real.cos sixGoalEndsPairLossesHeirAng) (k₁ := Real.sin sixGoalEndsPairLossesHeirAng) (y₀ := -Real.cos sixGoalEndsPairLossesHeirAng) (y₁ := Real.sin sixGoalEndsPairLossesHeirAng)
    (u := Real.cos sixGoalEndsPairLossesHeirLow) (v := Real.sin sixGoalEndsPairLossesHeirLow) (x := x) (y := y) (R := R) (q := q) (e := e) (t := t) (θ := θ)
  have hbod := S.bod
  have circ := fun q => SixGoalEndsPairLossesHeirShape.circ (k₀ := Real.cos sixGoalEndsPairLossesHeirAng) (k₁ := Real.sin sixGoalEndsPairLossesHeirAng) (y₀ := -Real.cos sixGoalEndsPairLossesHeirAng) (y₁ := Real.sin sixGoalEndsPairLossesHeirAng)
    (u := Real.cos sixGoalEndsPairLossesHeirLow) (v := Real.sin sixGoalEndsPairLossesHeirLow) (x := x) (y := y) q
  have hid : ¬ SeesOpaque (sixGoalEndsPairLossesHeirCfg (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (-Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y) 2 5 := by
    obtain ⟨t, t0, t1, g0, g1⟩ := O.lead
    exact sixGoalEndsPairLossesHeir_hides (l := 4) (by decide) (by decide) ⟨t, t0, t1, by rw [e0, c0, f0]; exact g0, by rw [e1, c1, f1]; exact g1⟩
  have all := fun j (hj : j ≠ 5) => S.all hj
  have B := S.base
  have hp := S.inj
  have low := S.between
  have see := fun i j => S.sees (i := i) (j := j)
  generalize sixGoalEndsPairLossesHeirCfg (Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (-Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y = p at *
  have si : ∀ j, j ≠ 2 → SeesOpaque p 2 j → OnCirc (p 0) (p 1) (p j) := fun j _ sj => all j fun k => hid (k ▸ sj)
  have hab := B.lt
  have hlow : ∀ j ∈ Bod p 0 1, p j 1 < p 0 1 := fun j hj => by rw [a1]; exact (low j (mem_bod.1 hj).1 (mem_bod.1 hj).2.1).2.1
  have mem : ∀ j, j ∈ Bod p 0 1 ↔ j = 2 ∨ j = 3 ∨ j = 4 := fun j => by rw [hbod]; simp
  have m2 : (0 : ℕ) < 2 := by norm_num
  have H := reads_cv (col := col) m2 hp B.level hab ((mem 2).2 (Or.inl rfl)) si hlow
  have hR : (Num p 2 0 1).n = 5 := by rw [num_n m2, hbod]; rfl
  have hV : (viewAt (p 0) (p 1) (p 2) (globalView col p 2)).n = (Num p 2 0 1).n := view_num m2 hp B.level hab (all 2 (by decide)) si
  have hE : (cv p col 0 1 2).n = 5 := ((chart_n m2).trans hV).trans hR
  obtain ⟨-, -, -, w1, w2⟩ := sixGoalEndsPairLossesHeir_chart hR
  obtain ⟨i1, i2, i3, -, -⟩ := sixGoalEndsPairLossesHeir_chart hE
  have hER : (cv p col 0 1 2).n = (Num p 2 0 1).n := hE.trans hR.symm
  have A0 : 0 < sixGoalEndsPairLossesHeirAng := by unfold sixGoalEndsPairLossesHeirAng; positivity
  have A1 : sixGoalEndsPairLossesHeirAng ≤ Real.pi / 2 := by unfold sixGoalEndsPairLossesHeirAng; linarith
  have L0 : 0 < sixGoalEndsPairLossesHeirLow := by unfold sixGoalEndsPairLossesHeirLow; linarith
  have L1 : sixGoalEndsPairLossesHeirLow ≤ Real.pi / 2 := by unfold sixGoalEndsPairLossesHeirLow; linarith
  have g2 : cp (Num p 2 0 1) (p 0) (p 1) (p 2) = (cv p col 0 1 2).grid 1 1 := by
    rw [grid_num hER, cpk _ (p 2) 1 _ _ (Or.inl rfl) w1 A0 A1 (by rw [c0, one_mul]) c1]; rfl
  have g3 : cp (Num p 2 0 1) (p 0) (p 1) (p 3) = (cv p col 0 1 2).grid (-1) 1 := by
    rw [grid_num hER, cpk _ (p 3) (-1) _ _ (Or.inr rfl) w1 A0 A1 (by rw [d0, neg_one_mul]) d1]; rfl
  have g4 : cp (Num p 2 0 1) (p 0) (p 1) (p 4) = (cv p col 0 1 2).codePt 1 49 := by
    rw [codePt_num hER, cpk _ (p 4) 1 _ _ (Or.inl rfl) w2 L0 L1 (by rw [e0, one_mul]) e1]; rfl
  obtain ⟨k1, -, k3, k4⟩ := Reads.codePt_spec (E := cv p col 0 1 2) m2 (s := 1) (Or.inl rfl) (g := 49) (by rw [i3]; norm_num)
  have n2 : ¬ (cv p col 0 1 2).Arc (cp (Num p 2 0 1) (p 0) (p 1) (p 2)) := not_arc_grid (f := 1) le_rfl (by rw [i1]; norm_num) (by rw [g2])
  have n3 : ¬ (cv p col 0 1 2).Arc (cp (Num p 2 0 1) (p 0) (p 1) (p 3)) := not_arc_grid (f := 1) le_rfl (by rw [i1]; norm_num) (by rw [g3]; rfl)
  have x2 : (cv p col 0 1 2).idx (cp (Num p 2 0 1) (p 0) (p 1) (p 2)) = 1 := by rw [g2]; exact idx_grid _ one_pos (by rw [i1]; norm_num)
  have x3 : (cv p col 0 1 2).idx (cp (Num p 2 0 1) (p 0) (p 1) (p 3)) = 1 := by rw [g3]; exact idx_grid _ one_pos (by rw [i1]; norm_num)
  have sd : side (cp (Num p 2 0 1) (p 0) (p 1) (p 2)) = 1 := by rw [g2]; exact side_grid (Or.inl rfl) (by rw [i1]; norm_num)
  have one : ∀ j ∈ Bod p 0 1, (cv p col 0 1 2).Arc (cp (Num p 2 0 1) (p 0) (p 1) (p j)) → j = 4 := fun j hj h => by
    rcases (mem j).1 hj with rfl | rfl | rfl
    · exact absurd h n2
    · exact absurd h n3
    · rfl
  have hG : GridB (cv p col 0 1 2) (fun j => cp (Num p 2 0 1) (p 0) (p 1) (p j)) (Bod p 0 1) := by
    refine ⟨fun j hj j' hj' ne h h' => absurd ((one j hj h).trans (one j' hj' h').symm) ne, fun j hj => ?_⟩
    rcases (mem j).1 hj with rfl | rfl | rfl
    · right; beta_reduce; rw [x2]; exact one_pos
    · right; beta_reduce; rw [x3]; exact one_pos
    · left; beta_reduce; rw [g4]; exact k1
  have hk : 1 < (cv p col 0 1 2).k := Finset.one_lt_card.2 ⟨col 0, Finset.mem_image.2 ⟨_, (H.left _).2 rfl, rfl⟩, col 1, Finset.mem_image.2 ⟨_, (H.right _).2 rfl, rfl⟩, hc⟩
  have act := fun g => sixGoalEndsPairLossesHeir_obeys H m2 hG hk n2 ((mem 4).2 (Or.inr (Or.inr rfl))) (by rw [g4]; exact k1) (by rw [sd, g4]; exact k3)
    (by rw [x2, g4, k4]; unfold View.mv; rw [i1, i2]) (by rw [H.sameEnds]; exact hc) one g
  have lt2 : p 2 1 < p 0 1 := hlow 2 ((mem 2).2 (Or.inl rfl))
  rw [(mid5_sees B (by decide) (by decide) (see 2 0 (by decide) (by decide) (by decide)) (see 2 1 (by decide) (by decide) (by decide))).1]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨B.level, hab⟩), ite_eq_right lt2.ne, ite_eq_right, ite_eq_left (all 2 (by decide))]
  · unfold circleRule5By
    rw [ite_eq_left]
    · have act' := act (Apart3 (viewAt (p 0) (p 1) (p 2) (globalView col p 2)))
      rw [show side ((fun j => cp (Num p 2 0 1) (p 0) (p 1) (p j)) 2) = 1 from sd] at act'
      unfold cv at act'
      rw [act', ← FourRise.heir_plane m2 _ (Or.inr rfl)]
      unfold perform3
      simp only
      rw [bend_back m2]
      obtain ⟨-, -, M, R⟩ := circ (p 0)
      refine P_ext ?_ ?_
      · simp [Program.perform, polar, M, R, ec]
      · simp [Program.perform, polar, R, a1, es]
    · left
      rintro q ⟨hq, -, -, -, h⟩
      obtain ⟨j, j1, j2, rfl⟩ := mem_vis.1 hq
      exact h (si j j1 j2)
  · rintro (h | ⟨q, hq, h1, h3, h4⟩)
    · linarith
    · obtain ⟨j, j1, j2, rfl⟩ := mem_vis.1 hq
      have j0 : j ≠ 0 := fun k => h1 (by rw [k])
      have j3 : j ≠ 1 := fun k => h3 (by rw [k])
      have := (low j j0 j3).2.1
      rw [a1] at h4; linarith

end Round

/-! ## The robot that slides past the heir place, and the end that goes in -/

section Slide

variable {c s c₁ s₁ u v x y y₀ y₁ : ℝ} {col : Fin 6 → Fin 2} {χ : Choice} {τ : Set (Fin 6)}

theorem sixGoalEndsPairLossesHeir_dist {r : ℝ} {p q : P} (h : r ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : r ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  exact Real.le_sqrt_of_sq_le h

/-- The longest step of the slide of the robot `3`, from below and from above. -/
theorem sixGoalEndsPairLossesHeir_long {p : Config 6} {V : Finset P} (hc : 0.37333 < c₁ ∧ c₁ < 0.37338) (hs : 0.92766 < s₁ ∧ s₁ < 0.92770) (hx : -0.2938 < x ∧ x < -0.2929) (hy : 1.0572 < y) (hV : ∀ q ∈ V, ∃ j, j ≠ 3 ∧ p j = q)
    (a1 : p 0 1 = 0) (R : radius (p 0) (p 1) = 1) (q0 : p 3 0 = -c₁) (q1 : p 3 1 = -s₁) (z0 : p 5 0 = x) (z1 : p 5 1 = -y) (a0 : p 0 0 = -1) (cols : ∀ l, l ≠ 3 → l ≠ 5 → p l 0 = -1 ∨ 0 < p l 0) (ha : p 0 ∈ V) (h5 : p 5 ∈ V) :
    0.0117 ≤ slideStep (p 0) (p 1) (p 3) V ∧ slideStep (p 0) (p 1) (p 3) V ≤ 0.03 := by
  obtain ⟨c1, c2⟩ := hc; obtain ⟨s1, s2⟩ := hs; obtain ⟨x1, x2⟩ := hx
  have near1 : 0.1515 ≤ near (p 3) V := by
    obtain ⟨q, hq, e⟩ := lowOf_mem ⟨_, ha⟩ fun q => dist q (p 3)
    unfold near; rw [← e]
    obtain ⟨j, j3, rfl⟩ := hV q hq
    refine sixGoalEndsPairLossesHeir_dist ?_
    rw [q0, q1]
    by_cases j5 : j = 5
    · rw [j5, z0, z1]
      have h1 := pow_le_pow_left₀ (by norm_num) (show (0.0795 : ℝ) ≤ x - -c₁ by linarith) 2
      have h2 := pow_le_pow_left₀ (by norm_num) (show (0.1295 : ℝ) ≤ -(-y - -s₁) by linarith) 2
      rw [neg_sq] at h2
      norm_num at h1 h2 ⊢; linarith
    · have h0 := sq_nonneg (p j 1 - -s₁)
      rcases cols j j3 j5 with h | h
      · have h1 := pow_le_pow_left₀ (by norm_num) (show (0.6 : ℝ) ≤ -(p j 0 - -c₁) by linarith) 2
        rw [neg_sq] at h1; norm_num at h0 h1 ⊢; linarith
      · have h1 := pow_le_pow_left₀ (by norm_num) (show (0.3 : ℝ) ≤ p j 0 - -c₁ by linarith) 2
        norm_num at h0 h1 ⊢; linarith
  have hor1 : 0.0795 ≤ horiz (p 3) V := by
    obtain ⟨q, hq, e⟩ := lowOf_mem (S := V.filter fun q => q 0 ≠ p 3 0) ⟨p 0, Finset.mem_filter.2 ⟨ha, by rw [a0, q0]; intro h; linarith⟩⟩ fun q => |q 0 - p 3 0|
    unfold horiz; rw [← e]
    obtain ⟨j, j3, rfl⟩ := hV q (Finset.mem_filter.1 hq).1
    simp only
    rw [q0]
    by_cases j5 : j = 5
    · rw [j5, z0]; exact le_trans (by linarith) (le_abs_self _)
    · rcases cols j j3 j5 with h | h
      · rw [h]; exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
  have hor2 : horiz (p 3) V ≤ 0.09 := by
    refine (horiz_le h5 (by rw [z0, q0]; intro h; linarith)).trans ?_
    rw [z0, q0, abs_of_pos (by linarith)]; linarith
  unfold slideStep
  constructor
  · rw [R, a1, q1]
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul near1 (show 0.92766 ≤ 0 - -s₁ by linarith) (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  · exact (min_le_left _ _).trans (by linarith)

/-- **The robot `3` sees the robot outside the disc and slides upwards, past the height of the heir place**, for the choice `Eager`. -/
theorem sixGoalEndsPairLossesHeir_past (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (hs₁ : s₁ = Real.sin sixGoalEndsPairLossesHeirAng) (hc : col 0 ≠ col 1) (h3 : (3 : Fin 6) ∈ τ) :
    ∃ y₀ y₁, -1 < y₀ ∧ y₀ < -c ∧ y₀ ^ 2 + y₁ ^ 2 = 1 ∧ 0 < y₁ ∧ step5 sixGoalEndsPairLossesHeirEager 6 2 col τ (fun _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) 3 = !₂[y₀, -y₁] := by
  have S := sixGoalEndsPairLossesHeir_before N O
  obtain ⟨-, -, -, ⟨c1, c2⟩, ⟨s1, s2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := N
  obtain ⟨⟨x1, x2⟩, ⟨g1, g2⟩, -, -, -⟩ := O
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨z0, z1⟩⟩ := sixGoalEndsPairLossesHeir_cfg c₁ s₁ (-c₁) s₁ u v x y
  rw [sixGoalEndsPairLossesHeir_step h3]
  have circ := fun q => SixGoalEndsPairLossesHeirShape.circ (k₀ := c₁) (k₁ := s₁) (y₀ := -c₁) (y₁ := s₁) (u := u) (v := v) (x := x) (y := y) q
  have hun := fun q => sixGoalEndsPairLossesHeir_unit (k₀ := c₁) (k₁ := s₁) (y₀ := -c₁) (y₁ := s₁) (u := u) (v := v) (x := x) (y := y) q
  have all := fun j (hj : j ≠ 5) => S.all hj
  have off := S.off
  have B := S.base
  have hp := S.inj
  have low := S.between
  have s0 := S.sees (i := 3) (j := 0) (by decide) (by decide) (by decide)
  have s1' := S.sees (i := 3) (j := 1) (by decide) (by decide) (by decide)
  generalize sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y = p at *
  have cols : ∀ l, l ≠ 3 → l ≠ 5 → p l 0 = -1 ∨ 0 < p l 0 := fun l l3 l5 => by
    fin_cases l
    · exact Or.inl a0
    · right; show 0 < p 1 0; rw [b0]; norm_num
    · right; show 0 < p 2 0; rw [k0]; linarith
    · exact absurd rfl l3
    · right; show 0 < p 4 0; rw [l0]; linarith
    · exact absurd rfl l5
  have s5 : SeesOpaque p 3 5 := Distinct.sees_of fun l l3 l5 b w0 w1 r _ => by
    rw [q0, z0] at r
    have m1 := mul_pos w0 (show 0 < x - -c₁ by linarith)
    have m2 := mul_lt_mul_of_pos_right w1 (show 0 < x - -c₁ by linarith)
    rcases cols l l3 l5 with h | h <;> linarith
  have hab := B.lt
  have m2 : (0 : ℕ) < 2 := by norm_num
  have ha : p 0 ∈ (globalView col p 3).image Prod.fst := mem_vis.2 ⟨0, by decide, s0, rfl⟩
  have hb : p 1 ∈ (globalView col p 3).image Prod.fst := mem_vis.2 ⟨1, by decide, s1', rfl⟩
  have h5 : p 5 ∈ (globalView col p 3).image Prod.fst := mem_vis.2 ⟨5, by decide, s5, rfl⟩
  have hz : p 3 ∉ (globalView col p 3).image Prod.fst := own_not hp
  have lt3 : p 3 1 < p 0 1 := by rw [a1]; exact (low 3 (by decide) (by decide)).2.1
  have low5 : p 5 1 < p 0 1 := by rw [a1]; exact (low 5 (by decide) (by decide)).2.1
  obtain ⟨-, -, M, R⟩ := circ (p 0)
  obtain ⟨w, w1, w2, hw⟩ := sixGoalEndsPairLossesHeir_slide hab ha hb hz (all 3 (by decide)) lt3
  have rule : rule5By sixGoalEndsPairLossesHeirEager (p 3) (globalView col p 3) = slide5By sixGoalEndsPairLossesHeirEager (p 0) (p 1) (p 3) ((globalView col p 3).image Prod.fst) := by
    rw [(mid5_sees B (by decide) (by decide) s0 s1').1]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨B.level, hab⟩), ite_eq_right lt3.ne, ite_eq_right, ite_eq_left (all 3 (by decide))]
    · have loose : Loose (p 0) (p 1) ((globalView col p 3).image Prod.fst) (p 5) := ⟨h5, hp.ne (by decide), hp.ne (by decide), low5, off.1⟩
      unfold circleRule5By
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left]
      · refine ⟨59 / 156, ?_⟩
        show (Program.unit (p 0) (p 1) (p 3)).2 = _
        rw [hun]
        show p 3 1 = _
        rw [q1, hs₁]; unfold sixGoalEndsPairLossesHeirAng; congr 2; push_cast; ring
      · intro h
        obtain ⟨t, t1, t2⟩ := sixGoalComeBack_sameEnds m2 B.level hab h.2.2.2.1
        have who : ∀ i, (p i, t) ∈ globalView col p 3 → col i = t := fun i hi => by
          obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
          obtain ⟨f1, f2⟩ := Prod.ext_iff.1 hj
          rw [← hp f1]; exact f2
        exact hc ((who 0 t1).trans (who 1 t2).symm)
      · rintro ⟨q, ⟨hq, -, -, -, hq5⟩, -, -, e, he, ht, -⟩
        obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hq
        have j5 : j = 5 := by by_contra k; exact hq5 (all j k)
        subst j5
        rcases Finset.mem_insert.1 he with rfl | he
        · unfold turn at ht
          rw [a0, a1, z0, z1, q0, q1] at ht
          nlinarith
        · rw [Finset.mem_singleton.1 he] at ht
          unfold turn at ht
          rw [b0, b1, z0, z1, q0, q1] at ht
          nlinarith
      · rintro (h | ⟨h, -⟩)
        · exact h _ loose
        · exact off.2 (h.2 _ loose)
    · rintro (h | ⟨q, hq, h1, h3, h4⟩)
      · linarith
      · obtain ⟨j, j1, j2, rfl⟩ := mem_vis.1 hq
        have := (low j (fun k => h1 (by rw [k])) (fun k => h3 (by rw [k]))).2.1
        rw [a1] at h4; linarith
  obtain ⟨st1, st2⟩ := sixGoalEndsPairLossesHeir_long (c₁ := c₁) (s₁ := s₁) (x := x) (y := y) ⟨d1, d2⟩ ⟨e1, e2⟩ ⟨x1, x2⟩ g1 (fun q hq => (mem_vis.1 hq).imp fun j h => ⟨h.1, h.2.2⟩) a1 R q0 q1 z0 z1 a0 cols ha h5
  have aw : away (p 0) (p 1) (p 3) = -1 := ite_eq_left (by rw [M, q0]; linarith)
  rw [aw, q0] at hw
  generalize slideStep (p 0) (p 1) (p 3) ((globalView col p 3).image Prod.fst) = st at *
  have p1 : 0.01053 ≤ w * st := by
    have := mul_le_mul w1.le st1 (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  have p2 : w * st ≤ 0.03 := (mul_le_of_le_one_left (by linarith) w2.le).trans st2
  obtain ⟨X, hX⟩ : ∃ X, X = -c₁ + -1 * w * st := ⟨_, rfl⟩
  have X1 : -0.41 < X := by rw [hX]; linarith
  have X2 : X < -c := by rw [hX]; linarith
  have X3 : 0 < 1 - X ^ 2 := by
    have := mul_pos (show 0 < 1 - X by linarith) (show 0 < 1 + X by linarith)
    linear_combination this
  refine ⟨X, √(1 - X ^ 2), by linarith, X2, by rw [Real.sq_sqrt X3.le]; ring, Real.sqrt_pos.2 X3, ?_⟩
  rw [rule, hw, ← hX]
  unfold lower
  rw [M, R, a1]
  norm_num

/-- **The end goes in**: a robot is on the left heir place, it hides the robot outside the disc from the left end, and the end is active. -/
theorem sixGoalEndsPairLossesHeir_goes (S : SixGoalEndsPairLossesHeirShape (-c) s y₀ y₁ u v x y) (ec : c = Real.cos (brk 2)) (es : s = Real.sin (brk 2)) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (h13 : col 1 ≠ col 3) (h0 : (0 : Fin 6) ∈ τ) :
    -1 * step5 χ 6 2 col τ (fun _ => 1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 0 < -1 * sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y 0 0 := by
  rw [sixGoalEndsPairLossesHeir_step h0]
  obtain ⟨⟨a0, a1⟩, -, ⟨k0, k1⟩, -, -, ⟨z0, z1⟩⟩ := sixGoalEndsPairLossesHeir_cfg (-c) s y₀ y₁ u v x y
  have hid : ¬ SeesOpaque (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 5 := by
    obtain ⟨t, t0, t1, g0, g1⟩ := O.heir
    exact sixGoalEndsPairLossesHeir_hides (l := 2) (by decide) (by decide) ⟨t, t0, t1, by rw [k0, a0, z0]; exact g0, by rw [k1, a1, z1]; exact g1⟩
  have B := S.base
  have := fiveNextPair_goes (q := sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) (col := col) (a := 0) (b := 1) (j := 2) χ B.level B.left B.right B.ne (S.sees (by decide) (by decide) (by decide))
    (fun l l0 l1 sl => ⟨by rw [a1]; exact (S.between l l0 l1).2.1, S.all fun k => hid (k ▸ sl)⟩) (by decide) (S.sees (by decide) (by decide) (by decide))
    (by rw [sixGoalEndsPairLossesHeir_unit, k0, k1, ec, es]; simp [polar]) ⟨1, 3, by decide, by decide, S.sees (by decide) (by decide) (by decide), S.sees (by decide) (by decide) (by decide), h13⟩
  linarith

end Slide

/-! ## The two rounds -/

section Rounds

/-- **What `SixGoalEndsPairLossesCallLoss` asks of its SECOND loss, with `v = s` and `t = s + 1`**: in round `s` the state is tame with nobody on a heir place, the ends `a`, `b` rest and `SixGoalEndsPairLossesCallLong` holds; in the next round a robot is on a heir place,
the state is tame and `SixGoalEndsPairLossesShutCall`, and the end `e`, and not both ends, goes in. -/
def SixGoalEndsPairLossesHeirWay (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (s : ℕ) (a b : Fin 6) (o : ℝ) (e f x h : Fin 6) : Prop :=
  (SixGoalEndsPairLossesCasesTame (c s) a b ∧ SixGoalEndsPairLossesShutOne m (c s) a b) ∧ (SixGoalEndsPairLossesCasesTame (c (s + 1)) a b ∧ SixGoalEndsPairLossesShutOne m (c (s + 1)) a b) ∧
  (∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c s) a b j) ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesCallLong m col (c s) a b ∧ ¬ Departure (c s) (c (s + 1)) ∧
  FivePairRoundsHeir m o (c (s + 1)) e f h ∧ SixGoalEndsPairLossesShutCall m col (c (s + 1)) o e f x ∧ Departure (c (s + 1)) (c (s + 2)) ∧ o * c (s + 2) e 0 < o * c (s + 1) e 0 ∧ ¬ SixGoalEndsPairLossesBothIn (c (s + 1)) (c (s + 2))

/-- The robots of `A` in round `0`, the left end in round `1`, then all. -/
def sixGoalEndsPairLossesHeirSched (A : Set (Fin 6)) : RoundSchedule (Fin 6) := fun t => if t = 0 then A else if t = 1 then {0} else Set.univ

theorem sixGoalEndsPairLossesHeir_sched {A : Set (Fin 6)} (hA : A.Nonempty) : IsSSync (sixGoalEndsPairLossesHeirSched A) := by
  refine ⟨fun t => ?_, fun a t => ⟨t + 2, by omega, ?_⟩⟩
  · unfold sixGoalEndsPairLossesHeirSched
    split_ifs
    · exact hA
    · exact ⟨0, rfl⟩
    · exact ⟨0, trivial⟩
  · unfold sixGoalEndsPairLossesHeirSched
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; trivial

variable {c s c₁ s₁ u v x y y₀ y₁ : ℝ} {col : Fin 6 → Fin 2} {χ : Choice}

/-- Before the round nobody is on a heir place. -/
theorem sixGoalEndsPairLossesHeir_nobody (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (es : s = Real.sin (brk 2)) :
    ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, ¬ SixGoalEndsPairReturnsHeir 2 (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) 0 1 j := fun j hj h => by
  have S := (sixGoalEndsPairLossesHeir_before N O).off
  obtain ⟨on, hh⟩ := h
  obtain ⟨-, -, -, -, ⟨s1, s2⟩, -, ⟨e1, e2⟩, -, ⟨v1, v2⟩⟩ := N
  obtain ⟨-, -, -, R⟩ := SixGoalEndsPairLossesHeirShape.circ (k₀ := c₁) (k₁ := s₁) (y₀ := -c₁) (y₁ := s₁) (u := u) (v := v) (x := x) (y := y) 0
  obtain ⟨⟨a0, a1⟩, -, ⟨k0, k1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg c₁ s₁ (-c₁) s₁ u v x y
  rw [R, a1, ← es] at hh
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  fin_cases j
  · exact j0 rfl
  · exact j1 rfl
  · have := k1.symm.trans hh; linarith
  · have := q1.symm.trans hh; linarith
  · have := l1.symm.trans hh; linarith
  · exact S.1 on

/-- After the round only the robot `2` is on a heir place. -/
theorem sixGoalEndsPairLossesHeir_only (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (S : SixGoalEndsPairLossesHeirShape (-c) s y₀ y₁ u v x y) (hy : y₀ < 0) (es : s = Real.sin (brk 2)) :
    SixGoalEndsPairReturnsHeir 2 (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 2 ∧ ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsPairReturnsHeir 2 (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 j → j = 2 := by
  obtain ⟨-, -, -, R⟩ := SixGoalEndsPairLossesHeirShape.circ (k₀ := -c) (k₁ := s) (y₀ := y₀) (y₁ := y₁) (u := u) (v := v) (x := x) (y := y) 0
  obtain ⟨⟨a0, a1⟩, -, ⟨k0, k1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg (-c) s y₀ y₁ u v x y
  refine ⟨⟨S.all (by decide), by rw [R, a1, k1, ← es]; ring⟩, fun j hj h => ?_⟩
  obtain ⟨on, hh⟩ := h
  rw [R, a1, ← es] at hh
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  obtain ⟨h0, -, -, ⟨c1, c2⟩, ⟨s1, s2⟩, -, -, -, ⟨v1, v2⟩⟩ := N
  fin_cases j
  · exact absurd rfl j0
  · exact absurd rfl j1
  · rfl
  · exfalso
    have e : y₁ = s := by have := q1.symm.trans hh; linarith
    have f : (y₀ + c) * (y₀ - c) = 0 := by have := S.cy; rw [e] at this; linear_combination this - h0
    rcases mul_eq_zero.1 f with f | f
    · exact S.ky (by linarith)
    · linarith
  · have := l1.symm.trans hh; linarith
  · exact absurd on S.off.1

/-- **`SixGoalEndsPairLossesShutCall` after the round**, with an outermost robot `z` whose colour is not that of the right end. -/
theorem sixGoalEndsPairLossesHeir_state (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (S : SixGoalEndsPairLossesHeirShape (-c) s y₀ y₁ u v x y) (hy : y₀ < 0) (ec : c = Real.cos (brk 2)) (es : s = Real.sin (brk 2))
    (hc : col 0 ≠ col 1) {z : Fin 6} (hz : FiveAfterBothNext (-1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 z) (cz : col z ≠ col 1) :
    FivePairRoundsHeir 2 (-1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 2 ∧ SixGoalEndsPairLossesShutCall 2 col (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) (-1) 0 1 z := by
  obtain ⟨he, un⟩ := sixGoalEndsPairLossesHeir_only N S hy es
  have far := S.far; have ck := S.ck
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, -, -, ⟨z0, z1⟩⟩ := sixGoalEndsPairLossesHeir_cfg (-c) s y₀ y₁ u v x y
  have P := S.pair
  have H : FivePairRoundsHeir 2 (-1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 2 := by
    unfold FivePairRoundsHeir fiveFarWidth
    rw [a0, a1, b0, k0, k1, ← ec, ← es]
    constructor <;> ring
  refine ⟨H, P, hc, hz, cz, ⟨2, by decide, by decide, H, fun i i0 i1 h => un i (fiveQuiet_inner.2 ⟨i0, i1⟩) (sixGoalEndsPairLossesShut_heir P ?_)⟩, 2, 5, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact Or.inl h
    · right; rwa [neg_neg] at h
  · unfold fiveAfterBothIn; rw [a0, a1, b0, k0, k1]; linear_combination -ck
  · unfold fiveAfterBothIn; rw [a0, a1, b0, z0, z1]; linarith
  · obtain ⟨t, t0, t1, g0, g1⟩ := O.heir
    exact ⟨t, t0, t1, by rw [a0, k0, z0]; linear_combination g0, by rw [a1, k1, z1]; linear_combination -g1⟩

/-- **The two rounds**, from a first round that ends in the places `(-c, s)` and `(y₀, y₁)` for the robots `2` and `3`. -/
theorem sixGoalEndsPairLossesHeir_way (hχ : Chooser χ) (tw : Twice col) (hc : col 0 ≠ col 1) (h13 : col 1 ≠ col 3) (N : SixGoalEndsPairLossesHeirNum c s c₁ s₁ u v) (O : SixGoalEndsPairLossesHeirOut c s c₁ s₁ u v x y) (ec : c = Real.cos (brk 2)) (es : s = Real.sin (brk 2))
    {A : Set (Fin 6)} (hA : A.Nonempty) (hq : step5 χ 6 2 col A (fun _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) = sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y)
    (hy : y₀ ^ 2 + y₁ ^ 2 = 1) (y1 : 0 < y₁) (l : -1 < y₀) (r : y₀ ≤ -c₁) (ne : y₀ ≠ -c) {z : Fin 6} (hz : FiveAfterBothNext (-1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) 0 1 z) (cz : col z ≠ col 1) :
    ∃ σ d, Run (step5 χ) col σ d ∧ d 0 = sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y ∧ d 1 = sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y ∧ SixGoalEndsPairLossesHeirWay 2 col d 0 0 1 (-1) 0 1 z 2 := by
  have S₀ := sixGoalEndsPairLossesHeir_before N O
  have S := sixGoalEndsPairLossesHeir_after N O hy y1 l r ne
  have hy0 : y₀ < 0 := by have := N.c1.1; linarith
  have nob := sixGoalEndsPairLossesHeir_nobody N O es
  obtain ⟨he, un⟩ := sixGoalEndsPairLossesHeir_only N S hy0 es
  obtain ⟨hh, call⟩ := sixGoalEndsPairLossesHeir_state N O S hy0 ec es hc hz cz
  have run := fiveNextPair_isRun hχ tw (sixGoalEndsPairLossesHeir_sched hA) (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) S₀.inj
  have goes := sixGoalEndsPairLossesHeir_goes (χ := χ) (τ := sixGoalEndsPairLossesHeirSched A 1) S ec es O h13 (by unfold sixGoalEndsPairLossesHeirSched; rw [ite_eq_right one_ne_zero, ite_eq_left rfl]; rfl)
  have d0 : fiveNextPairRun χ col (sixGoalEndsPairLossesHeirSched A) (fun _ _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) 0 = sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y := rfl
  have d1 : fiveNextPairRun χ col (sixGoalEndsPairLossesHeirSched A) (fun _ _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) (0 + 1) = sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y := by
    rw [← hq]; unfold fiveNextPairRun; rfl
  have d2 : fiveNextPairRun χ col (sixGoalEndsPairLossesHeirSched A) (fun _ _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) (0 + 2) = step5 χ 6 2 col (sixGoalEndsPairLossesHeirSched A 1) (fun _ => 1) (sixGoalEndsPairLossesHeirCfg (-c) s y₀ y₁ u v x y) := by
    rw [← d1]; rfl
  generalize fiveNextPairRun χ col (sixGoalEndsPairLossesHeirSched A) (fun _ _ => 1) (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) = d at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨k0, k1⟩, -, ⟨l0, l1⟩, ⟨z0, z1⟩⟩ := sixGoalEndsPairLossesHeir_cfg c₁ s₁ (-c₁) s₁ u v x y
  have ea : d (0 + 1) 0 = d 0 0 := by rw [d1, d0]; rfl
  have eb : d (0 + 1) 1 = d 0 1 := by rw [d1, d0]; rfl
  have i2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
  have P₀ : Pair (-1) (d 0) 0 1 := by rw [d0]; exact S₀.pair
  have P₁ : Pair (-1) (d (0 + 1)) 0 1 := by rw [d1]; exact S.pair
  have sharp := sixGoalEndsPairLossesCall_comes hχ run P₀ ea eb i2 (by rw [d1]; exact he) (by rw [d0]; exact nob 2 i2)
  have bet : StageInside.Between (sixGoalEndsPairLossesHeirCfg c₁ s₁ (-c₁) s₁ u v x y) 2 4 5 := by
    obtain ⟨t, t0, t1, g0, g1⟩ := O.lead
    exact ⟨t, t0, t1, by rw [k0, l0, z0]; exact g0, by rw [k1, l1, z1]; exact g1⟩
  have hid := sixGoalEndsPairLossesHeir_hides (l := 4) (by decide) (by decide) bet
  have one₁ : SixGoalEndsPairLossesShutOne 2 (d (0 + 1)) 0 1 := by rw [d1]; exact fun j hj k hk gj gk => (un j hj gj).trans (un k hk gk).symm
  have lt : -1 * d (0 + 2) 0 0 < -1 * d (0 + 1) 0 0 := by rw [d2, d1]; exact goes
  refine ⟨_, d, run, d0, d1, ⟨by rw [d0]; exact S₀.tame, by rw [d0]; exact fun j hj _ _ gj _ => absurd gj (nob j hj)⟩, ⟨by rw [d1]; exact S.tame, one₁⟩, by rw [d0]; exact nob, ea, eb, ⟨⟨hc, 2, i2, ?_⟩, sharp⟩, ?_, by rw [d1]; exact hh, by rw [d1]; exact call,
    ⟨-1, 0, Or.inr rfl, P₁.he, lt⟩, lt, sixGoalEndsPairLossesShut_notBoth hχ run P₁ one₁⟩
  · have s2 := sharp 2 i2 (by rw [d0]; exact S₀.all (by decide))
    have s3 := sharp 3 i3 (by rw [d0]; exact S₀.all (by decide))
    rw [d0] at s2 s3 ⊢
    exact ⟨S₀.sees (by decide) (by decide) (by decide), S₀.sees (by decide) (by decide) (by decide), s2, fun k _ _ sk => S₀.all fun k5 => hid (k5 ▸ sk), ⟨3, i3, by decide, S₀.sees (by decide) (by decide) (by decide), s3⟩,
      4, i4, 5, i5, by decide, by decide, by decide, S₀.all (by decide), S₀.off.2, bet⟩
  · rintro ⟨o, e, rfl | rfl, O', h⟩
    · have := outer_unique O' (by simpa using P₀.hf); subst this
      rw [eb] at h; exact lt_irrefl _ h
    · have := outer_unique O' P₀.he; subst this
      rw [ea] at h; exact lt_irrefl _ h

/-- **`SixGoalEndsPairLossesShutCall` comes in a run with an outermost robot that is NOT the heir and is above it**: gap (a) of #8133 is real. -/
theorem sixGoalEndsPairLossesHeir_call : ∃ χ, Chooser χ ∧ ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (d : ℕ → Config 6), Run (step5 χ) col σ d ∧ SixGoalEndsPairLossesHeirWay 2 col d 0 0 1 (-1) 0 1 3 2 ∧
    col 2 = col 1 ∧ d 1 2 1 < d 1 3 1 ∧ d 1 3 0 < d 1 2 0 ∧ d 0 2 0 = -d 0 3 0 ∧ d 0 2 1 = d 0 3 1 := by
  have N := sixGoalEndsPairLossesHeir_num
  obtain ⟨x, y, O⟩ := sixGoalEndsPairLossesHeir_out N
  have hc : (![0, 1, 1, 0, 1, 0] : Fin 6 → Fin 2) 0 ≠ (![0, 1, 1, 0, 1, 0] : Fin 6 → Fin 2) 1 := by decide
  have two := sixGoalEndsPairLossesHeir_told (χ := sixGoalEndsPairLossesHeirEager) (col := ![0, 1, 1, 0, 1, 0]) (τ := {2, 3}) N O rfl rfl hc (Or.inl rfl)
  obtain ⟨y₀, y₁, l, r, hy, y1, three⟩ := sixGoalEndsPairLossesHeir_past (col := ![0, 1, 1, 0, 1, 0]) (τ := {2, 3}) N O rfl hc (Or.inr rfl)
  have hx := O.x0
  have N' := N
  obtain ⟨h0, -, -, ⟨c1, c2⟩, ⟨s1, s2⟩, ⟨d1, d2⟩, -, ⟨u1, u2⟩, -⟩ := N'
  obtain ⟨σ, d, run, e0, e1, way⟩ := sixGoalEndsPairLossesHeir_way (z := 3) (y₀ := y₀) (y₁ := y₁) (A := {2, 3}) sixGoalEndsPairLossesHeir_chooser (col := ![0, 1, 1, 0, 1, 0]) (by unfold Twice; decide) hc (by decide) N O rfl rfl ⟨2, Or.inl rfl⟩
    (by
      funext i
      fin_cases i
      · exact ite_eq_right (by simp)
      · exact ite_eq_right (by simp)
      · exact two.trans (by simp [sixGoalEndsPairLossesHeirCfg])
      · exact three
      · exact ite_eq_right (by simp)
      · exact ite_eq_right (by simp)) hy y1 l (by linarith) r.ne
    ⟨by decide, by decide, fun j j0 j1 => by
      obtain ⟨-, -, ⟨k0, -⟩, ⟨q0, -⟩, ⟨l0, -⟩, ⟨z0, -⟩⟩ := sixGoalEndsPairLossesHeir_cfg (-Real.cos (brk 2)) (Real.sin (brk 2)) y₀ y₁ (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y
      rw [q0]
      fin_cases j
      · exact absurd rfl j0
      · exact absurd rfl j1
      · refine (congrArg (-1 * ·) k0).le.trans ?_; simp only; linarith
      · exact (congrArg (-1 * ·) q0).le
      · refine (congrArg (-1 * ·) l0).le.trans ?_; simp only; linarith
      · refine (congrArg (-1 * ·) z0).le.trans ?_; simp only; linarith⟩ (by decide)
  refine ⟨_, sixGoalEndsPairLossesHeir_chooser, _, σ, d, run, way, by decide, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    obtain ⟨-, -, ⟨-, k1⟩, ⟨-, q1⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg (-Real.cos (brk 2)) (Real.sin (brk 2)) y₀ y₁ (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y
    rw [k1, q1]
    nlinarith
  · rw [e1]
    obtain ⟨-, -, ⟨k0, -⟩, ⟨q0, -⟩, -⟩ := sixGoalEndsPairLossesHeir_cfg (-Real.cos (brk 2)) (Real.sin (brk 2)) y₀ y₁ (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y
    rw [k0, q0]; exact r
  · rw [e0]; simp [sixGoalEndsPairLossesHeirCfg]
  · rw [e0]; simp [sixGoalEndsPairLossesHeirCfg]

/-- **For EVERY choice the state comes in a run**, with the heir as the outermost robot; its colour is not that of the end on the other side, so in round `0` it is not on the place of its colour. -/
theorem sixGoalEndsPairLossesHeir_wrong (hχ : Chooser χ) : ∃ (col : Fin 6 → Fin 2) (σ : RoundSchedule (Fin 6)) (d : ℕ → Config 6), Run (step5 χ) col σ d ∧ SixGoalEndsPairLossesHeirWay 2 col d 0 0 1 (-1) 0 1 2 2 := by
  have N := sixGoalEndsPairLossesHeir_num
  obtain ⟨x, y, O⟩ := sixGoalEndsPairLossesHeir_out N
  have hc : (![0, 1, 0, 0, 1, 1] : Fin 6 → Fin 2) 0 ≠ (![0, 1, 0, 0, 1, 1] : Fin 6 → Fin 2) 1 := by decide
  have two := sixGoalEndsPairLossesHeir_told (χ := χ) (col := ![0, 1, 0, 0, 1, 1]) (τ := {2}) N O rfl rfl hc rfl
  have hx := O.x0
  have N' := N
  obtain ⟨h0, h1, -, ⟨c1, c2⟩, ⟨s1, s2⟩, ⟨d1, d2⟩, ⟨g1, g2⟩, ⟨u1, u2⟩, -⟩ := N'
  obtain ⟨σ, d, run, -, -, way⟩ := sixGoalEndsPairLossesHeir_way (z := 2) (y₀ := -Real.cos sixGoalEndsPairLossesHeirAng) (y₁ := Real.sin sixGoalEndsPairLossesHeirAng) (A := {2}) hχ (col := ![0, 1, 0, 0, 1, 1]) (by unfold Twice; decide) hc (by decide) N O rfl rfl ⟨2, rfl⟩
    (by
      funext i
      fin_cases i
      · exact ite_eq_right (by simp)
      · exact ite_eq_right (by simp)
      · exact two.trans (by simp [sixGoalEndsPairLossesHeirCfg])
      · exact ite_eq_right (by simp)
      · exact ite_eq_right (by simp)
      · exact ite_eq_right (by simp)) (by rw [neg_sq]; exact h1) (by linarith) (by linarith) le_rfl (by intro h; linarith)
    ⟨by decide, by decide, fun j j0 j1 => by
      obtain ⟨-, -, ⟨k0, -⟩, ⟨q0, -⟩, ⟨l0, -⟩, ⟨z0, -⟩⟩ := sixGoalEndsPairLossesHeir_cfg (-Real.cos (brk 2)) (Real.sin (brk 2)) (-Real.cos sixGoalEndsPairLossesHeirAng) (Real.sin sixGoalEndsPairLossesHeirAng) (Real.cos sixGoalEndsPairLossesHeirLow) (Real.sin sixGoalEndsPairLossesHeirLow) x y
      rw [k0]
      fin_cases j
      · exact absurd rfl j0
      · exact absurd rfl j1
      · exact (congrArg (-1 * ·) k0).le
      · refine (congrArg (-1 * ·) q0).le.trans ?_; simp only; linarith
      · refine (congrArg (-1 * ·) l0).le.trans ?_; simp only; linarith
      · refine (congrArg (-1 * ·) z0).le.trans ?_; simp only; linarith⟩ (by decide)
  exact ⟨_, σ, d, run, way⟩

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesHeir
