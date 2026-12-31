module

public import MobilityMatters.Survey.Separation.Opaque.FourLevel
public import MobilityMatters.Survey.Separation.Opaque.FourStates

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the revised program, fifth revision (the ends go up)

Hub task #7046, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the journal version was not
read).  **The rule of this file, `rule5By`, is ours.  It is not the algorithm as printed, and the printed program is not proved
here or elsewhere in the library.**  The fourth revision (`Opaque/RevisedFour.lean`) stays as it is; it cannot be finished with
what is known of its free choice (`FourLevel.exists_chooser_not_lemma1R`, #7040).  Here the free choice `χ` is a parameter
(`FourLevel.Choice`), and all statements are for every `Chooser χ` or for every `χ`.  **Still not proved: `Lifts5`, `FromWidenings5` and Theorem 1.  `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  `FromLifts5` is not needed any more:
`FiveShallow.theorem1_of_rest5` (`FiveShallow.lean`, #7115) gives Theorem 1 from `Rest5`, which is `Remaining5`
without `fromLifts`.  Six of the ten items of the old list are proved: `Distinct5`, `Fresh5`, the three parts of
Lemma 5 and `Waiting5`, in the `Five*.lean` files named in the table below.  No survey row is booked.**

| source | Lean name | status |
|---|---|---|
| the rule, our own | `endRule5`, `circleRule5By`, `looseRule5By`, `midRule5By`, `rule5By` | DEFINED |
| the program and its step | `revisedFive`, `program5`, `step5` | DEFINED |
| a choice with all properties used exists | `FourLevel.chooser_chooseTwo` | PROVED there |
| p. 3, no common unit or origin | `rule5_tr`, `revisedFive_equivariant` | PROVED for every choice, hypothesis: the unit is positive |
| the look at the model: a run of the engine is a run of `step5 χ` | `run_eq_step5` | PROVED for every choice, hypothesis: the run is admitted |
| a good place exists for each short move | `sink_good5`, `down_good5`, `slide5_good5` | PROVED, hypotheses: `Chooser χ`; another column in sight; for `down` inside the disc and not on the circle, for `slide` on it |
| the moves down go down, the shift goes up | `sink_low`, `down_low`, `slide5_up` | PROVED, the same hypotheses |
| the kinds of moves of a robot between the ends in sight | `midRule5_good` | PROVED, hypotheses: `Chooser χ`, the ends are in sight and in two columns |
| a short move does not end at a rational point over two level robots, hidden or not | `good5_avoids` | PROVED, hypotheses: distinct robots, `Good5`; their level is not that of the robot, or it goes up |
| no shift meets a long move | `slide5_avoids` | PROVED, hypotheses: distinct robots, `Chooser χ`, on the semicircle over ends in sight |
| on full semicircles the step is that of the third revision | `onCircle_step5` | PROVED for every choice |
| repair G6, one colour stops on the semicircle | `oneColour_step5` | PROVED for every choice |
| in the end phase the step is that of the third revision | `phase_step5` | PROVED, hypotheses: `Fix`, `Phase`, signs `1` or `-1` |
| Lemma 6, p. 22, `n` epochs | `lemma6R_step5` | PROVED for every choice: `Lemma6R (step5 χ) 1` |
| the assembly | `stageProps_of_remaining5`, `theorem1_of_remaining5`, `row_of_remaining5` | PROVED (the implications only), hypothesis: `Remaining5 c`; its field `Widenings5 c` is false for every `c` (#7859), so the hypothesis never holds and these say nothing |
| the assembly without `FromLifts5` | `FiveShallow.theorem1_of_rest5`, `FiveShallow.row_of_rest5` | PROVED (the implications only), hypothesis: `FiveShallow.Rest5 c`, that is `Remaining5 c` without `fromLifts`; the same field `Widenings5 c` is false for every `c` (#7859), so the hypothesis never holds and these say nothing |
| "without collision", p. 23, at the ends of the moves | `Distinct5` | PROVED: `FiveDistinct.distinct5` (`FiveDistinct.lean`), for every `Chooser χ`, with the hypotheses inside `KeepsDistinct` |
| before the ends are level an end moves in at most `c n` epochs | `Lifts5 c` | STATED ONLY; **no proof idea is known** |
| Lemma 1, p. 16, from this bound | `FromLifts5 d` | NOT NEEDED for the assembly (see `FiveShallow.theorem1_of_rest5` above); partial result in `FiveLevel.lean`: `fromLifts5_of_shallow` (PROVED, CONDITIONAL: `Shallow5`, gives `FromLifts5 1`) and `fromLifts5_of_flagKept` (PROVED, CONDITIONAL: `FlagKept5`) |
| from level ends to the goal of Lemma 3 (pp. 18-19, for our `step5`), an end moves in at most `c n` epochs | `Widenings5 c` | FALSE for every `c` (`SixGoalEndsThree.sixGoalEndsThree_widenings` gives `∀ k, ¬ Widenings5 k`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| Lemmas 2 and 3, pp. 18-19, from this bound | `FromWidenings5 d` | STATED ONLY |
| after an end left, the first semicircle is a clean one | `Fresh5` | PROVED: `FiveFresh.fresh5` (`FiveFresh.lean`), for every `Chooser χ`, with the hypotheses inside `Fresh3` (a run, two colours, a semicircle with a robot on a heir place at `t`, left at `t + 1`, and `u` the first later round on a semicircle or in the end phase); a safety statement |
| Lemma 5, p. 21, in three parts (`FourStates.lemma5R_of_stages`) | `LedEnds5 c`, `StaleEnds5 c`, `UnledDrops5 c` | PROVED: `FiveLemma5.ledEnds5` (`FiveLemma5.lean`): `LedEnds5 90`; `FiveStale.staleEnds5` (`FiveStale.lean`): `StaleEnds5 5`; `FiveUnled.unledDrops5` (`FiveUnled.lean`): `UnledDrops5 20` |
| no deadlock in any state | `Waiting5` | PROVED: `FiveWaiting.waiting5` (`FiveWaiting.lean`), for every `Chooser χ`, with the hypotheses inside `Waiting` (every colour on two robots, distinct robots, the state is not `Done`); not used by the assembly |
| Lemma 4, p. 20, and repair G9 | `RevisedFour.lemma4R_circle`, `returnG9R_circle` with `onCircle_step5` | PROVED (CONDITIONAL: `Lemma1R`, `Lemma3R`, `Fresh3` for `step5 χ`) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The change

The stages 1 and 2 are turned upside down.
* **The ends go up**, to the highest level in sight and far outwards (`farL`, `farR`).  An end that is alone in its column,
  with nobody higher in sight, stays.  If the other end in sight is on its level and some robot below is outside the disc, it
  goes further out (`Wide5`).  Or it goes inside as before (`endDest3`).
* **All others hang below and go down onto the semicircle in one move** (`downBy`).  From an occupied column, from a level with
  robots on both sides, or from the level of the ends, a robot first makes a short move down (`sinkBy`).  A robot
  above the ends, outside the disc, or below somebody who is not lower than the ends, waits.  Nobody goes over the diameter.
* **The stages 3 to 5** are those of the fourth revision: `act3`, the wait `Hold4`, the shift away from a rational place or from the
  line to an end.  `Blocks5` counts every outside robot, not only a highest one.
* `Good5` asks for `Free` only for pairs of ends on another level than that of the robot, since a flanked robot goes down.

**Where the choice is a parameter.**  `χ` chooses in `sinkBy`, `downBy`, `slide5By`.  The two moves with a free place inside `act3`
(`.project` and the dive) keep the choice of the library, as in `rule3`, word by word.  This differs from the contract, which had `χ` there
too.  With another choice there, or with `Good5` in the shift, a step on a full semicircle need not be a step of
`revStep3`, so `onCircle_step5` and `lemma6R_step5` could not be had from the accepted files.  A proof for Lemma 5 may
use of this choice only `chooseTwo_unit` and `chooseTwo_spec`.

## What the five points of the task become

1. **Moves go inwards** (`inward`), whatever the sign of the frame is, except in the middle column.  An end leaves its column
   outwards, so the tie of #7040 cannot come back (by hand).
2. **The choice** is a parameter; the constants in the open statements come before it.
3. **#7039** (a landing below both ends).  The view shows neither a hidden end nor where an end goes next, so neither variant asked
   for can be written as a rule.  It is not needed: BY HAND, after an end left a semicircle every other robot sees the
   highest one, so nobody but ends moves until the ends are level.
4. **Unique ends on two levels.**  BY HAND: if somebody is higher than the left end `a`, then `a` sees somebody higher, and the
   leftmost robot above `a` is in sight.  So `a` passes it in its next move, and it stops only at the top.  Moves down do not
   bring a robot above `a`.  So only a robot on a semicircle over a false pair, from which `a` is hidden, can come from below
   `a` to above it.  Without such moves both ends are at the top after `n + 1` epochs.  With them a linear bound is open: `Lifts5`.
5. **Faults of #7038 and #7041.**  `act3` is unchanged, so the gaps of #7038 remain work in the three parts of Lemma 5.  An end may
   still leave while a robot inside is hidden from it (#7041); the new end goes up, and this is counted in `Widenings5`.

BY HAND: the highest robot inside the disc sees both ends, since a chord from an end to a point inside the disc has no inner point
on the semicircle.  So it goes down.  A false pair needs two robots inside that hide the two ends.

## What carries over from the accepted files

* **Word by word**: all lemmas for `OnCircle3` rules (`RevisedFour`), so stage 3 and the return G9; `FourStates`; `ThreeInside` by
  `phase_step5`; the reading lemmas of `ThreeWaiting`; `ThreeDistinct.go_spec`, `behind`, `leave_kind`, and the lemmas on dives.
* **As statements, with a new short proof**: `OneColour`, `Lemma6R` with the constant `1`.
* **Not**: `KeepsDistinct` (`Distinct5` is a task of its own); the lemmas for `ThreeLevel.RiseRule`, which stay true but do
  not apply, since the ends go up; what names rule 4 (`waiting_revStep4`, `short_round`, `wrong_dive_ends`).

## Tests (scratch programs; no proof, and **not exact arithmetic**)

`rule5` in Python with 1500 bits; two places count as one if they agree to 250 digits; `Free5` is replaced there by a finite list
of rational points.  In `ownscratch/lane2/t7046` and `ownscratch/lane3/t7046`; the counts are in the notes of #7046.
* 19473 whole runs, 2 to 12 robots: all end separated, no collision, no failure of a stage statement.  Whole merged graphs for
  Lemma 5, 5 to 8 robots: no livelock.  The runs of #7000 and #7040 are found again on the old rules by the same searches;
  that of #7039 only if the order of its robots is given.
* **Against the two bounds, an adversary that remembers the past**: it keeps an archive of states with their schedules, goes on from
  those with the largest counts, and repeats the pattern of moves that led to the last counted epoch.  One series of 330 seconds
  for each number of robots and each bound.  Largest number of epochs in which an end moved:

  | robots | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|---|---|
  | before the ends are level (`Lifts5`) | 3 | 4 | 4 | 3 | 3 | 3 | 3 |
  | from level ends to the semicircle (`Widenings5`) | 2 | 2 | 2 | 2 | 2 | 2 | 2 |

  No growth shows.  For more robots there are fewer runs (4247 for ten robots in the second row).
* **The meetings of a shift with a long move.**  The tester had reported five.  It had printed the starts of four; these were
  rebuilt, with the same moves, and met again.  In each the meeting place is on the semicircle over the two true ends, both in sight of
  the shifting robot, at an exact fraction of `π` (`74/177`, `97/156`, `89/213`, `124/213`).  So `Good5` forbids it, and the
  tester's list missed it.  The start of the fifth was not recorded and could not be found again.  A sixth, from a new series, is
  of the same kind (`333/760`).  `slide5_avoids` proves that no such meeting is possible for `rule5By`, so it covers the fifth.

## What remains to be proved

Six of the ten items are proved (the theorem and file for each are in the status table above); two are open, one is
false, and one is not needed any more.  The assembly `theorem1_of_remaining5` uses `Remaining5`, all but the last of these (it does not use
`Waiting5`); `FiveShallow.theorem1_of_rest5` needs only `Rest5`, which is `Remaining5` without `fromLifts`.
1. `Distinct5` — PROVED: `FiveDistinct.distinct5` (`Opaque/FiveDistinct.lean`).
2. `Lifts5` — OPEN, in `Opaque/FiveLifts.lean`.  No proof idea is known.
3. `FromLifts5` — NOT NEEDED: `FiveShallow.theorem1_of_rest5` gives Theorem 1 from `Rest5`, which is `Remaining5`
   without `fromLifts`.  Partial results remain in `FiveLevel.lean` (`fromLifts5_of_shallow`, `fromLifts5_of_flagKept`).
4. `Widenings5` — FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  In `Opaque/FiveWidenings.lean`.
5. `FromWidenings5` — OPEN, stated below in this file; `Opaque/FiveInside.lean` does not treat it.
6. `Fresh5` — PROVED: `FiveFresh.fresh5` (`Opaque/FiveFresh.lean`).
7. `LedEnds5` — PROVED: `FiveLemma5.ledEnds5` (`Opaque/FiveLemma5.lean`), constant `90`.
8. `StaleEnds5` — PROVED: `FiveStale.staleEnds5` (`Opaque/FiveStale.lean`), constant `5`.
9. `UnledDrops5` — PROVED: `FiveUnled.unledDrops5` (`Opaque/FiveUnled.lean`), constant `20`.
10. `Waiting5` — PROVED: `FiveWaiting.waiting5` (`Opaque/FiveWaiting.lean`).

Item 4 is false, so `Remaining5 c` and `FiveShallow.Rest5 c` are false for every `c`, and neither assembly can give Theorem 1 for this revision.  This does not refute Theorem 1 for `step5`
with one fixed choice: the run of #7859 is for one constructed `χ`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.RevisedFive

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl Diam unitOf mem_pos allOthers leftEnd_eq rightEnd_eq)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl pl_world frame apart_iff world_k two_card waiting_revStep3)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (Fresh3)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (Hold4 OnCircle3 seenBy_all lemma4R_circle returnG9R_circle)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser chooser_chooseTwo)
open MobilityMatters.Survey.Separation.Opaque.FourStates (LedEnds StaleEnds UnledDrops lemma5R_of_stages)

noncomputable section

open Classical

/-! ## The new places -/

section Moves

/-- `RevisedTwo.Free` for the pairs of hidden ends on a level other than that of `z`: `p` is no rational point of a
semicircle whose two ends are robots in sight, or behind robots in sight, on one level that is not the level of `z`. -/
def Free5 (S : Finset P) (z p : P) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ c d : ℝ, 1 ≤ c → 1 ≤ d → out z v c 1 = out z w d 1 → out z v c 1 ≠ z 1 →
    out z v c 0 < out z w d 0 → ¬ RatPt (out z v c) (out z w d) p

/-- **A good destination of a short move**, fifth revision: `Free5`, on the level of no robot in sight, and on no line
through two of them. -/
def Good5 (S : Finset P) (z p : P) : Prop :=
  Free5 S z p ∧ (∀ q ∈ S, q 1 ≠ p 1) ∧ ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → turn q q' p ≠ 0

theorem good5_of_good {S : Finset P} {z p : P} (h : Good S z p) : Good5 S z p :=
  ⟨fun v hv w hw c d hc hd h1 _ h2 => h.1 v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw) c d hc hd h1 h2,
    h.2⟩

/-- The direction towards the middle column of the ends in sight; `1` in the middle.  It does not depend on the sign of
the frame, except in the middle. -/
def inward (a b z : P) : ℝ := if midX a b < z 0 then -1 else 1

/-- The distance from `z` to the circle over `a b`, for `z` inside. -/
def gap (a b z : P) : ℝ := radius a b - √((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2)

variable (χ : Choice)

/-- The place of the family `f` that the choice `χ` takes among the good ones. -/
def aim5 (S : Finset P) (z : P) (f : ℝ × ℝ → P) : P := f (χ fun w => Good5 S z (f w))

/-- **A short move down**: inwards by less than a third of the way to the next column, and down by less than a third of
this way and of the distance to the nearest robot. -/
def sinkBy (a b z : P) (S : Finset P) : P :=
  aim5 χ S z fun w => !₂[z 0 + w.1 * (inward a b z * (horiz z S / 3)), z 1 - w.2 * (min (near z S) (horiz z S) / 3)]

/-- **Down onto the semicircle** over `a b`, from inside, into a new column further inwards. -/
def downBy (a b z : P) (S : Finset P) : P :=
  aim5 χ S z fun w => lower a b (z 0 + w.1 * (inward a b z * min (horiz z S / 3) (gap a b z)))

/-- `RevisedThree.slide` with `Good5` and the choice `χ`. -/
def slide5By (a b z : P) (S : Finset P) : P :=
  aim5 χ S z fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)

/-- Width and height of a set of places together. -/
def span (A : Finset P) : ℝ :=
  (highOf A (fun q => q 0) - lowOf A fun q => q 0) + (highOf A (fun q => q 1) - lowOf A fun q => q 1)

/-- **The place of the left end**: on the highest level of `A`, to the left of all of `A`, by its number of robots times
its width and height. -/
def farL (A : Finset P) : P := !₂[lowOf A (fun q => q 0) - A.card * span A, highOf A fun q => q 1]
/-- The place of the right end. -/
def farR (A : Finset P) : P := !₂[highOf A (fun q => q 0) + A.card * span A, highOf A fun q => q 1]

end Moves

/-! ## The rule -/

section Rule

variable {m : ℕ}

/-- The ends are level, and a robot in sight is lower and outside the disc over them.  Then they go further out. -/
def Wide5 (a b : P) (S : Finset P) : Prop := a 1 = b 1 ∧ ∃ q ∈ S, q 1 < a 1 ∧ ¬ InDisc a b q

/-- **The rule of a terminal robot.**  Alone in its column and with nobody higher in sight: it goes further out
(`Wide5`), or goes inside as in the third revision (`endDest3`), or stays.  Otherwise it goes up to the highest level in
sight, far outwards. -/
def endRule5 (z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∀ q ∈ S, q 1 ≤ z 1 then
    if LeftTerm z S then
      if Wide5 z (rightEnd S) S then farL (insert z S) else endDest3 z (rightEnd S) z V S (-1)
    else if Wide5 (leftEnd S) z S then farR (insert z S) else endDest3 (leftEnd S) z z V S 1
  else if LeftTerm z S then farL (insert z S) else farR (insert z S)

/-- `z` hides an outside robot from an end.  As `RevisedTwo.Blocks`, but for every outside robot, not only for a highest
one. -/
def Blocks5 (a b z : P) (S : Finset P) : Prop :=
  ∃ u, Loose a b S u ∧ ¬ InDisc a b u ∧ u 1 < z 1 ∧
    ∃ e ∈ ({a, b} : Finset P), turn e u z = 0 ∧ min (e 0) (u 0) ≤ z 0 ∧ z 0 ≤ max (e 0) (u 0)

variable (χ : Choice)

/-- **On the semicircle**: the stages 3 to 5 in a complete or a legal view, word by word as in `circleRule3`, with the moves
of `perform3`.  Otherwise a small shift, if the robot hides an outside robot; the wait of the fourth revision (`Hold4`); a
small shift from a rational place; or wait. -/
def circleRule5By (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q, ¬ Loose a b S q) ∨ (Clean a b S ∧ LegalAt a b z V) then
    perform3 (viewAt a b z V) a b z S (act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)))
  else if Blocks5 a b z S then slide5By χ a b z S
  else if Hold4 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) then z
  else if RatAngle (viewAt a b z V) then slide5By χ a b z S
  else z

/-- **Below the level of the ends, not on the semicircle**: outside the disc wait for the ends; stay in a legal view;
leave an occupied column or a level with robots on both sides downwards; else go down onto the semicircle. -/
def looseRule5By (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if ¬ InDisc a b z then z
  else if Clean a b S ∧ 1 < (viewAt a b z V).k ∧ LegalAt a b z V then z
  else if (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z then sinkBy χ a b z S
  else downBy χ a b z S

/-- **The rule of a robot between the two ends in sight.** -/
def midRule5By (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if ¬ (a 1 = b 1 ∧ a 0 < b 0) then
    if (z 1 = a 1 ∨ z 1 = b 1) ∧ ∀ q ∈ S, q 1 ≤ z 1 then sinkBy χ a b z S else z
  else if z 1 = a 1 then sinkBy χ a b z S
  else if a 1 < z 1 ∨ ∃ q, Above a b S q then z
  else if OnCirc a b z then circleRule5By χ a b z V S
  else looseRule5By χ a b z V S

/-- **The rule of the fifth revision**, for the choice `χ`, on the robot's own position `z` and the coloured positions
`V` in sight. -/
def rule5By (z : P) (V : Finset (P × Fin m)) : P :=
  if LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst) then endRule5 z V (V.image Prod.fst)
  else midRule5By χ (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V (V.image Prod.fst)

/-- A robot that sees nobody stays. -/
theorem rule5_empty (z : P) : rule5By χ z (∅ : Finset (P × Fin m)) = z := by
  have h : LeftTerm z ∅ := fun q hq => by simp at hq
  unfold rule5By
  rw [Finset.image_empty, ite_eq_left (Or.inl h)]
  unfold endRule5
  rw [ite_eq_left ⟨fun q hq => by simp at hq, fun q hq => by simp at hq⟩, ite_eq_left h,
    ite_eq_right fun h => by obtain ⟨-, q, hq, -⟩ := h; simp at hq]
  unfold endDest3
  refine ite_eq_right fun h => ?_
  have := h.2.2.1
  simp [View.k, viewAt] at this

end Rule

/-! ## Equivariance -/

section Equivariance

variable {l : ℝ} (hl : 0 < l) (t : P) (χ : Choice)

include hl

theorem good5_tr (S : Finset P) (z p : P) :
    Good5 (S.image (tr l t)) (tr l t z) (tr l t p) ↔ Good5 S z p := by
  have h2 : l ^ 2 ≠ 0 := by positivity
  unfold Good5 Free5
  simp only [Finset.forall_mem_image, out_tr, tr_one, tr_zero, aff_eq hl, aff_lt hl, ratPt_tr hl,
    turn_tr, ne_eq, (tr_injective hl t).eq_iff, mul_eq_zero, h2, false_or]

theorem aim5_tr (S : Finset P) (z : P) {f g : ℝ × ℝ → P} (h : ∀ w, g w = tr l t (f w)) :
    aim5 χ (S.image (tr l t)) (tr l t z) g = tr l t (aim5 χ S z f) := by
  have e : (fun w => Good5 (S.image (tr l t)) (tr l t z) (g w)) = fun w => Good5 S z (f w) := by
    funext w; rw [h w]; exact propext (good5_tr hl t S z _)
  unfold aim5
  rw [e, h]

variable (z a b : P) (S : Finset P)

theorem inward_tr : inward (tr l t a) (tr l t b) (tr l t z) = inward a b z := by
  unfold inward; simp only [midX_tr, tr_zero, aff_lt hl]

theorem gap_tr : gap (tr l t a) (tr l t b) (tr l t z) = l * gap a b z := by
  unfold gap
  rw [sqDist_tr, radius_tr hl, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]; ring

theorem sinkBy_tr : sinkBy χ (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) = tr l t (sinkBy χ a b z S) := by
  unfold sinkBy
  refine aim5_tr hl t χ S z fun w => ?_
  rw [inward_tr hl, horiz_tr hl, near_tr hl, ← mul_min_of_nonneg _ _ hl.le]
  refine P_ext ?_ ?_
  · simp; ring
  · simp; ring

theorem downBy_tr : downBy χ (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) = tr l t (downBy χ a b z S) := by
  unfold downBy
  refine aim5_tr hl t χ S z fun w => ?_
  rw [inward_tr hl, horiz_tr hl, gap_tr hl, mul_div_assoc, ← mul_min_of_nonneg _ _ hl.le, tr_zero, ← lower_tr hl]
  congr 1; ring

theorem slide5By_tr : slide5By χ (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    tr l t (slide5By χ a b z S) := by
  unfold slide5By
  refine aim5_tr hl t χ S z fun w => ?_
  rw [away_tr hl, slideStep_tr hl, tr_zero, ← lower_tr hl]
  congr 1; ring

theorem highY_tr (hS : S.Nonempty) :
    highOf (S.image (tr l t)) (fun q => q 1) = l * highOf S (fun q => q 1) + t 1 := by
  rw [highOf_image]; exact highOf_affine hl hS fun q _ => tr_one _ _ _

theorem span_tr (hS : S.Nonempty) : span (S.image (tr l t)) = l * span S := by
  have h := bottom_tr hl t S hS
  unfold bottom at h
  unfold span
  rw [highX_tr hl t S hS, lowX_tr hl t S hS, highY_tr hl t S hS, h]; ring

theorem farL_tr (hS : S.Nonempty) : farL (S.image (tr l t)) = tr l t (farL S) := by
  unfold farL
  rw [span_tr hl t S hS, lowX_tr hl t S hS, highY_tr hl t S hS, Finset.card_image_of_injective _ (tr_injective hl t)]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem farR_tr (hS : S.Nonempty) : farR (S.image (tr l t)) = tr l t (farR S) := by
  unfold farR
  rw [span_tr hl t S hS, highX_tr hl t S hS, highY_tr hl t S hS, Finset.card_image_of_injective _ (tr_injective hl t)]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem wide5_tr : Wide5 (tr l t a) (tr l t b) (S.image (tr l t)) ↔ Wide5 a b S := by
  unfold Wide5
  simp only [Finset.exists_mem_image, inDisc_tr hl, tr_one, aff_eq hl, aff_lt hl]

theorem blocks5_tr : Blocks5 (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) ↔ Blocks5 a b z S := by
  have h2 : l ^ 2 ≠ 0 := by positivity
  have hi : ({tr l t a, tr l t b} : Finset P) = ({a, b} : Finset P).image (tr l t) := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hmin : ∀ x y : ℝ, min (l * x + t 0) (l * y + t 0) = l * min x y + t 0 := fun x y => by
    rw [min_add_add_right, mul_min_of_nonneg _ _ hl.le]
  have hmax : ∀ x y : ℝ, max (l * x + t 0) (l * y + t 0) = l * max x y + t 0 := fun x y => by
    rw [max_add_add_right, mul_max_of_nonneg _ _ hl.le]
  unfold Blocks5
  rw [exists_loose hl]
  simp only [inDisc_tr hl, hi, Finset.exists_mem_image, turn_tr, tr_zero, tr_one,
    hmin, hmax, aff_le hl, aff_lt hl, mul_eq_zero, h2, false_or]

variable {m : ℕ} (V : Finset (P × Fin m))

theorem endRule5_tr (hS : S.Nonempty) :
    endRule5 (tr l t z) (V.image (trc l t)) (S.image (tr l t)) = tr l t (endRule5 z V S) := by
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by
    rw [Finset.image_insert]
  have hI : (insert z S).Nonempty := Finset.insert_nonempty _ _
  unfold endRule5
  simp only [hi, leftEnd_tr hl t S hS, rightEnd_tr hl t S hS, endDest3_tr hl, leftTerm_tr hl,
    wide5_tr hl, farL_tr hl t _ hI, farR_tr hl t _ hI, Finset.forall_mem_image,
    tr_zero, tr_one, ne_eq, aff_eq hl, aff_le hl]
  split_ifs <;> rfl

theorem circleRule5By_tr :
    circleRule5By χ (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (circleRule5By χ a b z V S) := by
  unfold circleRule5By LegalAt
  simp only [no_loose hl, clean_tr hl, blocks5_tr hl, viewAt_tr hl, perform3_tr hl, slide5By_tr hl]
  split_ifs <;> rfl

theorem looseRule5By_tr :
    looseRule5By χ (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (looseRule5By χ a b z V S) := by
  unfold looseRule5By LegalAt
  simp only [clean_tr hl, inDisc_tr hl, viewAt_tr hl, sinkBy_tr hl, downBy_tr hl, flanked_tr hl,
    Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl]
  split_ifs <;> rfl

theorem some_above : (∃ q, Above (tr l t a) (tr l t b) (S.image (tr l t)) q) ↔ ∃ q, Above a b S q := by
  simpa only [and_true] using exists_above hl t a b S fun _ => True

/-- **Equivariance of the rule** under a change of the unit of length and of the origin (p. 3), for every choice. -/
theorem rule5_tr : rule5By χ (tr l t z) (V.image (trc l t)) = tr l t (rule5By χ z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [Finset.image_empty, rule5_empty, rule5_empty]
  have hne := hV.image (Prod.fst : P × Fin m → P)
  unfold rule5By midRule5By
  simp only [hS, leftTerm_tr hl, rightTerm_tr hl, leftEnd_tr hl t _ hne, rightEnd_tr hl t _ hne,
    endRule5_tr hl t z _ V hne, sinkBy_tr hl, circleRule5By_tr hl, looseRule5By_tr hl, some_above hl,
    onCirc_tr hl, Finset.forall_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl, aff_le hl]
  split_ifs <;> rfl

end Equivariance

/-! ## The program, and its look at the model -/

section Bridge

variable (χ : Choice)

/-- The rule of the fifth revision with the choice `χ`, for every palette. -/
def revisedFive : RuleFn := fun _ => rule5By χ

theorem revisedFive_equivariant : Equivariant (revisedFive χ) := fun _ t hl _ z V => rule5_tr hl t χ z V

/-- **The revised program, fifth revision, with the choice `χ`**: one program for every number of robots and of colours. -/
def program5 : ColouredProgram axes_v_opaque.multiplicity.level := programOf (revisedFive χ)

/-- **The step of the fifth revision with the choice `χ`.** -/
def step5 : StepRule := fun _ _ => stepOf (revisedFive χ)

/-- **The look at the model**: every admitted run of `program5 χ` is a run of `step5 χ`. -/
theorem run_eq_step5 (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque (program5 χ) w j0)
    (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = step5 χ w.n w.m w.col (e.sched t) (s t) (e.pos t) :=
  run_eq_stepOf (revisedFive_equivariant χ) w j0 e he

end Bridge

/-! ## The short moves are good, and go down -/

section Existence

variable {S : Finset P} {z a b p : P} {χ : Choice}

/-- A place in a new column and in none of the directions `dirSet` is free.  As `RevisedTwo.free_of_dirs`, but for pairs on a
level other than that of `z`; so the robot may be flanked and go down. -/
theorem free5_of_dirs (hp : p 0 ≠ z 0) (h : ∀ e ∈ dirSet S z, e.2 * (p 0 - z 0) - e.1 * (p 1 - z 1) ≠ 0) :
    Free5 S z p := by
  intro v hv w hw c d hc hd hlev hl hlt ⟨_, q, r, h0, h1⟩
  have key : ∀ τ : ℝ, p 0 - z 0 = τ * (dirs z ((v, w), q, r) 0).1 →
      p 1 - z 1 = τ * (dirs z ((v, w), q, r) 0).2 → False := by
    intro τ e0 e1
    refine h _ ⟨fun e => hp ?_, v, Finset.mem_insert_of_mem hv, w, Finset.mem_insert_of_mem hw, q, r, 0, rfl⟩ ?_
    · rw [e] at e0; linarith [e0, mul_zero τ]
    · rw [e0, e1]; ring
  have hr : radius (out z v c) (out z w d) = (out z w d 0 - out z v c 0) / 2 := by
    unfold radius; rw [abs_of_pos (by linarith)]
  rw [hr] at h0 h1
  unfold midX at h0
  have a0 : out z v c 0 = z 0 + c * (v 0 - z 0) := by simp [out]
  have a1 : out z v c 1 = z 1 + c * (v 1 - z 1) := by simp [out]
  have b0 : out z w d 0 = z 0 + d * (w 0 - z 0) := by simp [out]
  have b1 : out z w d 1 = z 1 + d * (w 1 - z 1) := by simp [out]
  have hv1 : v 1 - z 1 ≠ 0 := fun e => hl (by rw [a1, e]; ring)
  have hw1 : w 1 - z 1 ≠ 0 := fun e => hl (by rw [hlev, b1, e]; ring)
  have hτ : d * (w 1 - z 1) = c * (v 1 - z 1) := by linarith
  have e2 : c * (v 0 - z 0) = c * (v 1 - z 1) * ((v 0 - z 0) / (v 1 - z 1)) := by field_simp
  have e3 : d * (w 0 - z 0) = c * (v 1 - z 1) * ((w 0 - z 0) / (w 1 - z 1)) := by
    rw [← hτ]; field_simp
  refine key (c * (v 1 - z 1)) ?_ ?_
  · rw [h0, a0, b0, e2, e3]; simp only [dirs, Matrix.cons_val_zero]; ring
  · rw [h1, a1, a0, b0, e2, e3]; simp only [dirs, Matrix.cons_val_zero]; ring

/-- **Along a curve that meets every line only countably often, in new columns, some place is good.** -/
theorem exists_good5 {g : ℝ → P} (hg : Bent g) (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t 0 ≠ z 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, Good5 S z (g t) := by
  let B1 : Set ℝ := ⋃ e ∈ dirSet S z,
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ e.2 * g t 0 + -e.1 * g t 1 = e.2 * z 0 - e.1 * z 1}
  let B2 : Set ℝ := ⋃ q ∈ (S : Set P), {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 * g t 0 + 1 * g t 1 = q 1}
  let B3 : Set ℝ := ⋃ x ∈ {x : P × P | x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2},
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ -(x.2 1 - x.1 1) * g t 0 + (x.2 0 - x.1 0) * g t 1 =
      (x.2 0 - x.1 0) * x.1 1 - (x.2 1 - x.1 1) * x.1 0}
  have h1 : B1.Countable := (dirSet_countable S z).biUnion fun e he => hg _ _ _ (by
    by_contra h; push Not at h
    exact he.1 (Prod.ext (neg_eq_zero.1 h.2) h.1))
  have h2 : B2.Countable := S.countable_toSet.biUnion fun q _ => hg _ _ _ (Or.inr one_ne_zero)
  have h3 : B3.Countable := by
    refine Set.Countable.biUnion ?_ fun x hx => hg _ _ _ ?_
    · exact ((S ×ˢ S).countable_toSet).mono fun x hx => by
        simpa using (⟨hx.1, hx.2.1⟩ : x.1 ∈ S ∧ x.2 ∈ S)
    · by_contra h; push Not at h
      exact hx.2.2 (P_ext (by linarith [h.2]) (by linarith [h.1]))
  obtain ⟨t, ht, n1, n'⟩ := exists_off h1 (h2.union h3)
  obtain ⟨n2, n3⟩ := not_or.1 n'
  refine ⟨t, ht, free5_of_dirs (hz t ht) fun e he h => n1 ?_, fun q hq h => n2 ?_, fun q hq q' hq' hne h => n3 ?_⟩
  · exact Set.mem_biUnion he ⟨ht, by linarith⟩
  · exact Set.mem_biUnion (show q ∈ (S : Set P) from hq) ⟨ht, by linarith⟩
  · refine Set.mem_biUnion (x := (q, q')) ⟨hq, hq', hne⟩ ⟨ht, ?_⟩
    unfold turn at h
    simp only; linarith

/-- A move along a parabola, `RevisedTwo.bent_up` for steps of any sign. -/
theorem bent_para {x y h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) : Bent fun t => !₂[x + t * h, y - t ^ 2 * k] := by
  intro A B C hAB
  refine (quad_countable (a := -(B * k)) (b := A * h) (A * x + B * y - C) ?_).mono fun t ht => ?_
  · exact hAB.symm.imp (fun h => neg_ne_zero.2 (mul_ne_zero h hk)) fun h => mul_ne_zero h hh
  · have := ht.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Set.mem_ofPred_eq]; linarith

/-- A good member of a family gives a good choice. -/
theorem aim5_good (hχ : Chooser χ) {f : ℝ × ℝ → P} (h : ∃ w, Unit2 w ∧ Good5 S z (f w)) : Good5 S z (aim5 χ S z f) :=
  hχ.spec (fun w => Good5 S z (f w)) h

theorem inward_cases (a b z : P) : inward a b z = 1 ∨ inward a b z = -1 := by unfold inward; split_ifs <;> simp

theorem inward_ne (a b z : P) : inward a b z ≠ 0 := by
  rcases inward_cases a b z with h | h <;> rw [h] <;> norm_num

/-- **A short move down has a good destination**, for every choice, also for a flanked robot. -/
theorem sink_good5 (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) (hz : z ∉ S) : Good5 S z (sinkBy χ a b z S) := by
  have h1 := horiz_pos h
  have h2 := near_pos (z := z) (h.imp fun _ h => h.1) hz
  have h3 : inward a b z * (horiz z S / 3) ≠ 0 := mul_ne_zero (inward_ne a b z) (by positivity)
  have h4 : 0 < min (near z S) (horiz z S) := lt_min h2 h1
  obtain ⟨t, ht, hg⟩ := exists_good5 (S := S) (z := z) (bent_para (x := z 0) (y := z 1) h3
    (by positivity : min (near z S) (horiz z S) / 3 ≠ 0)) fun t ht h => by
      have h5 : t * (inward a b z * (horiz z S / 3)) = 0 := by simpa using h
      exact mul_ne_zero ht.1.ne' h3 h5
  exact aim5_good hχ ⟨(t, t ^ 2), unit2_sq ht, hg⟩

/-- **A short move down ends lower**, by less than a third of the distance to the nearest robot and to the next column. -/
theorem sink_low (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) (hz : z ∉ S) :
    sinkBy χ a b z S 1 < z 1 ∧ z 1 - min (near z S) (horiz z S) / 3 < sinkBy χ a b z S 1 := by
  have h1 := horiz_pos h
  have h2 := near_pos (z := z) (h.imp fun _ h => h.1) hz
  have h4 : 0 < min (near z S) (horiz z S) := lt_min h2 h1
  unfold sinkBy aim5
  obtain ⟨-, w0, w1⟩ := hχ.unit fun w => Good5 S z
    !₂[z 0 + w.1 * (inward a b z * (horiz z S / 3)), z 1 - w.2 * (min (near z S) (horiz z S) / 3)]
  generalize χ _ = w at w0 w1 ⊢
  show z 1 - w.2 * (min (near z S) (horiz z S) / 3) < z 1 ∧ _ < z 1 - w.2 * (min (near z S) (horiz z S) / 3)
  constructor <;> nlinarith

theorem gap_pos (hab : a 0 < b 0) (hD : InDisc a b z) (hC : ¬ OnCirc a b z) : 0 < gap a b z := by
  unfold gap
  rw [sub_pos, Real.sqrt_lt' (radius_pos' hab)]
  exact lt_of_le_of_ne hD hC

/-- A step shorter than `gap` stays strictly inside the disc. -/
theorem step_inside {δ : ℝ} (hδ : |δ| < gap a b z) :
    (z 0 + δ - midX a b) ^ 2 + (z 1 - a 1) ^ 2 < radius a b ^ 2 := by
  unfold gap at hδ
  have h0 := Real.sqrt_nonneg ((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2)
  have h1 := Real.sq_sqrt (show 0 ≤ (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 by positivity)
  have h2 : |z 0 - midX a b| ≤ √((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 1 - a 1)])
  set D := √((z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2)
  have h3 : (z 0 - midX a b) * δ ≤ D * |δ| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h4 : (D + |δ|) ^ 2 < radius a b ^ 2 := by
    have := abs_nonneg δ
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h5 := sq_abs δ
  nlinarith

/-- The step of `downBy` is short. -/
theorem down_step (h : 0 < horiz z S) (hg : 0 < gap a b z) {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    |w * (inward a b z * min (horiz z S / 3) (gap a b z))| < gap a b z := by
  have h2 : 0 < min (horiz z S / 3) (gap a b z) := lt_min (by positivity) hg
  have h3 : min (horiz z S / 3) (gap a b z) ≤ gap a b z := min_le_right _ _
  have h4 : |inward a b z| = 1 := by rcases inward_cases a b z with h | h <;> rw [h] <;> norm_num
  rw [abs_mul, abs_mul, h4, one_mul, abs_of_pos h0, abs_of_pos h2]
  nlinarith

/-- **The way down onto the semicircle has a good destination**, for every choice. -/
theorem down_good5 (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) (hab : a 0 < b 0) (hD : InDisc a b z)
    (hC : ¬ OnCirc a b z) : Good5 S z (downBy χ a b z S) := by
  have h1 := horiz_pos h
  have h2 := gap_pos hab hD hC
  have h3 : inward a b z * min (horiz z S / 3) (gap a b z) ≠ 0 :=
    mul_ne_zero (inward_ne a b z) (lt_min (by positivity) h2).ne'
  obtain ⟨t, ht, hg⟩ := exists_good5 (S := S) (z := z) (bent_lower (a := a) (b := b) (x := z 0) h3 fun t ht => by
      have := step_inside (down_step h1 h2 ht.1 ht.2)
      nlinarith [sq_nonneg (z 1 - a 1)]) fun t ht h => by
      have h5 : t * (inward a b z * min (horiz z S / 3) (gap a b z)) = 0 := by simpa [lower] using h
      exact mul_ne_zero ht.1.ne' h3 h5
  exact aim5_good hχ ⟨(t, t ^ 2), unit2_sq ht, hg⟩

/-- **This way ends on the semicircle over the ends in sight, lower than it began.** -/
theorem down_low (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) (hab : a 0 < b 0) (hD : InDisc a b z)
    (hC : ¬ OnCirc a b z) (hlt : z 1 < a 1) : OnCirc a b (downBy χ a b z S) ∧ downBy χ a b z S 1 < z 1 := by
  have h1 := horiz_pos h
  have h2 := gap_pos hab hD hC
  unfold downBy aim5
  obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 S z
    (lower a b (z 0 + w.1 * (inward a b z * min (horiz z S / 3) (gap a b z))))
  generalize χ _ = w at w0 w1 ⊢
  have h3 := step_inside (down_step h1 h2 w0 w1)
  beta_reduce
  generalize w.1 * (inward a b z * min (horiz z S / 3) (gap a b z)) = δ at h3 ⊢
  have h4 : 0 ≤ radius a b ^ 2 - (z 0 + δ - midX a b) ^ 2 := by nlinarith [sq_nonneg (z 1 - a 1)]
  constructor
  · show (z 0 + δ - midX a b) ^ 2 + (a 1 - √(radius a b ^ 2 - (z 0 + δ - midX a b) ^ 2) - a 1) ^ 2 = radius a b ^ 2
    have := Real.sq_sqrt h4
    linear_combination this
  · show a 1 - √(radius a b ^ 2 - (z 0 + δ - midX a b) ^ 2) < z 1
    have : a 1 - z 1 < √(radius a b ^ 2 - (z 0 + δ - midX a b) ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith

/-- **A shift along the semicircle has a good destination**, for every choice. -/
theorem slide5_good5 (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) : Good5 S z (slide5By χ a b z S) := by
  obtain ⟨w, hw, e⟩ := aim_eq (S := S) (z := z) fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
  have h := slide_good hab ha hb hz hC hlt
  unfold slide at h
  rw [e] at h
  exact aim5_good hχ ⟨w, hw, good5_of_good h⟩

/-- **A shift along the semicircle goes up**, for every choice. -/
theorem slide5_up (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    z 1 < slide5By χ a b z S 1 := by
  have h4 := slideStep_pos hab ha hz (circ_between hab hC hlt).1 hlt
  unfold slide5By aim5
  obtain ⟨⟨w0, -⟩, -⟩ := hχ.unit fun w => Good5 S z (lower a b (z 0 + away a b z * w.1 * slideStep a b z S))
  generalize χ _ = w at w0 ⊢
  have h7 := away_sq (a := a) (b := b) (z := z) (mul_pos w0 h4)
  rw [← mul_assoc] at h7
  show z 1 < a 1 - √(radius a b ^ 2 - (z 0 + away a b z * w.1 * slideStep a b z S - midX a b) ^ 2)
  have h8 : √(radius a b ^ 2 - (z 0 + away a b z * w.1 * slideStep a b z S - midX a b) ^ 2) < a 1 - z 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold OnCirc at hC; nlinarith
  linarith

/-- **What `Good5` gives for a robot in a configuration**: its destination is no rational point of a semicircle over two robots of
one level, hidden or not, if this level is not its own one, or if it goes up.  All long moves end at rational points over two
such robots (`ThreeDistinct.go_spec`). -/
theorem good5_avoids {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {i r r' : Fin n} {x : P} (hq : Function.Injective q)
    (hG : Good5 ((globalView col q i).image Prod.fst) (q i) x) (hl : q r 1 = q r' 1) (hlt : q r 0 < q r' 0)
    (h : q r 1 ≠ q i 1 ∨ q i 1 < x 1) : ¬ RatPt (q r) (q r') x := by
  intro hR
  have he : q r 1 ≠ q i 1 := h.elim id fun h e => by have := hR.1.2.2; linarith
  have own : ∀ y c, out (q i) y c 1 ≠ q i 1 → y ≠ q i := fun y c h e => h (by rw [e]; simp [out])
  obtain ⟨v, hv, c, c1, e1⟩ := behind (col := col) (i := i) hq r
  obtain ⟨w, hw, d, d1, e2⟩ := behind (col := col) (i := i) hq r'
  have hv' := (Finset.mem_insert.1 hv).resolve_left (own v c (by rw [e1]; exact he))
  have hw' := (Finset.mem_insert.1 hw).resolve_left (own w d (by rw [e2, ← hl]; exact he))
  have := hG.1 v hv' w hw' c d c1 d1
  rw [e1, e2] at this
  exact this hl he hlt hR

/-- **No shift along a semicircle meets a long move**, whoever is hidden: the destination of the shift is no rational point
over two robots of one level.  This covers the meetings that the tester reported. -/
theorem slide5_avoids {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {i r r' : Fin n} (hq : Function.Injective q)
    (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ (globalView col q i).image Prod.fst)
    (hb : b ∈ (globalView col q i).image Prod.fst) (hC : OnCirc a b (q i)) (hlt : q i 1 < a 1) (hl : q r 1 = q r' 1)
    (hr : q r 0 < q r' 0) : ¬ RatPt (q r) (q r') (slide5By χ a b (q i) ((globalView col q i).image Prod.fst)) :=
  good5_avoids hq (slide5_good5 hχ hab ha hb (own_not hq) hC hlt) hl hr
    (Or.inr (slide5_up hχ hab ha (own_not hq) hC hlt))

/-- **The moves of a robot between the ends in sight**, for every choice: it stays; or its destination is `Good5`; or it
dives (`RevisedThree.dive_good`); or it makes a long move, and then sees all others on the semicircle. -/
theorem midRule5_good {m : ℕ} (hχ : Chooser χ) (V : Finset (P × Fin m)) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (hab : a 0 < b 0) :
    midRule5By χ a b z V (V.image Prod.fst) = z ∨
      Good5 (V.image Prod.fst) z (midRule5By χ a b z V (V.image Prod.fst)) ∨
      (OnCirc a b z ∧ z 1 < a 1 ∧ ∃ r, midRule5By χ a b z V (V.image Prod.fst) =
        dive m a b z (V.image Prod.fst) r) ∨
      (OnCirc a b z ∧ z 1 < a 1 ∧ AllCirc a b (V.image Prod.fst) ∧ ∃ u,
        midRule5By χ a b z V (V.image Prod.fst) =
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) (.go u)) := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have hR := sink_good5 (a := a) (b := b) hχ hc hz
  unfold midRule5By
  by_cases c1 : ¬ (a 1 = b 1 ∧ a 0 < b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (Or.inl hR)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  by_cases c3 : z 1 = a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inl hR)
  rw [ite_eq_right c3]
  by_cases c4 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have hlt : z 1 < a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc a b z
  · rw [ite_eq_left c5]
    have hS := slide5_good5 hχ hab ha hb hz c5 hlt
    unfold circleRule5By
    split_ifs with d1 d2 d3 d4
    · cases h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) with
      | stay => exact Or.inl rfl
      | project => exact Or.inr (Or.inl (good5_of_good (slide_good hab ha hb hz c5 hlt)))
      | jump r => exact Or.inr (Or.inr (Or.inl ⟨c5, hlt, r, rfl⟩))
      | go u => exact Or.inr (Or.inr (Or.inr ⟨c5, hlt, long_circ V hab (not_exists.1 c6) d1 h, u, rfl⟩))
    · exact Or.inr (Or.inl hS)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hS)
    · exact Or.inl rfl
  · rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc a b z
    · rw [ite_eq_right (not_not.2 d1)]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inl (down_good5 hχ hc hab d1 c5))
    · rw [ite_eq_left d1]; exact Or.inl rfl

end Existence

/-! ## Where the fifth revision is the third one: full semicircles, and the end phase -/

section Compare

variable {n m : ℕ} {q p : Config n} {a b : Fin n} {col : Fin n → Fin m} (χ : Choice)

/-- **With all robots in sight, below level ends and in the disc over them**, the rule is `rule3` for an end, and for a robot
on a full semicircle or with a legal view. -/
theorem rule5_same (H : Diam q a b) (i : Fin n)
    (h : i ≠ a → i ≠ b → ((∀ x, ¬ Loose (q a) (q b) ((allOthers q col i).image Prod.fst) x) ∧ OnCirc (q a) (q b) (q i)) ∨
      (1 < (viewAt (q a) (q b) (q i) (allOthers q col i)).k ∧ LegalAt (q a) (q b) (q i) (allOthers q col i))) :
    rule5By χ (q i) (allOthers q col i) = rule3 (q i) (allOthers q col i) := by
  by_cases ha : i = a
  · subst ha
    have hlt : ∀ l, l ≠ i → q i 0 < q l 0 := fun l hl => by
      by_cases h : l = b
      · rw [h]; exact H.left
      · exact (H.between hl h).1
    have hB : q b ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b, H.ne.symm, rfl⟩
    have hL : LeftTerm (q i) ((allOthers q col i).image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hE : rightEnd ((allOthers q col i).image Prod.fst) = q b := by
      refine rightEnd_eq hB fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      exact (H.between hl fun e => hne (by rw [e])).2
    have hc : ∀ x ∈ (allOthers q col i).image Prod.fst, x 0 ≠ q i 0 := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne'
    have hlow : ∀ x ∈ (allOthers q col i).image Prod.fst, x 1 ≤ q i 1 := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      by_cases h : l = b
      · rw [h, H.level]
      · exact (H.below l hl h).1.le
    have hW : ¬ Wide5 (q i) (rightEnd ((allOthers q col i).image Prod.fst)) ((allOthers q col i).image Prod.fst) := by
      rw [hE]
      rintro ⟨-, x, hx, h1, h2⟩
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      by_cases h : l = b
      · rw [h, H.level] at h1; exact lt_irrefl _ h1
      · exact h2 (H.below l hl h).2
    rw [rule3_hold (Or.inl hL) ⟨hc, q b, hB, H.level.symm⟩, ite_eq_left hL]
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inl hL), ite_eq_left ⟨hc, hlow⟩, ite_eq_left hL, ite_eq_right hW]
  by_cases hb : i = b
  · subst hb
    have hlt : ∀ l, l ≠ i → q l 0 < q i 0 := fun l hl => by
      by_cases h : l = a
      · rw [h]; exact H.left
      · exact (H.between h hl).2
    have hA : q a ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a, H.ne, rfl⟩
    have hR : RightTerm (q i) ((allOthers q col i).image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hL : ¬ LeftTerm (q i) ((allOthers q col i).image Prod.fst) := fun h => by
      rcases h _ hA with h | h <;> linarith [H.left, h, (h : _)]
    have hE : leftEnd ((allOthers q col i).image Prod.fst) = q a := by
      refine leftEnd_eq hA fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      exact (H.between (fun e => hne (by rw [e])) hl).1
    have hc : ∀ x ∈ (allOthers q col i).image Prod.fst, x 0 ≠ q i 0 := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne
    have hlow : ∀ x ∈ (allOthers q col i).image Prod.fst, x 1 ≤ q i 1 := fun x hx => by
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      by_cases h : l = a
      · rw [h, H.level]
      · rw [← H.level]; exact (H.below l h hl).1.le
    have hW : ¬ Wide5 (leftEnd ((allOthers q col i).image Prod.fst)) (q i) ((allOthers q col i).image Prod.fst) := by
      rw [hE]
      rintro ⟨-, x, hx, h1, h2⟩
      obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
      by_cases h : l = a
      · rw [h] at h1; exact lt_irrefl _ h1
      · exact h2 (H.below l h hl).2
    rw [rule3_hold (Or.inr hR) ⟨hc, q a, hA, H.level⟩, ite_eq_right hL]
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inr hR), ite_eq_left ⟨hc, hlow⟩, ite_eq_right hL, ite_eq_right hW]
  have hbt := H.between ha hb
  have hA : q a ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a, Ne.symm ha, rfl⟩
  have hB : q b ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b, Ne.symm hb, rfl⟩
  have h1 : ¬ (LeftTerm (q i) ((allOthers q col i).image Prod.fst) ∨
      RightTerm (q i) ((allOthers q col i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h <;> linarith [hbt.1, h, (h : _)]
    · rcases h _ hB with h | h <;> linarith [hbt.2, h, (h : _)]
  have h2 : ∀ x, ¬ Above (q a) (q b) ((allOthers q col i).image Prod.fst) x := by
    rintro x ⟨hx, h3, h4, h5⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    exact not_lt.2 h5 (H.below j (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).1
  have h3 : Clean (q a) (q b) ((allOthers q col i).image Prod.fst) := ⟨h2, by
    rintro x ⟨hx, h3, h4, -⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    exact (H.below j (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).2⟩
  have hbl := H.below i ha hb
  have c : (∀ x, ¬ Loose (q a) (q b) ((allOthers q col i).image Prod.fst) x) ∨
      (Clean (q a) (q b) ((allOthers q col i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (allOthers q col i)) :=
    (h ha hb).imp (fun h => h.1) fun h => ⟨h3, h.2⟩
  unfold rule5By rule3 midRule5By midRule3
  simp only
  rw [(InnerPoint.ends H ha hb).1, (InnerPoint.ends H ha hb).2, ite_eq_right h1, ite_eq_right h1,
    ite_eq_right (not_not.2 ⟨H.level, H.left⟩), ite_eq_right (not_not.2 ⟨H.level, H.left⟩),
    ite_eq_right hbl.1.ne, ite_eq_right hbl.1.ne,
    ite_eq_right (not_or.2 ⟨not_lt.2 hbl.1.le, not_exists.2 h2⟩), ite_eq_right (not_lt.2 hbl.1.le)]
  by_cases hC : OnCirc (q a) (q b) (q i)
  · rw [ite_eq_left hC, ite_eq_left hC]
    unfold circleRule5By circleRule3
    rw [ite_eq_left c, ite_eq_left ⟨h2, c⟩]
  · obtain ⟨hk, hL⟩ := (h ha hb).resolve_left fun h => hC h.2
    rw [ite_eq_right hC, ite_eq_right hC]
    unfold looseRule5By looseRule3
    rw [ite_eq_right (not_not.2 hbl.2), ite_eq_left ⟨h3, hk, hL⟩, ite_eq_left ⟨h3, hbl.2, hk, hL⟩]

/-- If the two rules agree for every robot in both frames, so do the steps. -/
theorem step5_same (h : ∀ i s, (s = 1 ∨ s = -1) →
      rule5By χ (Program.flip s (p i)) (seenBy col s p i) = rule3 (Program.flip s (p i)) (seenBy col s p i))
    (σ : Set (Fin n)) {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col σ s p = revStep3 n m col σ s p := by
  funext i
  show (if i ∈ σ then Program.flip (s i) (rule5By χ (Program.flip (s i) (p i)) (seenBy col (s i) p i)) else p i) =
    if i ∈ σ then Program.flip (s i) (rule3 (Program.flip (s i) (p i)) (seenBy col (s i) p i)) else p i
  rw [h i _ (hs i)]

/-- **On a full semicircle a step of the fifth revision is a step of the third one**, for every choice. -/
theorem onCircle_step5 : OnCircle3 (step5 χ) := by
  intro n m col σ s p hp hC hs
  refine step5_same χ (fun i s hs => ?_) σ hs
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => hC.sees hp hij
  obtain ⟨a, b, H, hC⟩ := hC
  obtain ⟨a', b', -, H', hun, -⟩ := frame (col := col) (col a).pos H hp hs
  have hC' : ∀ j, OnCirc (Program.flip s (p a')) (Program.flip s (p b')) (Program.flip s (p j)) := fun j =>
    onCirc_of_onC H' (by rw [hun j]; exact (ThreeWaiting.onC_frame hs _).2 (hC j))
  rw [seenBy_all hsee]
  refine rule5_same χ H' i fun _ _ => Or.inl ⟨?_, hC' i⟩
  rintro x ⟨hx, -, -, -, h5⟩
  obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
  exact h5 (hC' j)

/-- **Repair G6 for the fifth revision**: one colour stops on the semicircle, for every choice. -/
theorem oneColour_step5 : OneColour (step5 χ) := fun n m col p h1 h2 h3 h4 => by
  have h := oneColour_revStep3 n m col p h1 h2 h3 h4
  exact ⟨h.1, fun σ s hs => by rw [onCircle_step5 χ n m col σ s p h3 h4 hs]; exact h.2 σ s hs⟩

variable {R : View m}

/-- **In the end phase a step of the fifth revision is a step of the third one**, for every choice. -/
theorem phase_step5 (F : Fix R col a b) (I : Phase R col a b p) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col σ s p = revStep3 n m col σ s p := by
  refine step5_same χ (fun i s hs => ?_) σ hs
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) F.hm I.diam I.inj hs
  rw [seenBy_all I.sees]
  refine rule5_same χ H' i fun ha hb => Or.inr ?_
  have hi : i ∈ body a b := by
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact mem_body.2 ⟨ha, hb⟩
    · exact mem_body.2 ⟨hb, ha⟩
  constructor
  · rw [viewAt_all (fun j => Program.flip s (p j)) a' b' i, ← chart_k, hch i,
      world_k (pl_world F.hm I.diam I.inj F.twice)]
    exact two_card F.two
  · unfold LegalAt
    rw [viewAt_all (fun j => Program.flip s (p j)) a' b' i, hch i, propext (apart_iff hs I.diam I.inj hun i)]
    exact I.legit F hs hi

end Compare

/-! ## Lemma 6, for every step that is `revStep3` in the end phase -/

section Inside

/-- **Lemma 6** (p. 22), with the constant `1`, for every step rule that is the third revision in the end phase: the
argument of `RevisedFour.lemma6R_revStep4` (#7001, #7012). -/
theorem lemma6R_of_phase {St : StepRule}
    (hSt : ∀ (n m : ℕ) (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n), Fix R col a b → Phase R col a b p →
      ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) → St n m col σ s p = revStep3 n m col σ s p) :
    Lemma6R St 1 := by
  refine leadsTo_of_potential fun n m col σ p hr t ⟨h2, hL⟩ => ?_
  obtain ⟨a, b, R, F, I0⟩ := last_phase hr.twice h2 (hr.inj t) hL
  have one : ∀ r, Phase R col a b (p r) → ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      p (r + 1) = revStep3 n m col (σ r) s (p r) := fun r I => by
    obtain ⟨s, hs, e⟩ := hr.step r
    exact ⟨s, hs, by rw [e, hSt n m R col a b _ F I _ s hs]⟩
  have I : ∀ r, t ≤ r → Phase R col a b (p r) := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact I0
    | succ r _ ih => obtain ⟨s, hs, e⟩ := one r ih; rw [e]; exact (ih.step F (σ r) hs).1
  have mono : ∀ r u, t ≤ r → r ≤ u → onCount m a b (p u) ≤ onCount m a b (p r) := fun r u h h' => by
    induction u, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      obtain ⟨s, hs, e⟩ := one u (I u (h.trans hu))
      rw [e]; exact ((I u (h.trans hu)).step F (σ u) hs).2.1.trans ih
  refine ⟨fun r => onCount m a b (p r), by rw [one_mul]; exact onCount_lt a b _, fun s u hts hu hnd => ?_⟩
  obtain ⟨i, hi⟩ := waiting_revStep3 n m col (p s) hr.twice (hr.inj s) fun h => hnd s le_rfl hu.1
    ⟨h.1, fun σ f hf => by rw [hSt n m R col a b _ F (I s hts) σ f hf]; exact h.2 σ f hf⟩
  obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
  show onCount m a b (p u) < onCount m a b (p s)
  by_cases e : p r = p s
  · obtain ⟨f, hf, h⟩ := one r (I r (hts.trans hsr))
    refine (mono (r + 1) u (by omega) hru).trans_lt (lt_of_lt_of_le ?_ (mono s r hts hsr))
    rw [h]
    refine ((I r (hts.trans hsr)).step F (σ r) hf).2.2 fun h' => hi (σ r) f hf hir ?_
    rw [← e]; exact congrFun h' i
  · refine (mono r u (hts.trans hsr) hru.le).trans_lt ?_
    clear hir hru
    induction r, hsr using Nat.le_induction with
    | base => exact absurd rfl e
    | succ r hsr ih =>
      obtain ⟨f, hf, h⟩ := one r (I r (hts.trans hsr))
      have K := (I r (hts.trans hsr)).step F (σ r) hf
      by_cases e' : p r = p s
      · rw [h, ← e']
        exact K.2.2 fun h' => e (by rw [h, h', e'])
      · exact (mono r (r + 1) (hts.trans hsr) (Nat.le_succ r)).trans_lt (ih e')

/-- **Lemma 6 for the fifth revision** (p. 22), with the constant `1`, for every choice. -/
theorem lemma6R_step5 (χ : Choice) : Lemma6R (step5 χ) 1 :=
  lemma6R_of_phase fun _ _ _ _ _ _ _ F I σ _ hs => phase_step5 χ F I σ hs

end Inside

/-! ## The open statements -/

section Open

/-- Robot `e` is the lowest robot of the leftmost column, or of the rightmost one. -/
def Extreme {n : ℕ} (p : Config n) (e : Fin n) : Prop :=
  (∀ i, i ≠ e → p e 0 < p i 0 ∨ (p i 0 = p e 0 ∧ p e 1 < p i 1)) ∨
    ∀ i, i ≠ e → p i 0 < p e 0 ∨ (p i 0 = p e 0 ∧ p e 1 < p i 1)

/-- **The epochs in which an end moves are linear in number.**  Take disjoint epochs `[t i, s i)` one after the other, the
first one from a configuration in `A`, such that an extreme robot moves in each of them and `B` holds in no round before
`t N`.  Then there are at most `c * n` of them.  Other epochs may lie between them; they are not counted. -/
def EndEpochs (St : StepRule) (c : ℕ) (A B : Stage) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n), Run St col σ p →
    ∀ (N : ℕ) (t s : ℕ → ℕ), A n m col (p (t 0)) →
      (∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1) ∧
        ∃ r, t i ≤ r ∧ r < s i ∧ ∃ e, Extreme (p r) e ∧ p (r + 1) e ≠ p r e) →
      (∀ r, t 0 ≤ r → r < t N → ¬ B n m col (p r)) → N ≤ c * n

/-- The goal of `Lemma3R` without the flag. -/
def Goal3 : Stage := fun _ _ col p => Circle p ∨ (TwoColours col ∧ Last3 col p)

/-- **The first linear bound**: before the ends are level, an end moves in at most `c * n` epochs.  NOT PROVED, and no idea
for a proof is known. -/
def Lifts5 (c : ℕ) : Prop := ∀ χ, Chooser χ → EndEpochs (step5 χ) c (fun _ _ _ _ => True) fun _ _ _ p => Level p

/-- **The second linear bound**: from level ends to the goal of `Lemma3R` an end moves in at most `c * n` epochs.
FALSE for every `c`: `SixGoalEndsThree.sixGoalEndsThree_widenings` (`SixGoalEndsThree.lean`, hub task #7859, PROVED, no hypothesis;
six robots, about our `step5`) gives `∀ k, ¬ Widenings5 k`; one constructed choice `χ` with `Chooser χ` has, for every `K`, a
fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices
are not refuted. -/
def Widenings5 (c : ℕ) : Prop := ∀ χ, Chooser χ → EndEpochs (step5 χ) c (fun _ _ _ p => Level p) Goal3

/-- What is left of Lemma 1 (p. 16) after `Lifts5`.  OPEN; partial result in `FiveLevel.lean`: `fromLifts5_of_shallow` (PROVED, CONDITIONAL: `Shallow5`, gives `FromLifts5 1`) and `fromLifts5_of_flagKept` (PROVED, CONDITIONAL: `FlagKept5`). -/
def FromLifts5 (d : ℕ) : Prop := ∀ χ, Chooser χ → ∀ c, EndEpochs (step5 χ) c (fun _ _ _ _ => True) (fun _ _ _ p => Level p) →
  Lemma1R (step5 χ) (c + d)

/-- What is left of Lemmas 2 and 3 (pp. 18-19) after `Widenings5`.  NOT PROVED. -/
def FromWidenings5 (d : ℕ) : Prop := ∀ χ, Chooser χ → ∀ c, EndEpochs (step5 χ) c (fun _ _ _ p => Level p) Goal3 →
  Lemma3R (step5 χ) (c + d)

/-- **"Without collision"** (p. 23), at the ends of the moves.  PROVED: `FiveDistinct.distinct5` (`FiveDistinct.lean`). -/
def Distinct5 : Prop := ∀ χ, Chooser χ → KeepsDistinct (step5 χ)

/-- The safety statement after an end left the semicircle (`ThreeGrid.Fresh3`).  PROVED: `FiveFresh.fresh5` (`FiveFresh.lean`). -/
def Fresh5 : Prop := ∀ χ, Chooser χ → Fresh3 (step5 χ)

/-- First part of Lemma 5 (p. 21), `FourStates.LedEnds`.  PROVED with constant `90`: `FiveLemma5.ledEnds5` (`FiveLemma5.lean`). -/
def LedEnds5 (c : ℕ) : Prop := ∀ χ, Chooser χ → LedEnds (step5 χ) c

/-- Second part of Lemma 5, `FourStates.StaleEnds`.  PROVED with constant `5`: `FiveStale.staleEnds5` (`FiveStale.lean`). -/
def StaleEnds5 (c : ℕ) : Prop := ∀ χ, Chooser χ → StaleEnds (step5 χ) c

/-- Third part of Lemma 5, `FourStates.UnledDrops`.  PROVED with constant `20`: `FiveUnled.unledDrops5` (`FiveUnled.lean`). -/
def UnledDrops5 (c : ℕ) : Prop := ∀ χ, Chooser χ → UnledDrops (step5 χ) c

/-- No deadlock in any state.  PROVED: `FiveWaiting.waiting5` (`FiveWaiting.lean`); the assembly does not use it. -/
def Waiting5 : Prop := ∀ χ, Chooser χ → Waiting (step5 χ)

/-- **All statements that are left for the fifth revision**, with one constant, which does not depend on the choice.  They
are proved nowhere here, and `widenings` is false for every `c` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859), so `Remaining5 c` is false. -/
structure Remaining5 (c : ℕ) : Prop where
  distinct : Distinct5
  lifts : Lifts5 c
  fromLifts : FromLifts5 c
  widenings : Widenings5 c
  fromWidenings : FromWidenings5 c
  fresh : Fresh5
  led : LedEnds5 c
  stale : StaleEnds5 c
  unled : UnledDrops5 c

end Open

/-! ## The assembly -/

section Assembly

variable {c : ℕ} {χ : Choice}

/-- The remaining statements, with those that are proved here, give all stage statements, for every choice. -/
theorem stageProps_of_remaining5 (h : Remaining5 c) (hχ : Chooser χ) : StageProps3 (step5 χ) (5 * c + 10) := by
  have h1 := h.fromLifts χ hχ c (h.lifts χ hχ)
  have h3 := h.fromWidenings χ hχ c (h.widenings χ hχ)
  exact {
    distinct := h.distinct χ hχ
    oneColour := oneColour_step5 χ
    lemma1 := fun f => (h1 f).mono (by omega)
    lemma3 := fun f => (h3 f).mono (by omega)
    lemma4 := fun f => (lemma4R_circle (onCircle_step5 χ) h1 h3 (h.fresh χ hχ) f).mono (by omega)
    returnG9 := (returnG9R_circle (onCircle_step5 χ) h1 h3 (h.fresh χ hχ)).mono (by omega)
    lemma5 := (lemma5R_of_stages (h.led χ hχ) (h.stale χ hχ) (h.unled χ hχ)).mono (by omega)
    lemma6 := (lemma6R_step5 χ).mono (by omega) }

/-- **The assembly**: the remaining statements give `Theorem1` (p. 23), with `11 (5 c + 10) n` epochs, by the program
with the choice of the library.  `Remaining5 c` is false for every `c` (#7859), so this says nothing about Theorem 1. -/
theorem theorem1_of_remaining5 (h : Remaining5 c) : Theorem1 :=
  theorem1_of_rule (revisedFive_equivariant chooseTwo) (11 * (5 * c + 10)) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_of_stages3 (stageProps_of_remaining5 h chooser_chooseTwo) w σ s p hσ hs h0 hp T hT

/-- **The assembly, down to the waiting row of the survey.**  The hypothesis is false for every `c` (#7859); the row stays open. -/
theorem row_of_remaining5 (h : Remaining5 c) :
    Claims.separation.obligation_Pyati2026Separation_v_opaque_0 model_v_opaque model_v_opaque_assumptions :=
  row_iff_theorem1.2 (theorem1_of_remaining5 h)

end Assembly

end

end MobilityMatters.Survey.Separation.Opaque.RevisedFive
