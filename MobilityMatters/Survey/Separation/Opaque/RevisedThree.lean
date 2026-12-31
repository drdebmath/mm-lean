module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Separation.Opaque.StageInside
public import MobilityMatters.Survey.Separation.Opaque.TwoLanding

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the revised program, third revision (R15 to R20)

Hub task #6990, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read).  The second revision, `Opaque/RevisedTwo.lean`, does not separate every start: it has a deadlock with five
robots (`TwoLanding.not_exists_lemma3'_revStep2`), and two of its long moves can end at one point
(`TwoDistinct.not_keepsDistinct_revStep2`).  This file defines one new rule, `rule3`, proves that it is equivariant
and leads back to the engine, states what each stage has to achieve, and proves that these statements give
Theorem 1.  It is **our** revised program, never the algorithm as printed.  **No lemma of the paper, not Theorem 1,
not "without collision" and not the survey's row is proved here.**

| source | Lean name | status |
|---|---|---|
| grid points, codes and sectors, pp. 11-15, in new places (R15) | `warp`, `unwarp`, `bend`, `chart` | DEFINED |
| the chart loses nothing | `bend_back`, `warp_unwarp`, `chart_n`, `chart_k` | PROVED, hypothesis (not for `chart_k`): the palette is not empty |
| from half a grid step on, a place is less than `4/(5m)` of the radius from the middle column | `warp_low` | PROVED, hypotheses: the palette is not empty, the angle is between half a grid step and `π/2` |
| stages 1 and 2, pp. 7-10, changed | `endRule3`, `looseRule3`, `circleRule3`, `midRule3` | DEFINED (`aboveRule`, `Blocks` as before) |
| stages 3 to 5, pp. 10-15, changed | `act3` | DEFINED |
| the rule, the program and its step | `rule3`, `program3`, `revStep3` | DEFINED |
| p. 3, no common unit or origin | `rule3_tr`, `revisedThree_equivariant` | PROVED, hypothesis: the unit is positive |
| the look at the model: a run of the engine is a run of `revStep3` | `run_eq_revStep3` | PROVED, hypothesis: the run is admitted |
| a shift along the semicircle has a good destination, and is short (R19) | `slide_good`, `slide_up` | PROVED, hypotheses: the ends are in sight and in order, the observer's place is free, on their semicircle and below them |
| a dive has a good destination, and so has its mirror image (R18) | `dive_good` | PROVED, hypotheses: as before without the free place, `0 < r ≤ 1`, the palette is not empty, and the strip of `1/(8m)` of the radius around the observer's column meets the inner semicircle |
| a dive changes the column, by less than a third of the gap | `dive_column` | PROVED, hypotheses: as before without the last one and without the bounds on `r` |
| with somebody inside, `act3` gives no long move (R16) | `act3_inner` | PROVED, hypotheses: the view is legal, somebody in sight is inside |
| the robot that makes a long move finds all others on the semicircle | `long_circ` | PROVED, hypotheses: the ends are in order, and the first test of `circleRule3` holds |
| every move between the ends in sight is good, or a dive, or a long move with all others on the semicircle | `midRule3_good` | PROVED, hypotheses: the ends are in sight and in order, the observer's place is free and between their columns or in one of them |
| a loose robot goes up at once if its view is not legal (R20) | `loose_moves` | PROVED, hypotheses: the ends are level and in order, the observer is below them and off the semicircle, its place is free, somebody is in sight |
| two long moves in views with different ends do not meet | `nobody_inside`, `same_ends`, `long_same_ends` | PROVED **as geometry**, hypotheses: distinct robots; level ends in order; each mover and all that it sees are on the circle over its ends; the common place is below both levels and on both circles.  That the targets of `rule3` are such places is NOT PROVED |
| two robots with one pair of ends see the same robots | `long_sees_circ` | PROVED, hypotheses: distinct robots; the observer and all that it sees are on the circle |
| on the semicircle, a robot between the ends performs `act3` | `rule3_circle` | PROVED, hypotheses: `Diam`, all on the semicircle, the view is the one with all robots in sight |
| an end stays while nobody is on its heir place | `rule3_left`, `rule3_right` | PROVED, hypotheses: `Diam`, all robots in sight, not `Leaves3` |
| repair G6, one colour stops on the semicircle | `oneColour_revStep3` | PROVED |
| the start of #6979 is no fixed point | `dead_moves`, `dead_no_fixed` | PROVED, hypotheses: `TwoLanding.Spot A B` (such places exist: `TwoLanding.exists_spot`), signs `1` or `-1`, robot `3` is active |
| the stages together, `11 c n` epochs | `to_done3`, `holdsFrom_of_stages3` | PROVED from `StageProps3 St c` |
| the stages give Theorem 1 | `theorem1_of_stages3` | PROVED (the implication only), hypothesis: `StageProps3 revStep3 c` |
| the start conditions of `Lemma1R` and `Lemma3R` can hold | `pair_run3` | PROVED (two robots, one colour); for `Lemma4R`, `ReturnG9R`, `Lemma5R` and `Lemma6R`, which ask for two colours, NOT SHOWN |
| no deadlock in any state | `Waiting revStep3` | STATED ONLY |
| "without collision", p. 23 | `Stages.KeepsDistinct revStep3` | NOT PROVED |
| Lemma 1, p. 16 | `Lemma1R` | STATED ONLY |
| Lemmas 2 and 3, pp. 18-19 | `Lemma3R` | STATED ONLY |
| Lemma 4, p. 20 | `Lemma4R` | STATED ONLY |
| repair G9 | `ReturnG9R` | STATED ONLY |
| Lemma 5, p. 21 | `Lemma5R` | STATED ONLY |
| Lemma 6, p. 22 | `Lemma6R` | STATED ONLY |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The changes

R1 to R14 are explained in `Revised.lean` and `RevisedTwo.lean`.

* **R15** (`chart`).  All places of the lower semicircle are read in a chart that moves the grid points, codes and
  heir places next to the lowest point: nearer to the middle column than `1/m` of the radius (`warp_low`).  So every
  robot of a sector is below every inner semicircle, whose radii `i/k` are fixed by Definition 1, p. 4.  The
  definitions of `Revised.View` are used unchanged, on the chart.  The heir place no longer depends on the count.
* **R16** (`Legit3`, `lead3`, `follow3`, `goIn3`).  All signals, marks and moves of leaders are finished while
  everybody is on the semicircle.  With a leader in sight a view with somebody inside is not legal.  Once somebody is
  inside, the only move of a legal view is the dive.
* **R17** (`Apart3`).  General position is read in the plane, from the robots alone: a robot inside is in no
  other column and on no line through two others.  No list of special places, so no count, occurs.
* **R18** (`dive`).  A robot goes inside almost vertically, into a new column nearer than a third of the way to the
  next one.  The place is good for the robot and its mirror image is good for a robot at the mirror place, so
  two highest robots at mirror places may go at once.  This was a long move before.
* **R19** (`slide`).  A shift along the semicircle rises by less than a quarter of the distance to the nearest robot in
  sight.  (The note of #6977 shows that the regions of a shift and of a rise overlapped in the second revision.)
* **R20** (`looseRule3`).  A robot below the ends and off the semicircle never waits for a higher one.  The
  exception `Sole` (R14) is dropped.

**The deadlock of #6979** was a cycle of waits: robot 2 took its view for legal, 3 waited for 2, and 4 for 3.  R20
removes both waits (`dead_no_fixed`).

**The collision of #6977** needs two legal views with robots inside and different counts.  By R16 and R17 a long move is
made only if all robots in sight are on one semicircle, and then there is nobody inside at all (`nobody_inside`).  So of the
three ways named in the task this is none: long moves with somebody inside are abolished.

## Why no two robots should meet (by hand, NOT PROVED as a whole)

* *Two long moves, different ends*: two semicircles, each with nobody inside, have no common place below
  their ends (`long_same_ends`).  This is about **all** pairs of views, whatever the grids and the counts are.
* *Two long moves, same ends*: both see all robots of the circle (`long_sees_circ`), so they have one view up to the
  sign, and the protocol has to give different targets.
* *A short move or a dive, and a long one*: the short one ends at a `Good` place, the long one at a rational point of a
  semicircle whose ends are robots.
* *Two short moves or dives, different columns*: each stays within a third of the gap to the next column (if the next
  one is hidden, the robot that hides it is nearer), so the order of the columns is kept.
* *Two short moves, one column*: the upper one stays or goes up.  The lower one rises by less than a third
  (`rise`) or a quarter (`slide`) of the distance; it goes over the diameter only if nobody is above it up to there, and
  then by less than a third of the room.  A robot lands only if nobody in sight is below it in its column.  A
  robot dives only in a view in general position.
* *A drop of an end* meets no other move, as for the second revision.

## Why some robot moves (by hand; `Waiting revStep3` is STATED ONLY)

Ends not level: a robot next to an end on its level rises, or an end that is not lowest drops.  Level ends, nobody loose:
a lowest robot above rises or lands, or all are on the semicircle and the protocol goes on.  Otherwise let `u` be a
highest loose robot.  If an end is hidden from it, the robot next to `u` that hides it is on the semicircle and sees
both, so it shifts (`Blocks`).  If `u` sees both ends and its view is not legal, it moves (`loose_moves`).  If the view is legal
and a robot is hidden from `u`, take a highest hidden one: the robot next to it on that line has three robots on one line
in its view, so its view is not legal, and it moves.  If nobody is hidden from `u`, nobody is hidden from anybody by
`Apart3`; then a robot whose view is not legal moves, or the highest robot that has to dives, or the state is final.

## Tests (scratch programs, 1500 bits; no proof, and not exact arithmetic)

Two places count as one if they agree to 250 digits; the free choice in `aim` is a random number.
* The known bad starts, 5 schedules each (2 for the slow ones): the starts of #6979 and #6977, the starts with seven, eight
  and twelve robots, CE8, CE9, CE11, `grid_misleads`, the slow starts K = 3 to 6, and flag and flank starts.  All 123 runs
  end separated, in at most 4.8 epochs per robot; the slow ones in at most 2.2.
* Directed search for states in which nobody moves, and for collisions in one step, over all sets of active robots by pairs of
  destinations: about 46000 states with coincidences and hidden robots, 4 to 8 robots, the sign of each frame chosen against
  the rule.  None found.  With the wait of R11 put back the same search finds 45 such states among 7950, so it does see the
  deadlock.  Without `Apart3` it finds none: that R17 is needed is shown by no run, only used in the argument above.
* Every stage statement below, from every state of about 1370 runs with at most 7 robots: no failure.
  Worst case 6.0 epochs per robot for a whole run, and 2.0 for one stage.  Slow schedules, one robot at a time: at most 6.2.
* Two long moves with different ends were not searched for on their own; `long_same_ends` covers them.

## What carries over (by reading, not recompiled for `revStep3`)

* **Codes**, **Counting**, **StageGrid**, **InnerPoint**: whatever is about a `View` and mentions no rule holds for the view
  `chart D` as it stands (numbers, grid, codes, mirror image, `rv_*`, `gridOK_iff`, `pack_rv`, `cmd_rv`, the counting of
  stage 3).  Not needed any more: the inner points (`cand`, `GoodPt`, `innerPt`).  New: that the chart of a mirror image is
  the mirror image of the chart.
* **StageGrid**, **TwoGrid**: `lemma4_of_packFact`, `returnG9_of_facts` hold for any step rule, but their facts have to be
  stated again.  The proofs of `TwoGrid` use the rule only on the full semicircle; `rule3_circle`, `rule3_left`,
  `rule3_right` take the place of `rule2_circle`, `rule2_left`, `rule2_right`.  The gap `Rebuild` of #6980 remains: a start on
  the semicircle may have a robot on a heir place, or show a wrong code by accident; then an end goes inside, and the
  stages 1 and 2 run once more.
* **StageInside**: the sections on sight and colours, `nearest` (used here), `mark_unique`, `side_of_quiet`.  Not:
  `lead_reads_mark`, `stale_mark`, `innerPt_place`.
* **StageSectors**: only the start `stuck` and its views.  **StageStart**: the lists given in `RevisedTwo.lean`; its starts
  are separated in the simulation.
* **Distinct**, **KeepsDistinct**: the facts on ends and drops that mention no rule (`leftTerm_all`, `rightTerm_all`, `lowOf_le`).
* **RevisedTwo**: `free_of_dirs`, `bent_lower`, `rise_good`, `lift_good`, `shift_good`, `col3_between` (used here).  For a drop,
  `endRule_out` and `level_end_stays` with `Leaves3` and the grid of the chart: `endRule3` differs from `endRule` there only.
  `midRule_inside`, `midRule_column`: the same proofs, with `slide` and `dive`.
* **TwoLanding**: the start `dead`, its views and `exists_spot` (used here).  Not: `dead_step`, `dead_run` and what follows.
* **TwoDistinct**: the start and the arithmetic of roots of unity.  Not: `dest_eq` and what follows.
* Stage statements: `Lemma1'` to `Lemma6'` do not carry over word by word, since `NoHeir`, `Grid` and `Legal` name the old places.
  `ReturnG13'` has no counterpart: nobody leaves the inside again.  `KeepsDistinct`, `OneColour`, `Level`, `OneCircle`, `Done`,
  `LeadsTo` are used as they are.

## What remains to be proved

1. `KeepsDistinct revStep3`, two long moves: the targets of `act3` other than those of a dive are on the semicircle below
   its ends; `rule3` in a frame of sign `-1`; then `midRule3_good` and `long_same_ends`.
2. The same for one pair of ends: the protocol gives different targets.
3. The same, a long move and any other: the targets are `RatPt` of the ends that the mover sees.
4. The same, two short moves or dives: the order of the columns, and of the heights in one column.
5. The same, the drops of the ends.
6. The strip in `dive_good` for the radii of `goIn3`: from `warp_low`, since a sorted robot is at least half a grid
   step down in the chart; `4/(5m) + 1/(8m) < 1/k`.
7. `Waiting revStep3`.
8. `Lemma1R revStep3 c`: a linear bound on the drops of the ends.
9. `Lemma3R revStep3 c`: a potential for the climb and the landing, now without an order among the loose robots.
10. `Lemma4R revStep3 c` and `ReturnG9R revStep3 c`: port of `TwoGrid`, and `Rebuild`.
11. `Lemma5R revStep3 c`: the sectors, the marks, and the leaders leave.
12. `Lemma6R revStep3 c`: the dives, the highest first; general position is kept (`dive_good`).
-/

namespace MobilityMatters.Survey.Separation.Opaque.RevisedThree

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Counting
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo

noncomputable section

/-! ## The chart: all grid points at the bottom of the semicircle (R15) -/

section Chart

open Classical

variable {m : ℕ} (D : View m)

/-- The angle from which on the grid points lie: a robot there is nearer to the middle column than
`1 / m` of the radius. -/
def brk (m : ℕ) : ℝ := Real.pi / 2 - Real.pi / (4 * m)

/-- **From the chart to the plane** (R15): the angles up to half a grid step are spread over the arc above
`brk m`, the others are pressed into the arc below it.  Both parts are linear with rational slopes, so
rational multiples of `π` stay so. -/
def warp (t : ℝ) : ℝ :=
  if t ≤ D.alpha / 2 then t * (brk m / (D.alpha / 2))
  else brk m + (t - D.alpha / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - D.alpha / 2))

/-- From the plane to the chart. -/
def unwarp (t : ℝ) : ℝ :=
  if t ≤ brk m then t * (D.alpha / 2 / brk m)
  else D.alpha / 2 + (t - brk m) * ((Real.pi / 2 - D.alpha / 2) / (Real.pi / 2 - brk m))

/-- Move a place of the lower unit semicircle along it: the angle `t` below the diameter becomes `f t`.
All other places stay. -/
def bend (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if OnC z ∧ z.2 < 0 then polar (side z) (f (Real.arcsin (-z.2))) 1 else z

/-- **The view in the chart.**  The stages 3 to 5 read grid points, codes, sectors and marks here, with the
definitions of `Revised.View`. -/
def chart : View m :=
  ⟨bend (unwarp D) D.me, D.seen.image fun o => (bend (unwarp D) o.1, o.2)⟩

variable {D}

theorem brk_bounds (hm : 0 < m) : Real.pi / 4 ≤ brk m ∧ brk m < Real.pi / 2 := by
  have hp := Real.pi_pos
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : Real.pi / (4 * m) ≤ Real.pi / 4 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num); linarith
  have h3 : 0 < Real.pi / (4 * m) := by positivity
  unfold brk; constructor <;> linarith

theorem alpha_bounds (hm : 0 < m) : 0 < D.alpha / 2 ∧ D.alpha / 2 < Real.pi / 2 := by
  have hp := Real.pi_pos
  have h1 : 1 ≤ D.I := by
    unfold View.I View.n
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : (1 : ℝ) ≤ D.I := by exact_mod_cast h1
  unfold View.alpha
  have h3 : Real.pi / (2 * (D.I : ℝ)) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num); linarith
  constructor
  · positivity
  · linarith

theorem warp_unwarp (hm : 0 < m) (t : ℝ) : warp D (unwarp D t) = t := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have b2 : 0 < brk m := by linarith
  unfold unwarp
  split_ifs with h
  · have h1 : t * (D.alpha / 2 / brk m) ≤ D.alpha / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ b2]; nlinarith
    unfold warp
    rw [ite_eq_left h1, mul_assoc, div_mul_div_cancel₀ b2.ne', div_self a0.ne', mul_one]
  · have h2 : 0 < (t - brk m) * ((Real.pi / 2 - D.alpha / 2) / (Real.pi / 2 - brk m)) :=
      mul_pos (by linarith [not_le.1 h]) (div_pos (by linarith) (by linarith))
    unfold warp
    rw [ite_eq_right (by linarith)]
    have h3 : Real.pi / 2 - brk m ≠ 0 := by linarith
    have h4 : Real.pi / 2 - D.alpha / 2 ≠ 0 := by linarith
    rw [add_sub_cancel_left, mul_assoc, div_mul_div_cancel₀ h3, div_self h4]; ring

theorem unwarp_bounds (hm : 0 < m) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.pi / 2) :
    0 < unwarp D t ∧ unwarp D t ≤ Real.pi / 2 ∧ (t < Real.pi / 2 → unwarp D t < Real.pi / 2) := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have b2 : 0 < brk m := by linarith
  unfold unwarp
  split_ifs with h
  · have h2 : t * (D.alpha / 2 / brk m) ≤ D.alpha / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ b2]; nlinarith
    exact ⟨by positivity, by linarith, fun _ => by linarith⟩
  · have h3 : 0 < Real.pi / 2 - brk m := by linarith
    have h4 : 0 < Real.pi / 2 - D.alpha / 2 := by linarith
    have h5 : 0 < t - brk m := by linarith [not_le.1 h]
    have e : (t - brk m) * ((Real.pi / 2 - D.alpha / 2) / (Real.pi / 2 - brk m)) =
        (t - brk m) / (Real.pi / 2 - brk m) * (Real.pi / 2 - D.alpha / 2) := by ring
    have h6 : 0 < (t - brk m) / (Real.pi / 2 - brk m) := div_pos h5 h3
    have h7 : (t - brk m) / (Real.pi / 2 - brk m) ≤ 1 := (div_le_one h3).2 (by linarith)
    rw [e]
    refine ⟨by positivity, by nlinarith, fun h8 => ?_⟩
    have h9 : (t - brk m) / (Real.pi / 2 - brk m) < 1 := (div_lt_one h3).2 (by linarith)
    nlinarith

theorem unwarp_half (hm : 0 < m) : unwarp D (Real.pi / 2) = Real.pi / 2 := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  have h3 : Real.pi / 2 - brk m ≠ 0 := by linarith
  unfold unwarp
  rw [ite_eq_right (not_le.2 b1), mul_div_cancel₀ _ h3]; ring

/-- **The chart loses nothing**: the way back undoes it, on every place. -/
theorem bend_back (hm : 0 < m) (z : ℝ × ℝ) : bend (warp D) (bend (unwarp D) z) = z := by
  by_cases h : OnC z ∧ z.2 < 0
  swap
  · have e : bend (unwarp D) z = z := by unfold bend; rw [ite_eq_right h]
    rw [e]; unfold bend; rw [ite_eq_right h]
  obtain ⟨hC, h0⟩ := h
  have hC' : z.1 ^ 2 + z.2 ^ 2 = 1 := hC
  have hz1 : -z.2 ≤ 1 := by nlinarith [sq_nonneg z.1]
  have t0 : 0 < Real.arcsin (-z.2) := Real.arcsin_pos.2 (by linarith)
  have t1 := Real.arcsin_le_pi_div_two (-z.2)
  have ts : Real.sin (Real.arcsin (-z.2)) = -z.2 := Real.sin_arcsin (by linarith) hz1
  have tc : Real.cos (Real.arcsin (-z.2)) = |z.1| := by
    rw [Real.cos_arcsin, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
  obtain ⟨u0, u1, u2⟩ := unwarp_bounds (D := D) hm t0 t1
  have e : bend (unwarp D) z = polar (side z) (unwarp D (Real.arcsin (-z.2))) 1 := by
    unfold bend; rw [ite_eq_left ⟨hC, h0⟩]
  set t := Real.arcsin (-z.2)
  set u := unwarp D t
  have su : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi u0 (by linarith [Real.pi_pos])
  have hw : warp D u = t := warp_unwarp hm t
  have key : ∀ s : ℝ, side z = s → OnC (polar s u 1) → side (polar s u 1) = s →
      polar s t 1 = z → bend (warp D) (polar s u 1) = z := by
    intro s _ h1 h2 h3
    have h4 : (polar s u 1).2 = -Real.sin u := by simp [polar]
    unfold bend
    rw [ite_eq_left ⟨h1, by rw [h4]; linarith⟩, h2, h4, neg_neg,
      Real.arcsin_sin (by linarith [Real.pi_pos]) u1, hw, h3]
  rw [e]
  by_cases hx : z.1 = 0
  · have hs : side z = 0 := by unfold side; simp [hx]
    have z2 : z.2 = -1 := by rw [hx] at hC'; nlinarith
    have ht : t = Real.pi / 2 := by
      show Real.arcsin (-z.2) = _; rw [z2, neg_neg, Real.arcsin_one]
    have hu : u = Real.pi / 2 := by show unwarp D t = _; rw [ht, unwarp_half hm]
    rw [hs]
    refine key 0 hs ?_ ?_ ?_
    · rw [hu]; simp [OnC, polar]
    · simp [side, polar]
    · rw [ht]; refine Prod.ext ?_ ?_ <;> simp [polar, hx, z2]
  · have ht : t < Real.pi / 2 := lt_of_le_of_ne t1 fun h => by
      rw [h, Real.cos_pi_div_two] at tc; exact hx (abs_eq_zero.1 tc.symm)
    have cu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, u2 ht⟩
    have sq := Real.sin_sq_add_cos_sq u
    rcases lt_or_gt_of_ne hx with h | h
    · have hs : side z = -1 := by unfold side; rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
      rw [hs]
      refine key (-1) hs ?_ ?_ ?_
      · unfold OnC polar; simp only; nlinarith
      · unfold side polar; simp only
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      · refine Prod.ext ?_ ?_ <;> simp only [polar]
        · rw [tc, abs_of_neg h]; ring
        · rw [ts]; ring
    · have hs : side z = 1 := by unfold side; rw [ite_eq_left h]
      rw [hs]
      refine key 1 hs ?_ ?_ ?_
      · unfold OnC polar; simp only; nlinarith
      · unfold side polar; simp only
        rw [ite_eq_left (by linarith)]
      · refine Prod.ext ?_ ?_ <;> simp only [polar]
        · rw [tc, abs_of_pos h]; ring
        · rw [ts]; ring

/-- The chart keeps the number of robots in sight, and so the grid. -/
theorem chart_n (hm : 0 < m) : (chart D).n = D.n := by
  unfold View.n chart
  simp only
  rw [Finset.card_image_of_injective]
  intro o o' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := congrArg (bend (warp D)) h1
  simp only [bend_back hm] at h3
  exact Prod.ext h3 h2

/-- **A place of the chart from half a grid step on is near the middle column**: less than `4 / 5` of
`1 / m` of the radius away. -/
theorem warp_low (hm : 0 < m) {t : ℝ} (h0 : D.alpha / 2 ≤ t) (h1 : t ≤ Real.pi / 2) :
    0 ≤ Real.cos (warp D t) ∧ Real.cos (warp D t) < 4 / 5 / m := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : 0 < Real.pi / 2 - brk m := by linarith
  have h4 : 0 < Real.pi / 2 - D.alpha / 2 := by linarith
  have hw : brk m ≤ warp D t ∧ warp D t ≤ Real.pi / 2 := by
    unfold warp
    split_ifs with h
    · have e : t = D.alpha / 2 := le_antisymm h h0
      have : t * (brk m / (D.alpha / 2)) = brk m := by
        rw [e]; exact mul_div_cancel₀ _ a0.ne'
      rw [this]; exact ⟨le_rfl, b1.le⟩
    · have e : (t - D.alpha / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - D.alpha / 2)) =
          (t - D.alpha / 2) / (Real.pi / 2 - D.alpha / 2) * (Real.pi / 2 - brk m) := by ring
      have h5 : 0 ≤ (t - D.alpha / 2) / (Real.pi / 2 - D.alpha / 2) := div_nonneg (by linarith) h4.le
      have h6 : (t - D.alpha / 2) / (Real.pi / 2 - D.alpha / 2) ≤ 1 := (div_le_one h4).2 (by linarith)
      rw [e]; constructor <;> nlinarith
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hw.2⟩, ?_⟩
  rw [← Real.sin_pi_div_two_sub]
  have h7 : Real.sin (Real.pi / 2 - warp D t) ≤ Real.pi / 2 - warp D t := Real.sin_le (by linarith)
  have h8 : Real.pi / 2 - brk m = Real.pi / 4 / m := by unfold brk; field_simp; ring
  have h9 : Real.pi / 4 / m < 4 / 5 / m := by
    apply div_lt_div_of_pos_right _ hM; linarith [Real.pi_lt_d2]
  linarith

end Chart

/-! ## The stages 3 to 5, in the chart -/

section Circle

open Classical

variable {m : ℕ}

/-- **General position**: a robot inside is in the column of no other robot in sight and on no line through
two of them.  This is read in the plane, not in the chart. -/
def Apart3 (D : View m) : Prop :=
  ∀ z ∈ insert D.me (D.seen.image Prod.fst), ¬ OnC z →
    ∀ q ∈ insert D.me (D.seen.image Prod.fst), q ≠ z → q.1 ≠ z.1 ∧
      ∀ q' ∈ insert D.me (D.seen.image Prod.fst), q' ≠ z → q ≠ q' → ¬ Coll z q q'

variable (E : View m) (g : Prop)

/-- A robot in sight on the semicircle, or the observer, is on a marked slot. -/
def Marked : Prop :=
  (∃ o ∈ E.onW, 0 < E.mark (E.idx o.1)) ∨ (E.MeW ∧ 0 < E.mark (E.idx E.me))

/-- **The end phase** (R16), if there is no leader: somebody is inside, or somebody is marked. -/
def EndState3 : Prop := E.inner.Nonempty ∨ ¬ OnC E.me ∨ Marked E

/-- **A legal view** (R16, R17).  `E` is the view in the chart and `g` general position.  All others are on
their right places, and either there are leaders, all with quiet codes, and nobody is inside, or there is no
leader and it is the end phase. -/
def Legit3 : Prop :=
  E.OthersOK ∧ E.MeOK ∧ g ∧ if E.Arc E.me ∨ E.arcs.Nonempty then
    E.inner = ∅ ∧ OnC E.me ∧ (∀ o ∈ E.arcs, E.Quiet (E.code o.1)) ∧ E.Told else EndState3 E

/-- **Go inside** (R16, R18): the highest robot that has to.  `.jump r` stands for the dive to the
semicircle of radius `r` (`dive`). -/
def goIn3 : Act :=
  if E.MeU ∧ ∀ o ∈ E.U, o.1.2 ≤ E.me.2 then .jump ((E.sect (E.idx E.me) : ℝ) / E.k) else .stay

/-- All others are sorted, and there are two leaders: they tell each other their numbers and leave. -/
def leadTwo3 : Act :=
  if h : ∃ o, o ∈ E.arcs then
    if 2 ≤ E.code h.choose.1 ∧ E.code h.choose.1 ≤ 1 + E.k ∧ E.code E.me = 1 + E.rank h.choose.2 then
      .go (E.leaveTo h.choose (E.code h.choose.1 - 1))
    else .go (E.codePt (side E.me) (1 + E.rank h.choose.2))
  else .stay

/-- A lowest robot of the semicircle shows the mark `v`. -/
def Mark3 (v : ℕ) : Prop :=
  0 < v ∧ ∃ o ∈ E.onW, (∀ o' ∈ E.onW, o.1.2 ≤ o'.1.2) ∧ E.mark (E.idx o.1) = v

/-- All others are sorted, and the observer is the only leader: it reads its number from the lowest robot and
goes to a free slot of its sector, not inside. -/
def leadOne3 : Act :=
  if E.onW.Nonempty ∧ E.Quiet (E.code E.me) then
    if h : ∃ v, Mark3 E v then .go (E.grid (side E.me) (E.freeSlot (side E.me) (Nat.find h))) else .stay
  else .go (E.codePt (ownSide E.me) 1)

/-- **The leader's action.** -/
def lead3 : Act :=
  if E.SameEnds ∧ ¬ E.Quiet (E.code E.me) ∧ E.OthersOK ∧ ∃ o ∈ E.onW, 0 < E.mark (E.idx o.1) then
    .go (cmd2 E E.arcs.Nonempty)
  else if E.arcs.Nonempty ∧ ¬ E.SameEnds then
    if E.SmallerEnd (side E.me) then .go (E.nothing (side E.me))
    else .go (E.grid (side E.me) (E.freeSlot (side E.me) 1))
  else if E.OthersOK then if E.arcs.Nonempty then leadTwo3 E else leadOne3 E
  else .go (cmd2 E E.arcs.Nonempty)

/-- **A robot of the semicircle that sees a leader**: it obeys; or, if it is a lowest one and there is one
leader, it goes to the marked slot of its sector with the leader's number.  It does not go inside. -/
def follow3 : Act :=
  if h : ∃ t, E.Told2 t then
    if E.I < Nat.find h then
      if Nat.find h = E.I + 1 then .go (heirPt E (side E.me)) else .go (heirPt E (-side E.me))
    else .go (E.grid (side E.me) (Nat.find h))
  else if Legit3 E g ∧ E.arcs.card = 1 ∧ ∀ o ∈ E.onW, E.me.2 ≤ o.1.2 then
    if h : ∃ v, ∃ o ∈ E.arcs, E.rank o.2 = v then
      if E.markSlot (E.sect (E.idx E.me)) (Nat.find h) = E.idx E.me ∨
          ∃ o ∈ E.onW, o.1 = E.grid (side E.me) (E.markSlot (E.sect (E.idx E.me)) (Nat.find h)) then .stay
      else .go (E.grid (side E.me) (E.markSlot (E.sect (E.idx E.me)) (Nat.find h)))
    else .stay
  else .stay

/-- The only robot in sight that is not sorted, if it takes the state for the end phase itself. -/
def Skip3 (o : (ℝ × ℝ) × Fin m) : Prop :=
  Marked E ∧ E.inner = ∅ ∧ E.SameEnds ∧ ¬ E.Sorted o ∧ ∀ o' ∈ E.onW, ¬ E.Sorted o' → o' = o

/-- Another robot is as low as the observer. -/
def Tie3 : Prop := ∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 = E.me.2

/-- **A robot of the semicircle that sees no leader.** -/
def unled3 : Act :=
  if Legit3 E g then goIn3 E
  else if ∃ o ∈ E.onW, ¬ Skip3 E o ∧ o.1.2 < E.me.2 then .stay
  else if Tie3 E ∧ ¬ E.SameEnds ∧ ¬ E.SmallerEnd (side E.me) then .stay
  else .go (cmd2 E (Tie3 E ∧ E.SameEnds))

/-- **The stages 3 to 5.**  `.project` stands for the small shift `slide`, `.jump r` for `dive`. -/
def act3 : Act :=
  if E.k ≤ 1 then .stay
  else if HeirIn E then .stay
  else if ¬ E.GridOK then
    if E.pack = .stay ∧ E.Arc E.me ∧ E.code E.me ≠ 0 then .project else E.pack
  else if E.Arc E.me then lead3 E
  else if E.arcs.Nonempty then follow3 E g
  else unled3 E g

variable {E g}

/-- **With somebody inside, nobody makes a long move** (R16): in a legal view the only action other than to
stay is the dive. -/
theorem act3_inner (h : Legit3 E g) (hi : E.inner.Nonempty) : act3 E g = .stay ∨ ∃ r, act3 E g = .jump r := by
  have h1 : ¬ (E.Arc E.me ∨ E.arcs.Nonempty) := fun h' => by
    have := h.2.2.2
    rw [ite_eq_left h'] at this
    exact hi.ne_empty this.1
  obtain ⟨h2, h3⟩ := not_or.1 h1
  unfold act3
  by_cases c1 : E.k ≤ 1
  · rw [ite_eq_left c1]; exact Or.inl rfl
  by_cases c2 : HeirIn E
  · rw [ite_eq_right c1, ite_eq_left c2]; exact Or.inl rfl
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (not_not.2 h.1.1), ite_eq_right h2, ite_eq_right h3]
  unfold unled3 goIn3
  rw [ite_eq_left h]
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

end Circle

/-! ## The new short moves -/

section Moves

open Classical

/-- The place `q` mirrored at the middle column of `a b`. -/
def mir (a b q : P) : P := !₂[2 * midX a b - q 0, q 1]

/-- The step of a shift on the semicircle (R19): at most a third of the way to the next column, and so
small that the robot rises by less than a quarter of the distance to the nearest robot. -/
def slideStep (a b z : P) (S : Finset P) : ℝ :=
  min (horiz z S / 3) (near z S * (a 1 - z 1) / (12 * radius a b))

/-- **A small shift along the semicircle**, upwards (R19): `shift` with a bounded rise. -/
def slide (a b z : P) (S : Finset P) : P :=
  aim S z fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)

/-- The left end of the concentric semicircle with `r` times the radius. -/
def inL (a b : P) (r : ℝ) : P := !₂[midX a b - r * radius a b, a 1]
/-- Its right end. -/
def inR (a b : P) (r : ℝ) : P := !₂[midX a b + r * radius a b, a 1]

/-- The step of a dive for the palette `m`: at most a third of the way to the next column, for the robot
and for its mirror image, and at most `1 / (8 m)` of the radius. -/
def diveStep (m : ℕ) (a b z : P) (W : Finset P) : ℝ :=
  min (min (horiz z W) (horiz (mir a b z) W) / 3) (radius a b / (8 * m))

/-- The places a dive to the semicircle of `r` times the radius may end at. -/
def diveAt (m : ℕ) (a b z : P) (W : Finset P) (r : ℝ) (w : ℝ × ℝ) : P :=
  lower (inL a b r) (inR a b r) (z 0 + away a b z * w.1 * diveStep m a b z W)

/-- A place for a dive that is good for the robot, and whose mirror image is good for a robot at the mirror
image; so two robots at mirror places may go at once. -/
def DiveOK (m : ℕ) (a b z : P) (W : Finset P) (r : ℝ) (w : ℝ × ℝ) : Prop :=
  Good W z (diveAt m a b z W r w) ∧ Good W (mir a b z) (mir a b (diveAt m a b z W r w))

/-- **The dive** (R18): go inside to the semicircle of `r` times the radius, into a new column nearer than a
third of the way to the next one.  So this move, too, keeps the order of the columns. -/
def dive (m : ℕ) (a b z : P) (S : Finset P) (r : ℝ) : P :=
  diveAt m a b z (insert z S) r (chooseTwo (DiveOK m a b z (insert z S) r))

/-- An action of the stages 3 to 5 as a destination.  `D` is the view in the plane; the target of a long move
is given in the chart. -/
def perform3 {m : ℕ} (D : View m) (a b z : P) (S : Finset P) : Act → P
  | .stay => z
  | .project => slide a b z S
  | .jump r => dive m a b z S r
  | .go u => Program.perform a b z S (.go (bend (warp D) u))

end Moves

/-! ## The rule -/

section Rule

open Classical

variable {m : ℕ}

/-- **The end goes inside** (R9), as `RevisedTwo.Leaves`, with the heir place of the chart. -/
def Leaves3 (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) : Prop :=
  a 1 = b 1 ∧ (∀ q ∈ S, q ≠ a → q ≠ b → q 1 < a 1 ∧ OnCirc a b q) ∧ 1 < (viewAt a b z V).k ∧
    ∃ o ∈ (chart (viewAt a b z V)).others, o.1 = heirPt (chart (viewAt a b z V)) s

/-- What an end on the level of another robot does (R10): it stays, or goes inside. -/
def endDest3 (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) : P :=
  if Leaves3 a b z V S s then
    perform3 (viewAt a b z V) a b z S
      (.go ((chart (viewAt a b z V)).grid s (freeIdx (chart (viewAt a b z V)) s)))
  else z

/-- **The rule of a terminal robot**: `endRule` with `endDest3`. -/
def endRule3 (z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∃ q ∈ S, q 1 = z 1 then
    if LeftTerm z S then endDest3 z (rightEnd S) z V S (-1) else endDest3 (leftEnd S) z z V S 1
  else if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∀ q ∈ S, z 1 ≤ q 1 then z
  else if RightTerm z S then dropR (insert z S) (bottom (insert z S))
  else dropL (insert z S) (bottom (insert z S))

/-- The view of the robot at `z` with the ends `a`, `b` is a legal one. -/
def LegalAt (a b z : P) (V : Finset (P × Fin m)) : Prop :=
  Legit3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V))

/-- **On the semicircle**: `circleRule` with the new stages 3 to 5 and the bounded shift. -/
def circleRule3 (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q, ¬ Above a b S q) ∧ ((∀ q, ¬ Loose a b S q) ∨ (Clean a b S ∧ LegalAt a b z V)) then
    perform3 (viewAt a b z V) a b z S (act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)))
  else if Blocks a b z S ∨ RatAngle (viewAt a b z V) then slide a b z S
  else z

/-- **Below the level of the ends, not on the semicircle** (R20): stay in a legal view; otherwise go up at
once.  There is no wait for higher robots, so no cycle of waits. -/
def looseRule3 (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if Clean a b S ∧ InDisc a b z ∧ 1 < (viewAt a b z V).k ∧ LegalAt a b z V then z
  else if ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ a 1 then RevisedTwo.rise z S
  else lift a b z S

/-- **The rule of a robot between the two ends in sight.** -/
def midRule3 (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if ¬ (a 1 = b 1 ∧ a 0 < b 0) then if z 1 = a 1 ∨ z 1 = b 1 then RevisedTwo.rise z S else z
  else if z 1 = a 1 then RevisedTwo.rise z S
  else if a 1 < z 1 then aboveRule a b z S
  else if OnCirc a b z then circleRule3 a b z V S
  else looseRule3 a b z V S

/-- **The rule of the third revision**, on the robot's own position `z` and the coloured positions `V`
in sight. -/
def rule3 (z : P) (V : Finset (P × Fin m)) : P :=
  let S := V.image Prod.fst
  if LeftTerm z S ∨ RightTerm z S then endRule3 z V S
  else midRule3 (leftEnd S) (rightEnd S) z V S

end Rule

/-! ## Equivariance -/

section Equivariance

open Classical

variable {l : ℝ} (hl : 0 < l) (t : P)

theorem mir_tr (a b q : P) : mir (tr l t a) (tr l t b) (tr l t q) = tr l t (mir a b q) := by
  refine P_ext ?_ ?_
  · simp only [mir, midX_tr, tr_zero]; simp; ring
  · simp [mir]

include hl

variable (z a b : P) (S : Finset P)

theorem away_tr : away (tr l t a) (tr l t b) (tr l t z) = away a b z := by
  unfold away; simp only [midX_tr, tr_zero, aff_lt hl]

theorem slideStep_tr : slideStep (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    l * slideStep a b z S := by
  have e : l * near z S * (l * (a 1 - z 1)) / (12 * (l * radius a b)) =
      l * (near z S * (a 1 - z 1) / (12 * radius a b)) := by
    rw [show l * near z S * (l * (a 1 - z 1)) = l * (l * (near z S * (a 1 - z 1))) by ring,
      show 12 * (l * radius a b) = l * (12 * radius a b) by ring, mul_div_mul_left _ _ hl.ne', mul_div_assoc]
  unfold slideStep
  rw [horiz_tr hl, near_tr hl, radius_tr hl, tr_one, tr_one, sub_tr, e, mul_div_assoc,
    mul_min_of_nonneg _ _ hl.le]

theorem slide_tr : slide (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    tr l t (slide a b z S) := by
  unfold slide
  refine aim_tr hl t S z fun w => ?_
  rw [away_tr hl, slideStep_tr hl, tr_zero, ← lower_tr hl]
  congr 1; ring

theorem inL_tr (r : ℝ) : inL (tr l t a) (tr l t b) r = tr l t (inL a b r) := by
  unfold inL
  rw [midX_tr, radius_tr hl]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem inR_tr (r : ℝ) : inR (tr l t a) (tr l t b) r = tr l t (inR a b r) := by
  unfold inR
  rw [midX_tr, radius_tr hl]
  refine P_ext ?_ ?_
  · simp; ring
  · simp

theorem diveStep_tr (m : ℕ) : diveStep m (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    l * diveStep m a b z S := by
  unfold diveStep
  rw [mir_tr, horiz_tr hl, horiz_tr hl, radius_tr hl, ← mul_min_of_nonneg _ _ hl.le, mul_div_assoc,
    mul_div_assoc, ← mul_min_of_nonneg _ _ hl.le]

theorem diveAt_tr (m : ℕ) (r : ℝ) (w : ℝ × ℝ) :
    diveAt m (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) r w = tr l t (diveAt m a b z S r w) := by
  unfold diveAt
  rw [away_tr hl, diveStep_tr hl, inL_tr hl, inR_tr hl, tr_zero, ← lower_tr hl]
  congr 1; ring

theorem dive_tr (m : ℕ) (r : ℝ) : dive m (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) r =
    tr l t (dive m a b z S r) := by
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by
    rw [Finset.image_insert]
  have e : DiveOK m (tr l t a) (tr l t b) (tr l t z) ((insert z S).image (tr l t)) r =
      DiveOK m a b z (insert z S) r := by
    funext w
    unfold DiveOK
    rw [diveAt_tr hl, mir_tr, mir_tr, good_tr hl, good_tr hl]
  unfold dive
  rw [hi, e, diveAt_tr hl]

theorem perform3_tr {m : ℕ} (D : View m) (x : Act) :
    perform3 D (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) x = tr l t (perform3 D a b z S x) := by
  cases x with
  | stay => rfl
  | project => exact slide_tr hl t z a b S
  | jump r => exact dive_tr hl t z a b S m r
  | go u => exact Program.perform_tr hl t z a b S (.go _)

variable {m : ℕ} (V : Finset (P × Fin m))

theorem endDest3_tr (s : ℝ) :
    endDest3 (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) s =
      tr l t (endDest3 a b z V S s) := by
  unfold endDest3 Leaves3
  simp only [viewAt_tr hl, perform3_tr hl, Finset.forall_mem_image, ne_eq, (tr_injective hl t).eq_iff,
    onCirc_tr hl, tr_one, aff_eq hl, aff_lt hl]
  split_ifs <;> rfl

theorem endRule3_tr (hS : S.Nonempty) :
    endRule3 (tr l t z) (V.image (trc l t)) (S.image (tr l t)) = tr l t (endRule3 z V S) := by
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by
    rw [Finset.image_insert]
  have hI : (insert z S).Nonempty := Finset.insert_nonempty _ _
  unfold endRule3
  simp only [hi, leftEnd_tr hl t S hS, rightEnd_tr hl t S hS, endDest3_tr hl, leftTerm_tr hl,
    rightTerm_tr hl, bottom_tr hl t _ hI, dropL_tr hl t _ hI, dropR_tr hl t _ hI, Finset.forall_mem_image,
    Finset.exists_mem_image, tr_zero, tr_one, ne_eq, aff_eq hl, aff_le hl]
  split_ifs <;> rfl

theorem circleRule3_tr :
    circleRule3 (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (circleRule3 a b z V S) := by
  unfold circleRule3 LegalAt
  simp only [no_above hl, no_loose hl, clean_tr hl, blocks_tr hl, viewAt_tr hl, perform3_tr hl,
    slide_tr hl]
  split_ifs <;> rfl

theorem looseRule3_tr :
    looseRule3 (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (looseRule3 a b z V S) := by
  unfold looseRule3 LegalAt
  simp only [clean_tr hl, inDisc_tr hl, viewAt_tr hl, rise_tr2 hl,
    lift_tr hl, Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl, aff_le hl]
  split_ifs <;> rfl

/-- **Equivariance of the rule** under a change of the unit of length and of the origin (p. 3). -/
theorem rule3_tr : rule3 (tr l t z) (V.image (trc l t)) = tr l t (rule3 z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold rule3
  simp only [hS]
  generalize V.image Prod.fst = S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h : LeftTerm z ∅ ∨ RightTerm z ∅ := Or.inl fun q hq => by simp at hq
    have h' : LeftTerm (tr l t z) ∅ ∨ RightTerm (tr l t z) ∅ := Or.inl fun q hq => by simp at hq
    rw [Finset.image_empty, ite_eq_left h, ite_eq_left h']
    simp [endRule3]
  · unfold midRule3
    simp only [leftTerm_tr hl, rightTerm_tr hl, leftEnd_tr hl t S hne, rightEnd_tr hl t S hne,
      endRule3_tr hl t z _ V hne, rise_tr2 hl, aboveRule_tr hl, circleRule3_tr hl, looseRule3_tr hl,
      onCirc_tr hl, tr_zero, tr_one, aff_eq hl, aff_lt hl]
    split_ifs <;> rfl

end Equivariance

/-! ## The program, and its look at the model -/

section Bridge

/-- The rule of the third revision, for every palette. -/
def revisedThree : RuleFn := fun _ => rule3

theorem revisedThree_equivariant : Equivariant revisedThree := fun _ t hl _ z V => rule3_tr hl t z V

/-- **The revised program, third revision**: one program for every number of robots and of colours.  It
reads the palette `m` through the type of the colours (R4). -/
def program3 : ColouredProgram axes_v_opaque.multiplicity.level := programOf revisedThree

/-- **The step of the third revision.** -/
def revStep3 : StepRule := fun _ _ => stepOf revisedThree

/-- **The look at the model**: every admitted run of `program3` is a run of `revStep3`. -/
theorem run_eq_revStep3 (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque program3 w j0)
    (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = revStep3 w.n w.m w.col (e.sched t) (s t) (e.pos t) :=
  run_eq_stepOf revisedThree_equivariant w j0 e he

end Bridge

/-! ## The short moves are good -/

section Existence

open Classical

variable {S : Finset P} {z : P}

/-- Along a curve that meets every line only countably often, all but countably many places are good. -/
theorem good_countable {g : ℝ → P} (hg : Bent g) (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t 0 ≠ z 0)
    (hn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t 0 - z 0| < horiz z S)
    (hf : Flanked S z → ∀ t ∈ Set.Ioo (0 : ℝ) 1, z 1 < g t 1) :
    {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Good S z (g t)}.Countable := by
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
  refine ((h1.union h2).union h3).mono fun t ht => ?_
  obtain ⟨ht, hG⟩ := ht
  by_contra hn'
  simp only [Set.mem_union, not_or] at hn'
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn'
  refine hG ⟨free_of_dirs (hz t ht) (hn t ht) (fun h => hf h t ht) fun e he h => n1 ?_,
    fun q hq h => n2 ?_, fun q hq q' hq' hne h => n3 ?_⟩
  · exact Set.mem_biUnion he ⟨ht, by linarith⟩
  · exact Set.mem_biUnion (show q ∈ (S : Set P) from hq) ⟨ht, by linarith⟩
  · refine Set.mem_biUnion (x := (q, q')) ⟨hq, hq', hne⟩ ⟨ht, ?_⟩
    unfold turn at h
    simp only; linarith

/-- Two countable exceptions leave a number between `0` and `1`. -/
theorem exists_off {B C : Set ℝ} (hB : B.Countable) (hC : C.Countable) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ B ∧ t ∉ C := by
  by_contra h
  push Not at h
  have hc : (Set.Ioo (0 : ℝ) 1).Countable := (hB.union hC).mono fun t ht =>
    or_iff_not_imp_left.2 (h t ht)
  exact not_le_of_gt Cardinal.aleph0_lt_continuum
    ((Cardinal.mk_Ioo_real zero_lt_one).symm.le.trans hc.le_aleph0)

theorem away_cases (a b z : P) : (away a b z = 1 ∧ midX a b ≤ z 0) ∨ (away a b z = -1 ∧ z 0 < midX a b) := by
  unfold away
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, not_lt.1 h⟩

/-- A step away from the middle column goes away from it. -/
theorem away_sq {a b z : P} {d : ℝ} (hd : 0 < d) :
    (z 0 - midX a b) ^ 2 < (z 0 + away a b z * d - midX a b) ^ 2 := by
  rcases away_cases a b z with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith

/-- On the semicircle, below the ends, a robot is strictly between their columns. -/
theorem circ_between {a b : P} (hab : a 0 < b 0) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    a 0 < z 0 ∧ z 0 < b 0 := by
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hsq : 0 < (z 1 - a 1) ^ 2 := by
    have : z 1 - a 1 ≠ 0 := sub_ne_zero.2 hlt.ne
    positivity
  unfold OnCirc midX at hC
  rw [hr] at hC
  constructor <;> by_contra h <;> nlinarith [not_lt.1 h]

theorem radius_pos' {a b : P} (hab : a 0 < b 0) : 0 < radius a b := by
  unfold radius; rw [abs_of_pos (by linarith)]; linarith

theorem slideStep_pos {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hz : z ∉ S) (h1 : a 0 < z 0)
    (hlt : z 1 < a 1) : 0 < slideStep a b z S := by
  have h2 := horiz_pos ⟨a, ha, h1.ne⟩
  have h3 := near_pos ⟨a, ha⟩ hz
  have h4 := radius_pos' hab
  have h5 : 0 < a 1 - z 1 := by linarith
  unfold slideStep
  exact lt_min (by positivity) (by positivity)

/-- **A shift along the semicircle has a good destination** (R19). -/
theorem slide_good {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) : Good S z (slide a b z S) := by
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
  have hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2 ≤ radius a b ^ 2 := fun t ht => by
    obtain ⟨h6, h7⟩ := abs_lt.1 (hn t ht)
    refine sq_le_sq' ?_ ?_ <;> rw [hr] <;> unfold midX <;> linarith
  obtain ⟨t, ht, -, hg⟩ := exists_off Set.countable_empty (good_countable (S := S) (z := z)
    (bent_lower (a := a) (b := b) (x := z 0) (h := away a b z * slideStep a b z S)
      (mul_ne_zero hs0 h4.ne') hin)
    (fun t ht => by simpa [lower] using ⟨ht.1.ne', hs0, h4.ne'⟩)
    (fun t ht => by
      have := hn t ht
      simp only [lower, Matrix.cons_val_zero, add_sub_cancel_left]; linarith)
    fun _ t ht => by
      have h6 := hin t ht
      have h7 := away_sq (a := a) (b := b) (z := z) (mul_pos ht.1 h4)
      rw [show away a b z * (t * slideStep a b z S) = t * (away a b z * slideStep a b z S) by ring] at h7
      have h8 : √(radius a b ^ 2 - (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2) <
          a 1 - z 1 := by
        rw [Real.sqrt_lt' (by linarith)]
        unfold OnCirc at hC; nlinarith
      show z 1 < a 1 - √(radius a b ^ 2 - (z 0 + t * (away a b z * slideStep a b z S) - midX a b) ^ 2)
      linarith)
  have hG : Good S z (lower a b (z 0 + t * (away a b z * slideStep a b z S))) := by
    by_contra h; exact hg ⟨ht, h⟩
  refine aim_good ⟨(t, t ^ 2), unit2_sq ht, ?_⟩
  simp only
  rw [show away a b z * t * slideStep a b z S = t * (away a b z * slideStep a b z S) by ring]
  exact hG

/-- **A shift goes up, by less than a quarter of the distance to the nearest robot in sight** (R19). -/
theorem slide_up {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    z 1 < slide a b z S 1 ∧ slide a b z S 1 < z 1 + near z S / 4 := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have h4 := slideStep_pos hab ha hz h1 hlt
  have hR := radius_pos' hab
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have ha' := horiz_le ha h1.ne
  have hb' := horiz_le hb h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := z)
    fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
  have e' : slide a b z S = lower a b (z 0 + away a b z * (w.1 * slideStep a b z S)) := by
    unfold slide; rw [e]; congr 1; ring
  have d0 : 0 < w.1 * slideStep a b z S := mul_pos w0 h4
  have d1 : w.1 * slideStep a b z S < slideStep a b z S := by nlinarith
  have d2 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  have d3 : slideStep a b z S * (12 * radius a b) ≤ near z S * (a 1 - z 1) := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  generalize w.1 * slideStep a b z S = d at *
  rw [e']
  have h7 := away_sq (a := a) (b := b) (z := z) d0
  have hx : (z 0 + away a b z * d - midX a b) ^ 2 ≤ (z 0 - midX a b) ^ 2 + 3 * radius a b * d ∧
      (z 0 + away a b z * d - midX a b) ^ 2 ≤ radius a b ^ 2 := by
    unfold midX
    rcases away_cases a b z with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> unfold midX at h' <;> rw [hr] <;>
      constructor <;> nlinarith
  have hs := Real.sq_sqrt (sub_nonneg.2 hx.2)
  have hs0 := Real.sqrt_nonneg (radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2)
  show z 1 < a 1 - √(radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2) ∧
    a 1 - √(radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2) < z 1 + near z S / 4
  set q := √(radius a b ^ 2 - (z 0 + away a b z * d - midX a b) ^ 2)
  have hD : 0 < a 1 - z 1 := by linarith
  have hC' : (z 0 - midX a b) ^ 2 + (a 1 - z 1) ^ 2 = radius a b ^ 2 := by
    unfold OnCirc at hC; linarith [hC, sq_nonneg (z 1 - a 1), show (a 1 - z 1) ^ 2 = (z 1 - a 1) ^ 2 by ring]
  have k1 : q < a 1 - z 1 := by nlinarith
  refine ⟨by linarith, ?_⟩
  have k2 : (a 1 - z 1 - q) * (a 1 - z 1) ≤ 3 * radius a b * d := by nlinarith
  have k3 : 3 * radius a b * d < near z S / 4 * (a 1 - z 1) := by nlinarith
  have k4 : a 1 - z 1 - q < near z S / 4 := lt_of_mul_lt_mul_right (k2.trans_lt k3) hD.le
  linarith

theorem mid_in {a b : P} {r : ℝ} : midX (inL a b r) (inR a b r) = midX a b := by
  have h0 : inL a b r 0 = midX a b - r * radius a b := by simp [inL]
  have h1 : inR a b r 0 = midX a b + r * radius a b := by simp [inR]
  have : midX (inL a b r) (inR a b r) = (inL a b r 0 + inR a b r 0) / 2 := rfl
  rw [this, h0, h1]; ring

theorem radius_in {a b : P} {r : ℝ} (h : 0 ≤ r * radius a b) :
    radius (inL a b r) (inR a b r) = r * radius a b := by
  have h0 : inL a b r 0 = midX a b - r * radius a b := by simp [inL]
  have h1 : inR a b r 0 = midX a b + r * radius a b := by simp [inR]
  have : radius (inL a b r) (inR a b r) = |inR a b r 0 - inL a b r 0| / 2 := rfl
  rw [this, h0, h1, abs_of_nonneg (by linarith)]; ring

theorem in_level (a b : P) (r : ℝ) : inL a b r 1 = a 1 := by simp [inL]

/-- The mirror image of a place of a concentric semicircle. -/
theorem mir_lower (a b : P) (r x : ℝ) : mir a b (lower (inL a b r) (inR a b r) x) =
    lower (inL a b r) (inR a b r) (2 * midX a b - x) := by
  unfold mir lower
  rw [mid_in]
  refine P_ext ?_ ?_
  · simp
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (2 * midX a b - x - midX a b) ^ 2 = (x - midX a b) ^ 2 by ring]

/-- **A dive has a good destination, whose mirror image is good, too** (R18), if the column of the robot,
and a strip of `1 / (8 m)` of the radius around it, meets the inner semicircle. -/
theorem dive_good {m : ℕ} (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hin : |z 0 - midX a b| + radius a b / (8 * m) < r * radius a b) :
    DiveOK m a b z (insert z S) r (chooseTwo (DiveOK m a b z (insert z S) r)) := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : 0 < r * radius a b := by positivity
  set W := insert z S
  have hz' : mir a b z 0 = 2 * midX a b - z 0 := by simp [mir]
  have hz1 : mir a b z 1 = z 1 := by simp [mir]
  have p1 : 0 < horiz z W := horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h1.ne⟩
  have p2 : 0 < horiz (mir a b z) W := by
    by_cases h : a 0 = mir a b z 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p3 : 0 < min (horiz z W) (horiz (mir a b z) W) := lt_min p1 p2
  have p4 : 0 < diveStep m a b z W := by unfold diveStep; exact lt_min (by positivity) (by positivity)
  have q1 : diveStep m a b z W ≤ horiz z W / 3 := (min_le_left _ _).trans (by
    linarith [min_le_left (horiz z W) (horiz (mir a b z) W)])
  have q2 : diveStep m a b z W ≤ horiz (mir a b z) W / 3 := (min_le_left _ _).trans (by
    linarith [min_le_right (horiz z W) (horiz (mir a b z) W)])
  have q3 : diveStep m a b z W ≤ radius a b / (8 * m) := min_le_right _ _
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hs0 : away a b z ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  set h := away a b z * diveStep m a b z W with hh
  have h0 : h ≠ 0 := mul_ne_zero hs0 p4.ne'
  have hn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |t * h| < diveStep m a b z W := by
    intro t ht
    rw [hh, abs_mul, abs_mul, hs, one_mul, abs_of_pos ht.1, abs_of_pos p4]
    nlinarith [ht.1, ht.2]
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (z 0 + t * h - midX a b) ^ 2 ≤ (r * radius a b) ^ 2 := fun t ht => by
    obtain ⟨h6, h7⟩ := abs_lt.1 (hn t ht)
    have h8 := le_abs_self (z 0 - midX a b)
    have h9 := neg_abs_le (z 0 - midX a b)
    refine sq_le_sq' ?_ ?_ <;> linarith
  have up : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      z 1 < a 1 - √((r * radius a b) ^ 2 - (z 0 + t * h - midX a b) ^ 2) := fun t ht => by
    have h7 := away_sq (a := a) (b := b) (z := z) (mul_pos ht.1 p4)
    rw [show away a b z * (t * diveStep m a b z W) = t * h by rw [hh]; ring] at h7
    have h9 : (r * radius a b) ^ 2 ≤ radius a b ^ 2 := by
      apply pow_le_pow_left₀ hrR.le; nlinarith
    have h8 : √((r * radius a b) ^ 2 - (z 0 + t * h - midX a b) ^ 2) < a 1 - z 1 := by
      rw [Real.sqrt_lt' (by linarith)]
      unfold OnCirc at hC; nlinarith
    linarith
  have c1 := good_countable (S := W) (z := z) (g := fun t => lower (inL a b r) (inR a b r) (z 0 + t * h))
    (bent_lower h0 fun t ht => by rw [mid_in, radius_in hrR.le]; exact hd t ht)
    (fun t ht => by simpa [lower] using ⟨ht.1.ne', h0⟩)
    (fun t ht => by
      have := hn t ht
      simp only [lower, Matrix.cons_val_zero, add_sub_cancel_left]; linarith)
    (fun _ t ht => by
      simp only [lower, Matrix.cons_val_one, mid_in, radius_in hrR.le, in_level]; exact up t ht)
  have c2 := good_countable (S := W) (z := mir a b z)
    (g := fun t => lower (inL a b r) (inR a b r) (2 * midX a b - z 0 + t * -h))
    (bent_lower (neg_ne_zero.2 h0) fun t ht => by
      rw [mid_in, radius_in hrR.le,
        show 2 * midX a b - z 0 + t * -h - midX a b = -(z 0 + t * h - midX a b) by ring, neg_sq]
      exact hd t ht)
    (fun t ht => by rw [hz']; simpa [lower] using ⟨ht.1.ne', h0⟩)
    (fun t ht => by
      have := hn t ht
      rw [hz']
      simp only [lower, Matrix.cons_val_zero, add_sub_cancel_left, mul_neg, abs_neg]; linarith)
    (fun _ t ht => by
      rw [hz1]
      simp only [lower, Matrix.cons_val_one, mid_in, radius_in hrR.le, in_level]
      rw [show 2 * midX a b - z 0 + t * -h - midX a b = -(z 0 + t * h - midX a b) by ring, neg_sq]
      exact up t ht)
  obtain ⟨t, ht, g1, g2⟩ := exists_off c1 c2
  refine chooseTwo_spec ⟨(t, t ^ 2), unit2_sq ht, ?_⟩
  unfold DiveOK diveAt
  simp only
  rw [mir_lower, show z 0 + away a b z * t * diveStep m a b z W = z 0 + t * h by rw [hh]; ring,
    show 2 * midX a b - (z 0 + t * h) = 2 * midX a b - z 0 + t * -h by ring]
  exact ⟨by by_contra h; exact g1 ⟨ht, h⟩, by by_contra h; exact g2 ⟨ht, h⟩⟩

/-- **A dive goes up**, into a new column nearer than a third of the way to the next one in sight. -/
theorem dive_column {m : ℕ} (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) (r : ℝ) :
    dive m a b z S r 0 ≠ z 0 ∧ |dive m a b z S r 0 - z 0| < horiz z (insert z S) / 3 := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have p1 : 0 < horiz z (insert z S) := horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h1.ne⟩
  have p2 : 0 < horiz (mir a b z) (insert z S) := by
    by_cases h : a 0 = mir a b z 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by
    have := lt_min p1 p2
    unfold diveStep; exact lt_min (by positivity) (by positivity)
  have q1 : diveStep m a b z (insert z S) ≤ horiz z (insert z S) / 3 := (min_le_left _ _).trans (by
    linarith [min_le_left (horiz z (insert z S)) (horiz (mir a b z) (insert z S))])
  obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z S) r)
  set w := chooseTwo (DiveOK m a b z (insert z S) r)
  have e : dive m a b z S r 0 - z 0 = away a b z * (w.1 * diveStep m a b z (insert z S)) := by
    have : dive m a b z S r 0 = z 0 + away a b z * w.1 * diveStep m a b z (insert z S) := by
      simp [dive, diveAt, lower, w]
    rw [this]; ring
  have p5 : 0 < w.1 * diveStep m a b z (insert z S) := mul_pos w0 p4
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have e2 : |dive m a b z S r 0 - z 0| = w.1 * diveStep m a b z (insert z S) := by
    rw [e, abs_mul, hs, one_mul, abs_of_pos p5]
  refine ⟨fun h => ?_, by rw [e2]; nlinarith⟩
  rw [h, sub_self, abs_zero] at e2; linarith

/-- All robots of `S` other than `a`, `b` are on the semicircle over `a b`, below the ends. -/
def AllCirc (a b : P) (S : Finset P) : Prop := ∀ q ∈ S, q = a ∨ q = b ∨ (OnCirc a b q ∧ q 1 < a 1)

/-- **A long move sees all robots on the semicircle** (R16): if the action of `circleRule3` is `.go u`, every
robot in sight other than the ends is on the semicircle, below them. -/
theorem long_circ {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (hab : a 0 < b 0)
    (hA : ∀ q, ¬ Above a b (V.image Prod.fst) q)
    (hL : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V))
    {u : ℝ × ℝ} (hu : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = .go u) :
    AllCirc a b (V.image Prod.fst) := by
  intro q hq
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have h4 : q 1 < a 1 := by by_contra h; exact hA q ⟨hq, h1, h2, not_lt.1 h⟩
  have h5 : ¬ OnCirc a b q := fun h => absurd h4 (not_lt.2 (h3 h))
  rcases hL with hL | ⟨-, hL⟩
  · exact hL q ⟨hq, h1, h2, h4, h5⟩
  have hR := radius_pos' hab
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
  have hC : ¬ OnC (Program.unit a b o.1) := fun h => h5 (by
    unfold OnC Program.unit at h
    simp only at h
    unfold OnCirc
    field_simp at h
    linarith)
  have hneg : (Program.unit a b o.1).2 < 0 := by
    unfold Program.unit; exact div_neg_of_neg_of_pos (by linarith) hR
  have hb : bend (unwarp (viewAt a b z V)) (Program.unit a b o.1) = Program.unit a b o.1 := by
    unfold bend; rw [ite_eq_right fun h => hC h.1]
  have hi : (chart (viewAt a b z V)).inner.Nonempty := by
    refine ⟨(Program.unit a b o.1, o.2), ?_⟩
    have hs : (Program.unit a b o.1, o.2) ∈ (chart (viewAt a b z V)).seen :=
      Finset.mem_image.2 ⟨(Program.unit a b o.1, o.2), Finset.mem_image_of_mem _ ho, by rw [hb]⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hs, ?_, ?_⟩, ?_⟩, hC⟩
    · intro h; rw [show (Program.unit a b o.1, o.2).1 = Program.unit a b o.1 from rfl] at h
      rw [h] at hneg; norm_num [endL] at hneg
    · intro h; rw [show (Program.unit a b o.1, o.2).1 = Program.unit a b o.1 from rfl] at h
      rw [h] at hneg; norm_num [endR] at hneg
    · exact fun h => hC h.1
  rcases act3_inner hL hi with h | ⟨r, h⟩ <;> rw [h] at hu <;> cases hu

/-- **The moves of a robot between the ends in sight**: it stays; or its destination is `Good` (R6); or it
dives (`dive_good`); or it makes a long move, and then sees all others on the semicircle (`AllCirc`). -/
theorem midRule3_good {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst)
    (h1 : a 0 ≤ z 0) (h2 : z 0 ≤ b 0) (hab : a 0 < b 0) :
    midRule3 a b z V (V.image Prod.fst) = z ∨
      Good (V.image Prod.fst) z (midRule3 a b z V (V.image Prod.fst)) ∨
      (OnCirc a b z ∧ z 1 < a 1 ∧ ∃ r, midRule3 a b z V (V.image Prod.fst) =
        dive m a b z (V.image Prod.fst) r) ∨
      (OnCirc a b z ∧ z 1 < a 1 ∧ AllCirc a b (V.image Prod.fst) ∧ ∃ u,
        midRule3 a b z V (V.image Prod.fst) =
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) (.go u)) := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have hR := rise_good hc hz
  unfold midRule3
  by_cases c1 : ¬ (a 1 = b 1 ∧ a 0 < b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (Or.inl hR)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  by_cases c3 : z 1 = a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inl hR)
  rw [ite_eq_right c3]
  by_cases c4 : a 1 < z 1
  · rw [ite_eq_left c4]
    unfold aboveRule
    split_ifs with d1 d2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hR)
    · refine Or.inr (Or.inl (shift_good ha hb (lt_of_le_of_ne h1 fun h => d2 (Or.inl ⟨a, ha, h, c4⟩))
        (lt_of_le_of_ne h2 fun h => d2 (Or.inl ⟨b, hb, h.symm, ?_⟩)) fun h => absurd (Or.inr h) d2))
      rw [← (not_not.1 c1).1]; exact c4
  rw [ite_eq_right c4]
  have hlt : z 1 < a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc a b z
  · rw [ite_eq_left c5]
    have hS := slide_good hab ha hb hz c5 hlt
    unfold circleRule3
    split_ifs with d1 d2
    · cases h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) with
      | stay => exact Or.inl rfl
      | project => exact Or.inr (Or.inl hS)
      | jump r => exact Or.inr (Or.inr (Or.inl ⟨c5, hlt, r, rfl⟩))
      | go u => exact Or.inr (Or.inr (Or.inr ⟨c5, hlt, long_circ V hab d1.1 d1.2 h, u, rfl⟩))
    · exact Or.inr (Or.inl hS)
    · exact Or.inl rfl
  · rw [ite_eq_right c5]
    unfold looseRule3
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inl (lift_good hc hab (not_lt.1 c4)))

/-- **A loose robot whose view is not a legal one goes up at once** (R20): there is no wait for another robot. -/
theorem loose_moves {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (hS : S.Nonempty) (hz : z ∉ S)
    (hl : a 1 = b 1) (hab : a 0 < b 0) (hlt : z 1 < a 1) (hC : ¬ OnCirc a b z)
    (hN : ¬ (Clean a b S ∧ InDisc a b z ∧ 1 < (viewAt a b z V).k ∧ LegalAt a b z V)) :
    z 1 < midRule3 a b z V S 1 := by
  unfold midRule3 looseRule3
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le),
    ite_eq_right hC, ite_eq_right hN]
  split_ifs
  · obtain ⟨w, ⟨-, w0, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]
    have h2 := near_pos hS hz
    have h3 : 0 < w.2 * (near z S / 3) := by positivity
    unfold RevisedTwo.rise; rw [e]
    show z 1 < z 1 + w.2 * (near z S / 3)
    linarith
  · obtain ⟨w, ⟨-, w0, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => !₂[col3 z S w.1, a 1 + w.2 * (room S (a 1) (radius a b) / 3)]
    have h2 := room_pos (S := S) (y := a 1) (radius_pos' hab)
    have h3 : 0 < w.2 * (room S (a 1) (radius a b) / 3) := by positivity
    unfold lift; rw [e]
    show z 1 < a 1 + w.2 * (room S (a 1) (radius a b) / 3)
    linarith

end Existence

/-! ## Two long moves in different views (#6977) -/

section Long

variable {n : ℕ} {p : Config n}

/-- Outside of the open disc over `a b`, or above the level of `a`. -/
def Off (a b q : P) : Prop :=
  q 1 ≤ a 1 → radius a b ^ 2 ≤ (q 0 - midX a b) ^ 2 + (q 1 - a 1) ^ 2

/-- **Nobody is hidden inside**: if a robot of the circle over `p a`, `p b` finds all robots
in sight on this circle, then no robot at all, seen or hidden, is strictly inside and not above the ends.  The
nearest robot that hides such a robot would be inside, too, and in sight. -/
theorem nobody_inside (hp : Function.Injective p) {i a b : Fin n} (hi : OnCirc (p a) (p b) (p i))
    (h : ∀ j, j ≠ i → SeesOpaque p i j → OnCirc (p a) (p b) (p j)) (j : Fin n) :
    Off (p a) (p b) (p j) := by
  intro h1
  by_contra h2
  rw [not_le] at h2
  have hij : j ≠ i := fun e => by rw [e] at h2; exact h2.ne hi
  by_cases hs : SeesOpaque p i j
  · exact h2.ne (h j hij hs)
  obtain ⟨l, hl, -, ⟨t, t0, t1, e0, e1⟩, hl'⟩ := StageInside.nearest hp hs
  have h3 := h l hl hl'
  unfold OnCirc at h3 hi
  rw [e0, e1] at h3
  have k : (p i 0 + t * (p j 0 - p i 0) - midX (p a) (p b)) ^ 2 +
      (p i 1 + t * (p j 1 - p i 1) - p a 1) ^ 2 =
      (1 - t) * ((p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2) +
      t * ((p j 0 - midX (p a) (p b)) ^ 2 + (p j 1 - p a 1) ^ 2) -
      t * (1 - t) * ((p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2) := by ring
  rw [k, hi] at h3
  have k2 : 0 ≤ t * (1 - t) * ((p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2) :=
    mul_nonneg (mul_nonneg t0.le (by linarith)) (by positivity)
  nlinarith

/-- The computation behind `same_ends`: two semicircles with the ends `a0 < b0` on the level `H` and `c0 < d0` on
the level `K`, `H ≤ K`, a common point `(x, y)` below `H`, and the first two ends not inside the second circle. -/
theorem same_ends_real {a0 b0 c0 d0 H K x y : ℝ} (hx0 : a0 < x) (hx1 : x < b0) (hy : y < H) (hle : H ≤ K)
    (h1 : (x - a0) * (x - b0) + (y - H) ^ 2 = 0) (h2 : (x - c0) * (x - d0) + (y - K) ^ 2 = 0)
    (ga : 0 ≤ (a0 - c0) * (a0 - d0) + (H - K) ^ 2) (gb : 0 ≤ (b0 - c0) * (b0 - d0) + (H - K) ^ 2) :
    H = K ∧ a0 + b0 = c0 + d0 ∧ a0 * b0 = c0 * d0 := by
  obtain ⟨A, hA⟩ : ∃ A, A = a0 + b0 - c0 - d0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (H - K) ^ 2 + c0 * d0 - a0 * b0 := ⟨_, rfl⟩
  have fa : 0 ≤ a0 * A + c := by rw [hA, hc]; linarith
  have fb : 0 ≤ b0 * A + c := by rw [hA, hc]; linarith
  have fx : x * A + c + 2 * (K - H) * (H - y) = 0 := by rw [hA, hc]; linarith
  have hm : 0 ≤ x * A + c := by
    have h1 : (b0 - a0) * (x * A + c) = (b0 - x) * (a0 * A + c) + (x - a0) * (b0 * A + c) := by ring
    have h2 : 0 ≤ (b0 - a0) * (x * A + c) := by
      rw [h1]; exact add_nonneg (mul_nonneg (by linarith) fa) (mul_nonneg (by linarith) fb)
    exact nonneg_of_mul_nonneg_right h2 (by linarith)
  have hK : H = K := by
    by_contra h
    have h1 : 0 < K - H := lt_of_le_of_ne (by linarith) fun h' => h (by linarith)
    have h2 : 0 < 2 * (K - H) * (H - y) := mul_pos (by linarith) (by linarith)
    linarith
  have hz : x * A + c = 0 := by rw [hK] at fx; linarith
  have hA0 : A = 0 := by
    rcases lt_trichotomy A 0 with h | h | h
    · have := mul_neg_of_pos_of_neg (sub_pos.2 hx1) h; linarith
    · exact h
    · have := mul_pos (sub_pos.2 hx0) h; linarith
  have hc0 : c = 0 := by rw [hA0] at hz; linarith
  refine ⟨hK, by linarith, ?_⟩
  rw [hK, sub_self] at hc; linarith

/-- One half of `same_ends`: the first two ends are not higher. -/
theorem same_ends_aux {a b a' b' x : P} (hl : a 1 = b 1) (hab : a 0 < b 0) (hl' : a' 1 = b' 1)
    (hab' : a' 0 < b' 0) (hx : OnCirc a b x) (hx1 : x 1 < a 1) (hx' : OnCirc a' b' x)
    (oa : Off a' b' a) (ob : Off a' b' b) (hle : a 1 ≤ a' 1) : a = a' ∧ b = b' := by
  obtain ⟨x0, x1⟩ := circ_between hab hx hx1
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hr' : radius a' b' = (b' 0 - a' 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have ga := oa hle
  have gb := ob (by rw [← hl]; exact hle)
  unfold OnCirc at hx hx'
  rw [hr'] at ga gb hx'
  rw [hr] at hx
  rw [← hl] at gb
  unfold midX at hx hx' ga gb
  obtain ⟨e1, e2, e3⟩ := same_ends_real (c0 := a' 0) (d0 := b' 0) x0 x1 hx1 hle (by linarith) (by linarith)
    (by linarith) (by linarith)
  have e4 : (b 0 - a 0 - (b' 0 - a' 0)) * (b 0 - a 0 + (b' 0 - a' 0)) = 0 := by
    have : (a 0 + b 0) ^ 2 = (a' 0 + b' 0) ^ 2 := by rw [e2]
    linarith
  have e5 : b 0 - a 0 - (b' 0 - a' 0) = 0 := (mul_eq_zero.1 e4).resolve_right (by linarith)
  exact ⟨P_ext (by linarith) e1, P_ext (by linarith) (by linarith)⟩

/-- **Two semicircles with nobody inside have no common point below their ends, unless they are the same.**  Here
`a`, `b` are the ends of one and `a'`, `b'` of the other; as robots, the ends of each are not inside the other. -/
theorem same_ends {a b a' b' x : P} (hl : a 1 = b 1) (hab : a 0 < b 0) (hl' : a' 1 = b' 1)
    (hab' : a' 0 < b' 0) (hx : OnCirc a b x) (hx1 : x 1 < a 1) (hx' : OnCirc a' b' x) (hx1' : x 1 < a' 1)
    (oa : Off a' b' a) (ob : Off a' b' b) (oa' : Off a b a') (ob' : Off a b b') : a = a' ∧ b = b' := by
  rcases le_total (a 1) (a' 1) with h | h
  · exact same_ends_aux hl hab hl' hab' hx hx1 hx' oa ob h
  · obtain ⟨e, e'⟩ := same_ends_aux hl' hab' hl hab hx' hx1' hx oa' ob' h
    exact ⟨e.symm, e'.symm⟩

/-- **Long moves in different views never end at one point** (#6977), for every pair of views with different ends:
two robots `i` and `j`, each on the circle over the ends that it sees, each seeing all others on that circle,
have the same ends if a place `x` below the ends is on both circles.  All targets of long moves to the
semicircle are such places.  Nothing is assumed about the grids, or about the numbers of robots in sight. -/
theorem long_same_ends (hp : Function.Injective p) {i j a b a' b' : Fin n}
    (hl : p a 1 = p b 1) (hab : p a 0 < p b 0) (hl' : p a' 1 = p b' 1) (hab' : p a' 0 < p b' 0)
    (hi : OnCirc (p a) (p b) (p i)) (hj : OnCirc (p a') (p b') (p j))
    (si : ∀ l, l ≠ i → SeesOpaque p i l → OnCirc (p a) (p b) (p l))
    (sj : ∀ l, l ≠ j → SeesOpaque p j l → OnCirc (p a') (p b') (p l)) {x : P}
    (hx : OnCirc (p a) (p b) x) (hx1 : x 1 < p a 1) (hx' : OnCirc (p a') (p b') x) (hx1' : x 1 < p a' 1) :
    a = a' ∧ b = b' := by
  have oi := nobody_inside hp hi si
  have oj := nobody_inside hp hj sj
  obtain ⟨e, e'⟩ := same_ends hl hab hl' hab' hx hx1 hx' hx1' (oj a) (oj b) (oi a') (oi b')
  exact ⟨hp e, hp e'⟩

/-- **And then they see the same robots**: a robot of the circle whose robots in sight are all on this circle sees
every robot that is on the circle.  So two robots with the same ends and long moves have one view up to the
sign of the frame; that the protocol of the stages 3 to 5 then gives them different targets is NOT PROVED here. -/
theorem long_sees_circ (hp : Function.Injective p) {i a b l : Fin n}
    (hi : OnCirc (p a) (p b) (p i)) (si : ∀ j, j ≠ i → SeesOpaque p i j → OnCirc (p a) (p b) (p j))
    (hC : OnCirc (p a) (p b) (p l)) (hli : l ≠ i) : SeesOpaque p i l := by
  by_contra hs
  obtain ⟨j, hj, -, ⟨t, t0, t1, e0, e1⟩, hj'⟩ := StageInside.nearest hp hs
  have h3 := si j hj hj'
  unfold OnCirc at h3 hi hC
  rw [e0, e1] at h3
  have k : (p i 0 + t * (p l 0 - p i 0) - midX (p a) (p b)) ^ 2 +
      (p i 1 + t * (p l 1 - p i 1) - p a 1) ^ 2 =
      (1 - t) * ((p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2) +
      t * ((p l 0 - midX (p a) (p b)) ^ 2 + (p l 1 - p a 1) ^ 2) -
      t * (1 - t) * ((p l 0 - p i 0) ^ 2 + (p l 1 - p i 1) ^ 2) := by ring
  rw [k, hi, hC] at h3
  have k1 : t * (1 - t) ≠ 0 := (mul_pos t0 (by linarith)).ne'
  have k2 : t * (1 - t) * ((p l 0 - p i 0) ^ 2 + (p l 1 - p i 1) ^ 2) = 0 := by linarith
  have k3 := (mul_eq_zero.1 k2).resolve_left k1
  refine hli (hp (P_ext ?_ ?_)) <;> nlinarith [sq_nonneg (p l 0 - p i 0), sq_nonneg (p l 1 - p i 1)]

end Long

/-! ## All robots on the semicircle -/

section OnCircle

open Classical

variable {n m : ℕ} {q : Config n} {a b : Fin n} {col : Fin n → Fin m}

/-- **With all robots on the semicircle and in sight, a robot between the ends performs `act3`.** -/
theorem rule3_circle (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) {i : Fin n} (ha : i ≠ a)
    (hb : i ≠ b) : rule3 (q i) (allOthers q col i) =
      perform3 (viewIn q a b col i) (q a) (q b) (q i) ((allOthers q col i).image Prod.fst) 
        (act3 (chart (viewIn q a b col i)) (Apart3 (viewIn q a b col i))) := by
  have hbt := H.between ha hb
  have hA : q a ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a, ha.symm, rfl⟩
  have hB : q b ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b, hb.symm, rfl⟩
  have h1 : ¬ (LeftTerm (q i) ((allOthers q col i).image Prod.fst) ∨
      RightTerm (q i) ((allOthers q col i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h <;> linarith [hbt.1, h, (h : _)]
    · rcases h _ hB with h | h <;> linarith [hbt.2, h, (h : _)]
  have h2 : ∀ x, ¬ Above (q a) (q b) ((allOthers q col i).image Prod.fst) x := by
    rintro x ⟨hx, h3, h4, h5⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    exact not_lt.2 h5 (H.below j (fun e => h3 (by rw [e])) fun e => h4 (by rw [e])).1
  have h3 : ∀ x, ¬ Loose (q a) (q b) ((allOthers q col i).image Prod.fst) x := by
    rintro x ⟨hx, -, -, -, h5⟩
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    exact h5 (onCirc_of_onC H (hC j))
  have hbl := (H.below i ha hb).1
  unfold rule3 midRule3 circleRule3
  simp only
  rw [(ends H ha hb).1, (ends H ha hb).2, ite_eq_right h1, ite_eq_right (not_not.2 ⟨H.level, H.left⟩),
    ite_eq_right hbl.ne, ite_eq_right (not_lt.2 hbl.le), ite_eq_left (onCirc_of_onC H (hC i)),
    ite_eq_left ⟨h2, Or.inl h3⟩, viewAt_all]

/-- The colours in sight are as many in the chart as in the plane. -/
theorem chart_k (D : View m) : (chart D).k = D.k := by
  unfold View.k chart
  simp only
  rw [Finset.image_image]; rfl

/-- **An end on the level of a robot in sight, alone in its column, stays, or goes inside** (R9, R10). -/
theorem rule3_hold {z : P} {V : Finset (P × Fin m)}
    (hT : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst))
    (hs : (∀ x ∈ V.image Prod.fst, x 0 ≠ z 0) ∧ ∃ x ∈ V.image Prod.fst, x 1 = z 1) :
    rule3 z V = if LeftTerm z (V.image Prod.fst)
      then endDest3 z (rightEnd (V.image Prod.fst)) z V (V.image Prod.fst) (-1)
      else endDest3 (leftEnd (V.image Prod.fst)) z z V (V.image Prod.fst) 1 := by
  unfold rule3 endRule3
  simp only
  rw [ite_eq_left hT, ite_eq_left hs]

/-- **An end stays while no robot in sight is on its heir place** (R9, R10). -/
theorem rule3_left (H : Diam q a b)
    (h : ¬ Leaves3 (q a) (q b) (q a) (allOthers q col a) ((allOthers q col a).image Prod.fst) (-1)) :
    rule3 (q a) (allOthers q col a) = q a := by
  have hlt : ∀ l, l ≠ a → q a 0 < q l 0 := fun l hl => by
    by_cases h : l = b
    · rw [h]; exact H.left
    · exact (H.between hl h).1
  have hB : q b ∈ (allOthers q col a).image Prod.fst := mem_pos.2 ⟨b, H.ne.symm, rfl⟩
  have hL : LeftTerm (q a) ((allOthers q col a).image Prod.fst) := by
    intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact Or.inl (hlt l hl)
  have hE : rightEnd ((allOthers q col a).image Prod.fst) = q b := by
    refine rightEnd_eq hB fun x hx hne => ?_
    obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
    exact (H.between hl fun e => hne (by rw [e])).2
  rw [rule3_hold (Or.inl hL) ⟨fun x hx => ?_, q b, hB, H.level.symm⟩, ite_eq_left hL, hE]
  · unfold endDest3; rw [ite_eq_right h]
  · obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne'

/-- **The right end**, likewise. -/
theorem rule3_right (H : Diam q a b)
    (h : ¬ Leaves3 (q a) (q b) (q b) (allOthers q col b) ((allOthers q col b).image Prod.fst) 1) :
    rule3 (q b) (allOthers q col b) = q b := by
  have hlt : ∀ l, l ≠ b → q l 0 < q b 0 := fun l hl => by
    by_cases h : l = a
    · rw [h]; exact H.left
    · exact (H.between h hl).2
  have hA : q a ∈ (allOthers q col b).image Prod.fst := mem_pos.2 ⟨a, H.ne, rfl⟩
  have hR : RightTerm (q b) ((allOthers q col b).image Prod.fst) := by
    intro x hx; obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact Or.inl (hlt l hl)
  have hL : ¬ LeftTerm (q b) ((allOthers q col b).image Prod.fst) := fun h => by
    rcases h _ hA with h | h <;> linarith [H.left, h, (h : _)]
  have hE : leftEnd ((allOthers q col b).image Prod.fst) = q a := by
    refine leftEnd_eq hA fun x hx hne => ?_
    obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx
    exact (H.between (fun e => hne (by rw [e])) hl).1
  rw [rule3_hold (Or.inr hR) ⟨fun x hx => ?_, q a, hA, H.level⟩, ite_eq_right hL, hE]
  · unfold endDest3; rw [ite_eq_right h]
  · obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne

/-- With one colour, nobody on the semicircle moves (G6). -/
theorem rule3_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (i : Fin n) : rule3 (q i) (allOthers q col i) = q i := by
  have hend : ∀ j, ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) → rule3 (q i) (allOthers q col i) = q i := by
    rintro j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact rule3_left H fun h => absurd h.2.2.1 (not_lt.2 (k_le_one hc _ _ _ _))
    · exact rule3_right H fun h => absurd h.2.2.1 (not_lt.2 (k_le_one hc _ _ _ _))
  by_cases ha : i = a
  · exact hend b (Or.inl ⟨ha, rfl⟩)
  by_cases hb : i = b
  · exact hend a (Or.inr ⟨hb, rfl⟩)
  have hk : (chart (viewIn q a b col i)).k ≤ 1 := by
    rw [chart_k, ← viewAt_all]; exact k_le_one hc _ _ _ i
  rw [rule3_circle H hC ha hb]
  unfold act3
  rw [ite_eq_left hk]
  rfl

/-- One colour, all on the semicircle: no step moves anybody. -/
theorem step3_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (hsee : ∀ i j, i ≠ j → SeesOpaque q i j) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : stepOf revisedThree col σ s q = q := by
  funext i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi, destOf, globalView_all hsee]
    show flip (s i) (rule3 _ _) = q i
    rcases hs i with e | e
    · rw [e]; simp only [flip_one]; exact rule3_oneColour H hC hc i
    · rw [e]
      have h := rule3_oneColour (col := col) (diam_mirror H) (fun j => ?_) hc i
      · rw [h]; exact flip_flip (Or.inr rfl) _
      · rw [unitOf_mirror H j]
        have := hC j
        unfold OnC InnerPoint.refl at *
        simp only; linarith
  · rw [stepOf, ite_eq_right hi]

/-- **Repair G6 for the third revision**: with one colour, distinct robots on the semicircle are in the
final configuration.  The separation part is that of `oneColour_revStep`. -/
theorem oneColour_revStep3 : OneColour revStep3 := by
  intro n m col p htw h1 hp hC
  refine ⟨(oneColour_revStep n m col p htw h1 hp hC).1, fun σ s hs => ?_⟩
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => hC.sees hp hij
  obtain ⟨a, b, H, hC⟩ := hC
  have hc : ∀ i j, col i = col j := fun i j => by
    by_contra h; exact h1 ⟨i, j, h⟩
  exact step3_oneColour H hC hc hsee σ hs

end OnCircle

/-! ## The stages of the third revision, as statements -/

section Statements

/-- No robot is on a heir place of level ends, true or false, for the palette `m`.  As `RevisedTwo.NoHeir`; but in
the chart the heir place is the same for every number of robots in sight, so no count occurs. -/
def NoHeir3 {n : ℕ} (m : ℕ) (p : Config n) : Prop :=
  ∀ a b, Ends p a b → p a 1 = p b 1 →
    ∀ e e', (e = a ∧ e' ≠ a) ∨ (e' = b ∧ e ≠ b) → p e 1 = p e' 1 →
      ∀ i, i ≠ e → i ≠ e' → ∀ s : ℝ, (s = 1 ∨ s = -1) → unitOf p e e' i ≠ polar s (brk m) 1

/-- **The flag of repair G9, third form**: the extreme robots have one colour, and nobody is on a heir place. -/
def SameExt3 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop := SameExt col p ∧ NoHeir3 m p

/-- The flag `f` holds: nothing for `false`, `SameExt3` for `true`. -/
def Flag3 {n m : ℕ} (f : Bool) (col : Fin n → Fin m) (p : Config n) : Prop := f = true → SameExt3 col p

/-- The flag at the start of Lemma 1: for `true`, `SameExt3`, and all robots on one circle. -/
def Start3 {n m : ℕ} (f : Bool) (col : Fin n → Fin m) (p : Config n) : Prop :=
  f = true → SameExt3 col p ∧ OneCircle p

/-- What the robot `i` reads in its own frame with the sign `1`, in the chart. -/
def chartOf {n m : ℕ} (col : Fin n → Fin m) (p : Config n) (i : Fin n) : View m :=
  chart (Revised.viewOf col 1 p i)

/-- **Grid points** (goal of Lemma 4): as `Stages.Grid`, with the grid points of the chart. -/
def Grid3 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∃ a b, Diam p a b ∧ (∀ i, OnC (unitOf p a b i)) ∧ ∀ i, i ≠ a → i ≠ b → (chartOf col p i).GridOK

/-- **The end phase** (goal of Lemma 5): ends of one colour, no leader, and a legal view for every robot between
the ends.  All these robots are on the semicircle, or some are inside already. -/
def Last3 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∃ a b, Diam p a b ∧ col a = col b ∧ ∀ i, i ≠ a → i ≠ b →
    Legit3 (chartOf col p i) (Apart3 (Revised.viewOf col 1 p i)) ∧
      ¬ (chartOf col p i).Arc (chartOf col p i).me ∧ (chartOf col p i).arcs = ∅

/-- **Lemma 1, third form** (p. 16): from any configuration to level ends. -/
def Lemma1R (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c (fun _ _ col p => Start3 f col p)
  (fun _ _ col p => Level p ∧ Flag3 f col p)

/-- **Lemmas 2 and 3, third form** (pp. 18-19): from level ends to the semicircle, or to the end phase. -/
def Lemma3R (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => Level p ∧ Flag3 f col p)
  (fun _ _ col p => (Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p))

/-- **Lemma 4, third form** (p. 20): from the semicircle to the grid points. -/
def Lemma4R (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 f col p)
  (fun _ _ col p => Grid3 col p ∧ Flag3 f col p)

/-- **The return of repair G9, third form**: from the grid points to extreme robots of one colour, all robots on
one circle. -/
def ReturnG9R (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid3 col p) (fun _ _ col p => SameExt3 col p ∧ OneCircle p)

/-- **Lemma 5, third form** (p. 21): from the grid points, with ends of one colour, to the end phase, or at
once to the final configuration. -/
def Lemma5R (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ SameExt3 col p)
  (fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Last3 col p))

/-- **Lemma 6, third form** (p. 22): from the end phase to the concentric semicircles.  There is no way back to
the semicircle, so nothing takes the place of `ReturnG13'`. -/
def Lemma6R (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Last3 col p) (Done St)

/-- **The waiting lemma**: in every state that is not final some robot has a move, whatever the sign of its frame
is.  So there is no deadlock, under any scheduler that activates every robot again and again.  This is a
statement about one state; it bounds no number of epochs. -/
def Waiting (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (p : Config n), Twice col → Function.Injective p → ¬ Done St n m col p →
    ∃ i, ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ j, s j = 1 ∨ s j = -1) → i ∈ σ → St n m col σ s p i ≠ p i

/-- **All statements about the stages of the third revision**, with one constant.  `KeepsDistinct` and `OneColour`
are those of `Stages`.  `Waiting` is no part of it, since the assembly does not use it. -/
structure StageProps3 (St : StepRule) (c : ℕ) : Prop where
  distinct : KeepsDistinct St
  oneColour : OneColour St
  lemma1 : Lemma1R St c
  lemma3 : Lemma3R St c
  lemma4 : Lemma4R St c
  returnG9 : ReturnG9R St c
  lemma5 : Lemma5R St c
  lemma6 : Lemma6R St c

end Statements

/-! ## The assembly -/

section Assembly

variable {St : StepRule} {c : ℕ}

/-- **The stages up to the grid points**, once; or at once to the final configuration. -/
theorem to_grid3 (h : StageProps3 St c) (f : Bool) :
    LeadsTo St (4 * c) (fun _ _ col p => Start3 f col p) fun n m col p =>
      Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ Flag3 f col p) := by
  have e1 : LeadsTo St c (fun _ _ col p => Start3 f col p)
      fun n m col p => Done St n m col p ∨ (Level p ∧ Flag3 f col p) :=
    (h.lemma1 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e2 : LeadsTo St c (fun _ _ col p => Level p ∧ Flag3 f col p)
      fun n m col p => Done St n m col p ∨
        ((Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p)) :=
    (h.lemma3 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St c (fun _ _ col p => (Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p))
      fun n m col p => Done St n m col p ∨ (Circle p ∧ Flag3 f col p) :=
    LeadsTo.or (LeadsTo.of_imp fun _ _ _ _ h => Or.inr h)
      (h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h)
  have e4 : LeadsTo St c (fun _ _ col p => Circle p ∧ Flag3 f col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ Flag3 f col p) := by
    intro n m col σ p hr t T hA hT
    by_cases h2 : TwoColours col
    · obtain ⟨u, h3, h4, h5⟩ := h.lemma4 f n m col σ p hr t T ⟨h2, hA⟩ hT
      exact ⟨u, h3, h4, Or.inr ⟨h2, h5⟩⟩
    · exact ⟨t, le_rfl, hT.le, Or.inl (h.oneColour n m col (p t) hr.twice h2 (hr.inj t) hA.1)⟩
  exact (((e1.trans_or e2).trans_or e3).trans_or e4).mono (by omega)

/-- **From any configuration to the final one in `11 * c * n` epochs.** -/
theorem to_done3 (h : StageProps3 St c) : LeadsTo St (11 * c) (fun _ _ _ _ => True) (Done St) := by
  have e1 : LeadsTo St (4 * c) (fun _ _ _ _ => True)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p) :=
    (to_grid3 h false).imp (fun _ _ _ _ _ h => by cases h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1⟩
  have e2 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      fun n m col p => Done St n m col p ∨ (SameExt3 col p ∧ OneCircle p) :=
    h.returnG9.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St (4 * c) (fun _ _ col p => SameExt3 col p ∧ OneCircle p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ SameExt3 col p) :=
    (to_grid3 h true).imp (fun _ _ _ _ h _ => h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1, h.2.2 rfl⟩
  have e5 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Last3 col p)
      fun n m col p => Done St n m col p ∨ Done St n m col p :=
    h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h
  exact ((((e1.trans_or e2).trans_or e3).trans_or h.lemma5).trans_or e5).mono (by omega) |>.imp
    (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id

/-- **The assembly**, for any step rule: the statements about the stages give, in every abstract run from a
well-formed start, a stationary separated configuration after `11 * c * n` epochs. -/
theorem holdsFrom_of_stages3 (h : StageProps3 St c) (w : model_v_opaque.World)
    (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ) (p : ℕ → Config w.1.n)
    (hσ : IsSSync σ) (hs : ∀ t i, s t i = 1 ∨ s t i = -1) (h0 : p 0 = w.1.start)
    (hp : ∀ t, p (t + 1) = St w.1.n w.1.m w.1.col (σ t) (s t) (p t)) (T : ℕ)
    (hT : EpochsBetween σ (11 * c * w.1.n) 0 T) : opaqueGoal.holdsFrom w.1.col p T := by
  obtain ⟨-, hinj, htw⟩ := w.2
  have hr : Run St w.1.col σ p := by
    refine ⟨htw, hσ, fun t => ?_, fun t => ⟨s t, hs t, hp t⟩⟩
    induction t with
    | zero => rw [h0]; exact hinj
    | succ t ih => rw [hp t]; exact h.distinct _ _ _ htw _ _ _ (hs t) ih
  obtain ⟨u, -, huT, hsep, hfix⟩ := to_done3 h _ _ _ σ p hr 0 T trivial hT
  refine holdsFrom_monotone w.1.col p huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- **The assembly for the third revision**: the statements about its stages give `Theorem1`.  The hypothesis
is proved nowhere here; `oneColour_revStep3` proves one of its eight parts. -/
theorem theorem1_of_stages3 (h : StageProps3 revStep3 c) : Theorem1 :=
  theorem1_of_rule revisedThree_equivariant (11 * c) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_of_stages3 h w σ s p hσ hs h0 hp T hT

/-- Sanity: the hypotheses of the statements can hold: two robots on one level and staying there are a run
of the third revision, with level ends, the flag, and on one circle. -/
theorem pair_run3 : Level pair ∧ SameExt3 (fun _ => (0 : Fin 1)) pair ∧ OneCircle pair ∧
    Run revStep3 (fun _ => (0 : Fin 1)) (fun _ => Set.univ) fun _ => pair := by
  obtain ⟨hC, hr⟩ := pair_run
  have hE : Ends pair 0 1 := ⟨by simp [pair], fun i h0 h1 => by
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1⟩
  refine ⟨⟨0, 1, hE, by simp [pair]⟩, ⟨⟨0, 1, hE.1, rfl, hE.2⟩, ?_⟩, ⟨!₂[0, 0], 1, ?_⟩, hr.twice, hr.ssync, hr.inj,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩⟩
  · intro a b _ _ e e' he _ i h1 h2
    have h3 : e ≠ e' := by
      rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact h.symm
      · exact h
    exfalso; omega
  · intro i; fin_cases i <;> simp [pair]
  · exact ((oneColour_revStep3 2 1 _ pair hr.twice (fun ⟨_, _, h⟩ => h rfl) (hr.inj 0) hC).2 _ _
      fun _ => Or.inl rfl).symm

end Assembly

/-! ## The start of #6979 is no deadlock of the third revision -/

section Dead

open Classical

open MobilityMatters.Survey.Separation.Opaque.TwoLanding

variable {A B : P}

/-- **Robot `3` of the start of #6979 moves**, whatever the sign of its frame is: it sees robot `4` outside of the
disc, so its view is not legal, and it does not wait for robot `2`. -/
theorem dead_moves (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    destOf revisedThree deadCol s (dead A B) 3 ≠ dead A B 3 := by
  obtain ⟨-, -, -, -, s30, s34, -⟩ := sees_flat H
  have h0 : (3 : Fin 5) ≠ 0 := by decide
  have h1 : (3 : Fin 5) ≠ 1 := by decide
  obtain ⟨mL, mR⟩ := ends_sight hs h0.symm h1.symm s30 (sees_right H).1
  obtain ⟨⟨z1, z2⟩, z3⟩ := flip_low H hs h0 h1
  have hC : ¬ OnCirc L0 R0 (Program.flip s (dead A B 3)) := fun h => by
    rw [onCirc_LR, flip_norm hs] at h; exact dead_off H h0 h1 h
  have hT : ¬ (LeftTerm (Program.flip s (dead A B 3)) (sight s A B 3) ∨
      RightTerm (Program.flip s (dead A B 3)) (sight s A B 3)) := by
    rintro (h | h)
    · rcases h _ mL with h | ⟨h, -⟩ <;> rw [l00] at h <;> linarith
    · rcases h _ mR with h | ⟨h, -⟩ <;> rw [r00] at h <;> linarith
  have hN : ¬ Clean L0 R0 (sight s A B 3) := fun h => by
    have h4 := h.2 _ (loose_sight H hs (j := 4) (by decide) (by decide) (by decide) s34)
    rw [inDisc_LR, flip_norm hs] at h4
    linarith [dead_out H]
  have hz : Program.flip s (dead A B 3) ∉ sight s A B 3 := fun h => by
    obtain ⟨j, hj, -, e⟩ := mem_sight.1 h
    have := congrArg (Program.flip s) e
    rw [flip_flip hs, flip_flip hs] at this
    exact hj (dead_injective H this)
  have hr : rule3 (Program.flip s (dead A B 3)) (seenBy deadCol s (dead A B) 3) =
      midRule3 L0 R0 (Program.flip s (dead A B 3)) (seenBy deadCol s (dead A B) 3) (sight s A B 3) := by
    show (if LeftTerm _ (sight s A B 3) ∨ RightTerm _ (sight s A B 3) then _ else
      midRule3 (leftEnd (sight s A B 3)) (rightEnd (sight s A B 3)) _ _ (sight s A B 3)) = _
    rw [ite_eq_right hT, left_sight H hs mL, right_sight H hs mR]
  have up := loose_moves (seenBy deadCol s (dead A B) 3) ⟨_, mL⟩ hz (by rw [l01, r01])
    (by rw [l00, r00]; norm_num) (by rw [l01]; exact z3) hC fun h => hN h.1
  intro e
  have e1 : Program.flip s (rule3 (Program.flip s (dead A B 3)) (seenBy deadCol s (dead A B) 3)) =
      dead A B 3 := e
  have e2 := congrArg (Program.flip s) e1
  rw [flip_flip hs, hr] at e2
  rw [e2] at up
  exact lt_irrefl _ up

/-- **The deadlock of #6979 is gone**: no step in which robot `3` is active leaves this start unchanged.  Compare
`TwoLanding.dead_step`, for the second revision. -/
theorem dead_no_fixed (H : Spot A B) {σ : Set (Fin 5)} (hσ : (3 : Fin 5) ∈ σ) {s : Fin 5 → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep3 5 2 deadCol σ s (dead A B) ≠ dead A B := by
  intro h
  have h3 : stepOf revisedThree deadCol σ s (dead A B) 3 = dead A B 3 := congrFun h 3
  rw [stepOf, ite_eq_left hσ] at h3
  exact dead_moves H (hs 3) h3

end Dead

end

end MobilityMatters.Survey.Separation.Opaque.RevisedThree
