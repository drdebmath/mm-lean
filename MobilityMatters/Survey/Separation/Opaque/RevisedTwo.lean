module

public import Mathlib.Analysis.Real.Cardinality
public import MobilityMatters.Survey.Separation.Opaque.Stages

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the revised program, second revision (R6 to R14)

Hub task #6899, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read).  The revised program of `Opaque/Revised.lean` (repairs G1 to G14, R1 to R5) does not separate every
start: two robots can meet (`not_keepsDistinct_revStep`), and it has fixed points that are not separated
(`not_lemma5_revStep`, `not_lemma1_revStep`).  This file defines one new rule, `rule2`, proves that it is
equivariant and leads back to the engine, states what each stage has to achieve, and proves that these
statements give Theorem 1.  It is **our** revised program, never the algorithm as printed.  **No lemma of
the paper, not Theorem 1 and not the survey's row is proved here.**

| source | Lean name | status |
|---|---|---|
| stages 1 and 2, pp. 7-10, changed | `endRule`, `aboveRule`, `looseRule`, `circleRule` | DEFINED |
| stages 3 to 5, pp. 10-15, changed | `act2` | DEFINED |
| the rule, the program and its step | `rule2`, `program2`, `revStep2` | DEFINED |
| p. 3, no common unit or origin | `rule2_tr`, `revisedTwo_equivariant` | PROVED, hypothesis: the unit is positive |
| the look at the model: a run of the engine is a run of `revStep2` | `run_eq_revStep2` | PROVED, hypothesis: the run is admitted |
| a short move has a good destination (R6) | `rise_good`, `lift_good`, `shift_good` | PROVED, hypotheses: a robot in sight in another column; for `rise_good` the observer's place is free; for `lift_good` the ends are in order and the observer is not above them; for `shift_good` the ends are in sight, the observer is strictly between their columns and, if it is flanked, on the semicircle |
| every short move that the rule makes between the ends in sight is good | `midRule_good` | PROVED, hypotheses: the ends are in sight and in order, the observer's place is free and between their columns or in one of them |
| in one step, an end of level ends does not drop (compare Claim 2, p. 17) | `level_end_stays` | PROVED, hypotheses: `Ends`, one level, a sign `1` or `-1`; it stays, or goes inside: which end, which side and where to are stated |
| a drop goes outwards and down | `endRule_out` | PROVED, hypothesis: the observer is a terminal robot |
| a short move between the ends stays between their columns | `midRule_inside` | PROVED, hypotheses: the ends are in sight, the observer is strictly between their columns; long moves are the other case |
| in the column of an end, a robot over the end stays or goes up | `midRule_column` | PROVED, hypotheses: the ends are in sight, the observer's place is free |
| on the semicircle, a robot between the ends performs `act2` | `rule2_circle` | PROVED, hypotheses: `Diam`, all on the semicircle, the view is the one with all robots in sight |
| which end goes inside, when and where to (R9, R10) | `rule2_left`, `rule2_right` | PROVED, hypotheses: `Diam`, the view is the one with all robots in sight |
| repair G6, one colour stops on the semicircle | `oneColour_revStep2` | PROVED |
| the stages together, `11 c n` epochs | `to_done2`, `holdsFrom_of_stages2` | PROVED from `StageProps2 St c` |
| the stages give Theorem 1 | `theorem1_of_stages2` | PROVED (the implication only), hypothesis: `StageProps2 revStep2 c` |
| "without collision", p. 23 | `Stages.KeepsDistinct revStep2` | NOT PROVED |
| Lemma 1, p. 16 | `Lemma1'` | STATED ONLY |
| Lemmas 2 and 3, pp. 18-19 | `Lemma3'` | STATED ONLY |
| Lemma 4, p. 20 | `Lemma4'` | STATED ONLY |
| repair G9 | `ReturnG9'` | STATED ONLY |
| Lemma 5, p. 21 | `Lemma5'` | STATED ONLY |
| repair G13 | `ReturnG13'` | STATED ONLY |
| Lemma 6, p. 22 | `Lemma6'` | STATED ONLY |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The changes

R6 to R9 were proposed with the findings.  **They do not suffice** (scratch computation, 60 digits, no proof):
two leaders in one half that do not see each other both go to the point "nothing" (CE11: ends `(-1, 0)`,
`(1, 0)`, palette 2, colours `0, 1, 0, 1, 0`, two robots at the code points 5 and 9 of the right half, and the
fifth half way between them).  So the change is wider.

* **R6** (`Good`, `aim`).  Every short move, every landing and every shift goes to a new column, nearer than
  a third of the way to the next one, and to no *rational point* of a semicircle whose ends may be hidden
  behind robots in sight.  All long moves on or into a semicircle end at rational points.  If robots in
  sight are on both sides of the observer on its own level (`Flanked`), the hidden ends may be anywhere on
  this level, and no lower place is safe.  So a flanked robot rises instead of landing, and a shift goes
  away from the middle, hence up.
* **R7** (`task2`, `lead2`).  Once all robots are in their sectors, and before it says so, a leader sends
  the robots on marked slots to plain ones.  Not earlier: two leaders could give one command.
* **R8** (`Skip2`).  A robot is also skipped in the election if it is itself the marked one.
* **R9** (`heirPt`, `follow2`, `Leaves`).  **No robot jumps out to become an end.**  It goes to the heir
  place, half a grid step from the end; then all wait, and that end goes to a free grid point inside.
* **R10** (`endRule`).  An end stays if a robot in sight is on its level and none is in its column.  The
  triangle of the paper is not tested.
* **R11** (`looseRule`, `aboveRule`).  A robot below the ends and off the semicircle goes over the diameter,
  the highest first.  Robots land from above only, the lowest first, when nobody below is off the semicircle.
* **R12** (`circleRule`).  Long moves only if all in sight are on the semicircle, or in a legal view.  Else a
  robot on a rational point shifts a little along the semicircle.
* **R13** (`Blocks`).  So does a robot that hides a robot outside from an end.
* **R14** (`Sole`).  A single robot on a wrong place inside does not keep the others waiting.

**Numbers.**  The coordinator's note of 24 Dec 2026 on #6898 uses R10 and R11 for two other suggestions.  Its
R10 (repair G8 with several robots on the line between the ends) is here R10 with R11 and R13: an end does
not test the triangle, and a robot below goes over the diameter whether or not it sees somebody outside.
Its R11 (no short move ends on the level of an end in sight) is the level clause of `Good`.

The open cases of the brief: no robot inside moves while `z` lands (R11), and long moves are made only as
in R12, so a hidden robot and a hidden diameter matter only through R6.  That this excludes all collisions
is argued by hand and tested, NOT PROVED.

## Tests (scratch simulation, no proof): `ownscratch/lane3/t6899`

The Python text (`v3/r2.py`) was translated by hand.  The runs are **not exact arithmetic**: 1500 bits,
equality up to `10 ^ -30` or less, pseudo-random numbers for the generic choice, and for `RatAngle` only the
special places for fewer than 16 robots.  In the one-round tests marked (G) each chosen destination was
tested for `Good`: levels, lines, all pairs of hidden ends (solved for their level, so all `c`, `d`), and
the grid and heir places and the codes for the first grid points, on the semicircle and on the concentric
ones, for all counts up to `n`; not the inner places of `View.cand`.
All changes together, no collision, no fixed point that is not separated, no run that did not end:

* the starts of the findings (`seven`, `eight`, `twelve` of #6898, CE8, CE9 (`stuck`), CE11, `grid_misleads`,
  the slow starts with `K = 3, ..., 6`): 71 runs, at most 5.2 epochs per robot, 4.4 on the
  slow ones;
* (G) **flanked robots**, coordinates rational or in `ℚ(√2)`, `ℚ(√3)`, about 290 starts, each followed by one round
  with any set of active robots.  All flanked robots went up or stayed, and all destinations were good.  Two
  of the starts, with the flanked robot at `(0, 0)`:
  `(-1, 0), (1, 0), (-1/10, 0), (1/10, 0), (0, 0), (-3/10, -2/5), (3/10, -2/5), (-3/5, -4/5), (3/5, -4/5)`, where it
  takes the robots at `(∓3/10, -2/5)` for the ends, and
  `(-3, 0), (6, 0), (-1/2, 0), (1/2, 0), (0, 0), (2 - 2√2, 2), (2 + 2√2, 2)`, where it is on the semicircle of the last two.
  The rule before this repair moves it down in both (in the second for one sign);
* (G) one round with coincidences made on purpose, any set of active robots, `n ≤ 12`: about 13 000 starts;
  without (G), with a hidden robot or false ends about 3 100, on a small lattice about 124 000;
* runs with a schedule that wastes activations, a climb to slow starts, starts in one column: at most 6.3
  epochs per robot;
* the statements below in their first form, with every configuration of 426 runs as a start, `n ≤ 7`: none failed,
  `c = 3`; for the corrected ones see "The statements".

Longer searches before the repair for flanked robots (`n ≤ 12`, at most 6.4 epochs per robot) found nothing
either.  With 200 bits, random fractions and ten robots in one column some runs stopped; with 1500 bits the
same starts all separate, so this was rounding.  The worst number of epochs per robot grows slowly with
`n` in the tests; that it is bounded is NOT PROVED.

## How often an end drops

* **From level ends, in one step: not at all.**  An end of a `Level` configuration sees a robot on its level,
  whoever is hidden, so it stays, or goes inside to `innerDest` (`level_end_stays`, PROVED for one step).  By hand,
  NOT PROVED: the other robots stay strictly between the ends (short moves: `midRule_inside`), so the ends stay
  level until one goes inside.  So Claim 2 (p. 17, the bottom line changes at most once; it is about the
  printed rule) is not needed while no end goes inside.  Landings of robots that misread the ends may lower
  the bottom here, but no end follows them.
* **Before that: OPEN.**  For `Lemma1'` a bound `c n` on the drops, or on the epochs, is not known.  Claim 2 does
  not carry over, for the reason just given.  Worst case in the tests: one robot dropped 3 times in a run;
  4 drops of all robots together in the climb for many drops (`n = 6` and `10`); no drop from level ends.
* **OPEN in `Lemma3'` for the flag `false`**: an end that sees only robots of the semicircle, with a robot on the
  heir place, goes inside although somebody outside may be hidden from it.  Then the ends are no longer
  level and may drop again.  How often this can happen is not bounded here; the tests of `Lemma3'` did not fail.

## A drop meets no other move of the same round

A drop has no `aim` and need not be `Good`, so `midRule_good` says nothing about it.  It is safe by its column.
Let `z` be the left end that drops; the right end is the mirror image.  `z` sees that it is a terminal robot, and
this is then true for all robots (`Distinct.leftTerm_all`): `z` is the lowest robot of the leftmost column.
By `endRule_out` it goes to its own column or further out, and not above its old level.

* A robot that is not in the column of a true end is strictly between the ends that it sees, and so stays strictly
  between their columns: for short moves `midRule_inside`, whatever the sign; a long move goes to a point of the
  closed half disc over these ends that is not an end.  So it is strictly inside the column of `z`.
* A robot in the column of `z` is above `z`.  It stays or goes up (`midRule_column`), so it ends above the old level
  of `z`.  This matters, since a rise in the mirrored frame leaves the column outwards.
* The other end goes outwards on its side, stays, or goes inside by a long move.  If all robots are in one column,
  only the lowest one is an end.

The three lemmas are PROVED for one view; the argument that joins the views of two robots is by hand, NOT PROVED.
Test (scratch, 1500 bits): about 120 000 starts with a drop, `n ≤ 10`, among them crowded columns of the ends and
true ends hidden behind false ones, so that others make long moves; each drop was compared with every other
destination for both signs, hence for every set of active robots.  The three items above held in all of them.

## The statements, compared with `Stages`

`KeepsDistinct` and `OneColour` are used unchanged.  `Level` replaces `Tri` and `Under` (R10, R11), so
Lemmas 2 and 3 are one statement.  The flag `SameExt2` also says that nobody is on a heir place: such a
robot, perhaps from the start, still changes an end.  `ReturnG9'` allows this one wrong heir.  `Sectors2` asks
that marks and codes are right for the present leaders; stale marks go through `ReturnG13'`.

**Three corrections of the flag** (the rule is unchanged).  With the earlier forms of the statements the
flag could be lost (scratch simulation, not in Lean), and came back only through the later stages:

* `Lemma1'`: ends not level, so nothing was asked of heir places.  Colours `0, 0, 1, 1`, robots at `(-1/2, 1/2)`,
  `(1, 0)`, `h = (cos (π/64), -sin (π/64))` and `d`, a third of the way from the first one to `h`, which `d` hides
  from it.  Robot 1 drops to `(-1, 0)`: the ends are level and `h` is on the heir place.  Then `d` lands, robot 2
  goes inside, and the ends have the colours `0` and `1`.  Now the start with the flag is on one circle (`Flag1`),
  and `ReturnG9'` has to reach such a configuration: there all robots are on the semicircle when an end goes inside.
* `Lemma3'`: `NoHeir` was about the grid of `n` robots only.  Colours `0, 0, 1, 1, 1`, robots at `(-1, 0)`, `(1, 0)`,
  `h`, `(3/5, -4/5)` and `(2/5, -6/5)`.  The fourth hides the fifth from the second, which counts four robots, finds
  `h` on the heir place and goes inside.  Now `NoHeir` is about all numbers `k ≤ n`, except on the semicircle.
* `Lemma3'` again: `NoHeir` was about the true ends only.  Colours `0, 0, 0, 1, 1`, robots at `(-1, 0)`, `(3, 0)`,
  `(1, 0)`, `h = (-cos (π/64), -sin (π/64))` and `(0, -1)`, only robot 1 active, sign `1`.  Robot 3 hides robot 2 from
  robot 1, which takes robot 3 for the other end, finds `h` on the heir place and goes inside, to about
  `(-0.995185, -0.098017)`.  The extreme robots are then `h` and robot 2, of two colours.  Now `NoHeir` is also
  about a true end with any other robot on its level, and excludes this start.  On the semicircle no third robot
  is on the level of the ends, so `ReturnG9'`, `Lemma5'` and `ReturnG13'` do not change by this.

Tests of the present form, all with the flag: `Lemma3'` from about 29 000 starts with one or two more robots on the
level of the ends and a robot on or next to a heir place of a false pair (`n ≤ 9`), and from 10 000 with hidden robots
and places of wrong grids (`n ≤ 7`); `Lemma1'` from 26 000 starts on one circle and `ReturnG9'` from 12 000 (`n ≤ 7`).  The
goal was always reached, after at most 1.4 epochs per robot.  In the runs of the first two lemmas the extreme robots
never lost their one colour, and in those of `Lemma3'` no end went inside and `NoHeir` held as long as the ends were
level.  Of 17 000 more starts that only the form before admits, an end goes inside at once in about 350.

There is no run with `n = 0`: `IsSSync` asks for a nonempty set of active robots in each round.  So `Lemma1'` is not
false for that reason.

## What carries over (by reading, not recompiled for `revStep2`)

* **StageGrid**: all lemmas on the numbers, the grid, the codes and the mirror image (`I_pos` to `refl_codePt`);
  the counting of stage 3 (`Semi` to `late_epoch`); the views `rv_*`, `gridOK_iff`, `pack_rv`; `task_rv`,
  `canCmd_rv`, `keep_rv`, `cmd_rv`, since `task2` is `View.task` for ends of two colours.  `lemma4_of_packFact` and
  `returnG9_of_facts` hold for any step rule, but `PackFact` and `G9Facts` have to be restated (heir, shift,
  no jump).  Not: `packFact_revStep`, `lemma4_revStep`, `g9Facts_revStep`, `follow_jump`, `jump_out`, `dest_rv`,
  `round_rv`, `new_command`, `grid_misleads`.
* **StageInside**: all of the sections on sight and colours (`nearest` to `viewOf_all`, `mem_seen` to `rank_eq`),
  `mark_unique`, `innerPt_place`, `side_of_quiet`.  `lead_reads_mark` is about `View.act`; it has to be redone for
  `act2`, where the quiet leader still uses `View.lead`.  `stale_mark` is about `revStep` and has to be redone.
* **StageSectors**: the start `stuck` and its views (`al` to `other_not_endState`).  Not: `two_act`, `other_act`,
  `vw_stay`, `stuck_step`, `not_lemma5_revStep` and what follows; in the simulation `stuck` is separated.

* **StageStart** (about `Revised.rule`).  Carry over, since no rule occurs in them: `pt`, `conf`, `Blk`, `Vis`, `mir`,
  `pt_zero`, `pt_one`, `pt_inj`, `conf_injective`, `sees_iff`, `flip_conf`, `shows_local`; `Shows` with `Shows.all`, `Shows.ex`;
  `Disc`, `LeftT`, `RightT` with `disc_iff`, `leftT_iff`, `rightT_iff`, `leftEnd_pt`, `rightEnd_pt`; `lowOf_eq`, `highOf_eq`; `turnZ`,
  `circZ`; `not_tri`, `diam_facts`, `not_under`, `Legal.under`; `one`, `one_twice`, `all_ssync`; the facts on the
  configurations: `sevenC_injective`, `eightC_injective`, `twelveC_injective` and those of the later ones, `seven_not_tri`,
  `seven_not_separated`, `sevenWorld_wellFormed`, `eight_tri`, `eight_not_under`, `twelve_under`, `twelve_diam`, `twelve_inside`,
  `twelve_not_circle`, `twelve_not_legal`, `twelve_not_goal`.  True, but about tests that `rule2` does not make: `Reg`, `HoldT`,
  `ShapedT`, `InnerT`, `Clear`, `reg_iff`, `holdT_iff`, `shapedT_iff`, `innerT_iff`, `not_hides`, `pick_first`.  Not: `Rests`,
  `rule_rests`, `stuck_of_rests`, `step_single`, `dest_right`, `dest_left` (the arithmetic of the drop can be reused in
  `endRule`), `dest_rise`, `dest_half`, `seven_stuck`, `seven_run`, `eight_step0`, `eight_step1`, `eight_stuck`, `eight_run`,
  `twelve_step0` to `twelve_step2`, `twelve_stuck`, `twelve_run`, `not_lemma1_revStep` to `not_lemma3_revStep`,
  `not_stageProps_of_lemma1`, `revised_program_fails_oneColour`.  In the simulation the three starts are separated.

## What remains to be proved

1. `KeepsDistinct revStep2`: short moves keep the order of the columns, and in one column that of the heights.
2. The same: a short move does not meet a long one (from `midRule_good`, once every target of a long move is
   shown to be a `RatPt` of the ends that the mover sees).
   `midRule_good` does not cover the drops of the ends.  For them: `endRule_out`, `midRule_inside`, `midRule_column`
   and `Distinct.leftTerm_all`, `Distinct.rightTerm_all`, as in "A drop meets no other move", and that a long move
   ends strictly between the columns of the ends that the mover sees.
3. The same: two long moves in different views do not meet.  OPEN for legal views with robots inside.
4. `Lemma1' revStep2 c`: the ends come to one level (that they do not drop in one step:
   `level_end_stays`).  With the flag, from one circle.  OPEN: a linear bound on the drops before that.
5. `Lemma3' revStep2 c`: a potential for the climb and the landing.  OPEN: a linear bound on the landings of
   robots that misread the ends, and on the ends that go inside too early.  With the flag, `NoHeir` has to be kept.
   `Good` does not give all of this: a robot that sees neither true end does not know their level, and could come
   to it by a short move, as a new false end.  (Not seen in the tests.  The other form of the flag, "no end satisfies
   `Leaves`, whichever robots are removed from its view", has the same gap.)
6. `Lemma4' revStep2 c`: `PackFact` restated.
7. `ReturnG9' revStep2 c`: `G9Facts` restated with the heir (`rule2_left`, `rule2_right`), and `OneCircle` at the end.
8. `Lemma5' revStep2 c`, with the clearing of the marks.
9. `ReturnG13' revStep2 c`, from `Lemma3'` for the states with robots inside.
10. `Lemma6' revStep2 c`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.RevisedTwo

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

noncomputable section

/-! ## On the semicircle: the leaders and the other robots -/

section Circle

open Classical

variable {m : ℕ} (D : View m)

/-- **The heir place** of the side `s` (R9): half a grid step from the diameter robot.  A robot there
makes the diameter robot of that side go inside, and is then itself the end of the diameter. -/
def heirPt (s : ℝ) : ℝ × ℝ := polar s (D.alpha / 2) 1

/-- A robot in sight, or the observer, is on a heir place. -/
def HeirIn : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (D.me = heirPt D s ∨ ∃ o ∈ D.others, o.1 = heirPt D s)

/-- The command for the robot at index `i` of the half `s` (R7): once every robot of the semicircle is in
its sector, those on marked slots are sent to plain ones; before that, the command of `View.task`. -/
def task2 (s : ℝ) (i : ℕ) : ℕ :=
  match D.colAt (D.grid s i) with
  | none => 0
  | some c =>
    if D.SameEnds ∧ ∀ o ∈ D.onW, D.Sorted o then
      if D.Plain i ∧ D.sect i = D.rank c then 0 else D.mv i (D.freeSlot s (D.rank c))
    else D.task s i

/-- `View.CanCmd` for `task2`. -/
def CanCmd2 (two : Prop) (s : ℝ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i < D.I ∧ (s = 1 ∨ s = -1) ∧ (two → s = ownSide D.me) ∧ 0 < task2 D s i

/-- `View.Keep` for `task2`: the command shown now is still useful. -/
def Keep2 (two : Prop) : Prop :=
  D.Arc D.me ∧ ∃ i t, t < D.M ∧ D.code D.me = D.mv i t ∧ CanCmd2 D two (side D.me) i ∧
    (D.code D.me = task2 D (side D.me) i ∨
      (D.SameEnds ∧ ∃ c, D.colAt (D.grid (side D.me) i) = some c ∧ D.Plain t ∧
        D.sect t = D.rank c ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid (side D.me) t))

/-- **The signalling procedure** (pp. 12-13), `View.cmd` for `task2`. -/
def cmd2 (two : Prop) : ℝ × ℝ :=
  if Keep2 D two then D.me
  else if h : ∃ i, ∃ s, CanCmd2 D two s i then
    if CanCmd2 D two (ownSide D.me) (Nat.find h) then
      D.codePt (ownSide D.me) (task2 D (ownSide D.me) (Nat.find h))
    else D.codePt (-ownSide D.me) (task2 D (-ownSide D.me) (Nat.find h))
  else if ¬ D.SameEnds ∨ ∃ o ∈ D.onW, ¬ D.Sorted o then D.nothing (ownSide D.me)
  else D.codePt (ownSide D.me) 1

/-- **The leader's action.**  New (R7): a leader that has not yet said "all are sorted" first clears the
marked slots.  Otherwise `View.lead`, with `cmd2` for `View.cmd`. -/
def lead2 : Act :=
  if D.SameEnds ∧ D.inner = ∅ ∧ ¬ D.Quiet (D.code D.me) ∧ D.OthersOK ∧
      ∃ o ∈ D.onW, 0 < D.mark (D.idx o.1) then .go (cmd2 D D.arcs.Nonempty)
  else if (D.arcs.Nonempty ∧ ¬ D.SameEnds) ∨ (D.OthersOK ∧ (D.inner = ∅ ∨ (D.Full ∧ D.Told))) ∨
      D.inner.Nonempty then D.lead
  else .go (cmd2 D D.arcs.Nonempty)

/-- **A robot of the semicircle that sees a leader** (R9): `View.follow`, but the robot that was sent
out to be the new end goes to the heir place of that side. -/
def follow2 : Act :=
  match D.follow with
  | .jump s => .go (heirPt D s)
  | x => x

/-- The only robot in sight that is not sorted, if it may see nothing wrong itself (R8): besides
`View.EndState`, that robot may itself be the marked one that has still to go inside. -/
def Skip2 (o : (ℝ × ℝ) × Fin m) : Prop :=
  (D.EndState ∨ (0 < D.mark (D.idx o.1) ∧ D.sect (D.idx o.1) < D.k)) ∧ D.inner = ∅ ∧ D.SameEnds ∧
    ¬ D.Sorted o ∧ ∀ o' ∈ D.onW, ¬ D.Sorted o' → o' = o

/-- Another robot is as low as the observer. -/
def Tie2 : Prop := ∃ o ∈ D.onW, ¬ Skip2 D o ∧ o.1.2 = D.me.2

/-- **A robot of the semicircle that sees no leader.** -/
def unled2 : Act :=
  if D.Legit then D.unled
  else if ∃ o ∈ D.onW, ¬ Skip2 D o ∧ o.1.2 < D.me.2 then .stay
  else if Tie2 D ∧ ¬ D.SameEnds ∧ ¬ D.SmallerEnd (side D.me) then .stay
  else if D.inner.Nonempty then .go (D.nothing (ownSide D.me))
  else .go (cmd2 D (Tie2 D ∧ D.SameEnds))

/-- **The stages 3 to 5 on the semicircle.**  `.project` stands for a small shift along the semicircle
(`shift`); `.jump` does not occur.  While a robot is on a heir place, nobody but the end moves (R9). -/
def act2 : Act :=
  if D.k ≤ 1 then .stay
  else if HeirIn D then .stay
  else if ¬ D.GridOK then
    if D.pack = .stay ∧ D.Arc D.me ∧ D.code D.me ≠ 0 then .project else D.pack
  else if D.Arc D.me then lead2 D
  else if D.arcs.Nonempty then follow2 D
  else unled2 D

/-- The least index of a free grid point of the side `s`, for the end that goes inside. -/
def freeIdx (s : ℝ) : ℕ :=
  if h : ∃ i : ℕ, 1 ≤ i ∧ ∀ o ∈ D.others, o.1 ≠ D.grid s i then Nat.find h else 0

/-- A robot in sight that is on no final place. -/
def Bad (o : (ℝ × ℝ) × Fin m) : Prop := if OnC o.1 then ¬ D.Sorted o else ¬ D.Settled o

/-- The robot at `u` is the only one in sight on no final place, and the ends have one colour (R14). -/
def Sole (u : ℝ × ℝ) : Prop :=
  1 < D.k ∧ D.SameEnds ∧ ∃ o ∈ D.others, o.1 = u ∧ Bad D o ∧ ∀ o' ∈ D.others, Bad D o' → o' = o

/-- The place is on the semicircle at a rational multiple of `π` (R12).  All places that a robot takes
by a long move are. -/
def RatAngle : Prop := ∃ q : ℚ, D.me.2 = -Real.sin (q * Real.pi)

end Circle

/-! ## The choice of a short move -/

section Moves

open Classical

/-- The point behind `v` as seen from `z`: `v` itself for `c = 1`. -/
def out (z v : P) (c : ℝ) : P := !₂[z 0 + c * (v 0 - z 0), z 1 + c * (v 1 - z 1)]

/-- A **rational point** of the semicircle over `a b` or of a concentric one: at a rational multiple of
`π`, with a rational share of the radius, below the line `a b` or on it.  All long moves end at such points. -/
def RatPt (a b p : P) : Prop :=
  (a 0 ≤ p 0 ∧ p 0 ≤ b 0 ∧ p 1 ≤ a 1) ∧
    ∃ q r : ℚ, p 0 = midX a b + radius a b * (r * Real.cos (q * Real.pi)) ∧
      p 1 = a 1 - radius a b * (r * Real.sin (q * Real.pi))

/-- `p` is no rational point of any semicircle whose two ends may be hidden from `z`: each end is `z`, or
a robot in sight, or behind one (R6).  No case is left out. -/
def Free (S : Finset P) (z p : P) : Prop :=
  ∀ v ∈ insert z S, ∀ w ∈ insert z S, ∀ c d : ℝ, 1 ≤ c → 1 ≤ d → out z v c 1 = out z w d 1 →
    out z v c 0 < out z w d 0 → ¬ RatPt (out z v c) (out z w d) p

/-- **Flanked**: robots in sight on both sides of `z` on its own level.  Then the ends of a hidden
semicircle may be anywhere further out on this level, and every place lower than `z` is a rational point of
one of them.  So a flanked robot makes no short move downwards. -/
def Flanked (S : Finset P) (z : P) : Prop :=
  (∃ q ∈ S, q 1 = z 1 ∧ q 0 < z 0) ∧ ∃ q ∈ S, q 1 = z 1 ∧ z 0 < q 0

/-- **A good destination of a short move** (R6): `Free`, on the level of no robot in sight, and on no line
through two of them. -/
def Good (S : Finset P) (z p : P) : Prop :=
  Free S z p ∧ (∀ q ∈ S, q 1 ≠ p 1) ∧ ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → turn q q' p ≠ 0

/-- Two numbers between `0` and `1`. -/
def Unit2 (w : ℝ × ℝ) : Prop := (0 < w.1 ∧ w.1 < 1) ∧ 0 < w.2 ∧ w.2 < 1

/-- Two numbers between `0` and `1` with the property `A`; a half each if there are none.  Robots with one
view choose alike. -/
def chooseTwo (A : ℝ × ℝ → Prop) : ℝ × ℝ :=
  if h : ∃ w, Unit2 w ∧ A w then h.choose else (1 / 2, 1 / 2)

theorem chooseTwo_unit (A : ℝ × ℝ → Prop) : Unit2 (chooseTwo A) := by
  unfold chooseTwo
  split_ifs with h
  · exact h.choose_spec.1
  · norm_num [Unit2]

theorem chooseTwo_spec {A : ℝ × ℝ → Prop} (h : ∃ w, Unit2 w ∧ A w) : A (chooseTwo A) := by
  unfold chooseTwo; rw [dite_eq_left h]; exact h.choose_spec.2

/-- The first good point of the family `f`. -/
def aim (S : Finset P) (z : P) (f : ℝ × ℝ → P) : P := f (chooseTwo fun w => Good S z (f w))

/-- The new column of a short move: less than a third of the way to the nearest other column. -/
def col3 (z : P) (S : Finset P) (w : ℝ) : ℝ := z 0 + w * (horiz z S / 3)

/-- **A short rise**: into a new column, and up by less than a third of the distance to the nearest
robot. -/
def rise (z : P) (S : Finset P) : P :=
  aim S z fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]

/-- The room above the level `y`: up to the lowest robot in sight over it, and at most `r`. -/
def room (S : Finset P) (y r : ℝ) : ℝ :=
  if (S.filter fun q => y < q 1).Nonempty then
    min r (lowOf (S.filter fun q => y < q 1) fun q => q 1 - y)
  else r

/-- **Over the diameter** (R11): into a new column, just over the level of the ends. -/
def lift (a b z : P) (S : Finset P) : P :=
  aim S z fun w => !₂[col3 z S w.1, a 1 + w.2 * (room S (a 1) (radius a b) / 3)]

/-- The point of the semicircle over `a b` in the column `x`. -/
def lower (a b : P) (x : ℝ) : P := !₂[x, a 1 - √(radius a b ^ 2 - (x - midX a b) ^ 2)]

/-- The side of the middle of `a b` on which `z` is; `1` in the middle. -/
def away (a b z : P) : ℝ := if z 0 < midX a b then -1 else 1

/-- **Landing on the semicircle, or a small shift along it**: the point of the semicircle in a new
column, further from the middle.  So a shift goes up. -/
def shift (a b z : P) (S : Finset P) : P :=
  aim S z fun w => lower a b (col3 z S (away a b z * w.1))

/-- An action of the stages 3 to 5 as a destination. -/
def perform2 (a b z : P) (S : Finset P) : Act → P
  | .stay => z
  | .project => shift a b z S
  | .jump _ => z
  | .go u => Program.perform a b z S (.go u)

end Moves

/-! ## The rule -/

section Rule

open Classical

/-- `q` is on the circle over `a b`. -/
def OnCirc (a b q : P) : Prop := (q 0 - midX a b) ^ 2 + (q 1 - a 1) ^ 2 = radius a b ^ 2

/-- A robot in sight other than the ends is on the level of the ends or above it. -/
def Above (a b : P) (S : Finset P) (q : P) : Prop := q ∈ S ∧ q ≠ a ∧ q ≠ b ∧ a 1 ≤ q 1

/-- A robot in sight is below the level of the ends and not on the semicircle. -/
def Loose (a b : P) (S : Finset P) (q : P) : Prop :=
  q ∈ S ∧ q ≠ a ∧ q ≠ b ∧ q 1 < a 1 ∧ ¬ OnCirc a b q

/-- Nobody in sight is above the diameter or outside the disc. -/
def Clean (a b : P) (S : Finset P) : Prop :=
  (∀ q, ¬ Above a b S q) ∧ ∀ q, Loose a b S q → InDisc a b q

/-- **The end goes inside** (R9): the other end is on the same level, all robots in sight are on the
semicircle between them, and one of them is on the heir place of this side. -/
def Leaves {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) : Prop :=
  a 1 = b 1 ∧ (∀ q ∈ S, q ≠ a → q ≠ b → q 1 < a 1 ∧ OnCirc a b q) ∧ 1 < (viewAt a b z V).k ∧
    ∃ o ∈ (viewAt a b z V).others, o.1 = heirPt (viewAt a b z V) s

/-- What an end on the level of another robot does (R10): it stays, or goes inside. -/
def endDest {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) : P :=
  if Leaves a b z V S s then
    perform2 a b z S (.go ((viewAt a b z V).grid s (freeIdx (viewAt a b z V) s)))
  else z

/-- **The rule of a terminal robot** (stage 1, Case A, with R10). -/
def endRule {m : ℕ} (z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∃ q ∈ S, q 1 = z 1 then
    if LeftTerm z S then endDest z (rightEnd S) z V S (-1) else endDest (leftEnd S) z z V S 1
  else if (∀ q ∈ S, q 0 ≠ z 0) ∧ ∀ q ∈ S, z 1 ≤ q 1 then z
  else if RightTerm z S then dropR (insert z S) (bottom (insert z S))
  else dropL (insert z S) (bottom (insert z S))

/-- `z` hides an outside robot, a highest one of the loose robots, from an end (R13). -/
def Blocks (a b z : P) (S : Finset P) : Prop :=
  ∃ u, Loose a b S u ∧ ¬ InDisc a b u ∧ (∀ q, Loose a b S q → q 1 ≤ u 1) ∧ u 1 < z 1 ∧
    ∃ e ∈ ({a, b} : Finset P), turn e u z = 0 ∧ min (e 0) (u 0) ≤ z 0 ∧ z 0 ≤ max (e 0) (u 0)

/-- **Above the level of the ends**: wait for all lower robots, leave an occupied column, rise if flanked,
land.  A robot in the column of an end in sight has that end below it, so it never lands. -/
def aboveRule (a b z : P) (S : Finset P) : P :=
  if (∃ q, Loose a b S q) ∨ ∃ q, Above a b S q ∧ q 1 < z 1 then z
  else if (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z then rise z S
  else shift a b z S

/-- **On the semicircle**: the stages 3 to 5 in a complete or a legal view (R12); otherwise a small
shift, if the robot hides somebody or is on a rational place, or wait. -/
def circleRule {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if (∀ q, ¬ Above a b S q) ∧
      ((∀ q, ¬ Loose a b S q) ∨ (Clean a b S ∧ (viewAt a b z V).Legit)) then
    perform2 a b z S (act2 (viewAt a b z V))
  else if Blocks a b z S ∨ RatAngle (viewAt a b z V) then shift a b z S
  else z

/-- **Below the level of the ends, not on the semicircle** (R11, R14): stay in a legal view;
otherwise wait for the higher loose robots, leave an occupied column, go over the diameter. -/
def looseRule {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if Clean a b S ∧ InDisc a b z ∧ 1 < (viewAt a b z V).k ∧ (viewAt a b z V).Legit then z
  else if ∃ q, Loose a b S q ∧ z 1 < q 1 ∧
      ¬ (Clean a b S ∧ InDisc a b z ∧ Sole (viewAt a b z V) (Program.unit a b q)) then z
  else if ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ a 1 then rise z S
  else lift a b z S

/-- **The rule of a robot between the two ends in sight.** -/
def midRule {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) : P :=
  if ¬ (a 1 = b 1 ∧ a 0 < b 0) then if z 1 = a 1 ∨ z 1 = b 1 then rise z S else z
  else if z 1 = a 1 then rise z S
  else if a 1 < z 1 then aboveRule a b z S
  else if OnCirc a b z then circleRule a b z V S
  else looseRule a b z V S

/-- **The rule of the second revision**, on the robot's own position `z` and the coloured positions `V`
in sight. -/
def rule2 {m : ℕ} (z : P) (V : Finset (P × Fin m)) : P :=
  let S := V.image Prod.fst
  if LeftTerm z S ∨ RightTerm z S then endRule z V S
  else midRule (leftEnd S) (rightEnd S) z V S

end Rule

/-! ## Equivariance -/

section Equivariance

open Classical

variable {l : ℝ} (hl : 0 < l) (t : P)

theorem out_tr (z v : P) (c : ℝ) : out (tr l t z) (tr l t v) c = tr l t (out z v c) := by
  refine P_ext ?_ ?_ <;> simp [out] <;> ring

include hl

theorem ratPt_tr (a b p : P) : RatPt (tr l t a) (tr l t b) (tr l t p) ↔ RatPt a b p := by
  unfold RatPt
  refine and_congr (by simp only [tr_zero, tr_one, aff_le hl]) ?_
  refine exists_congr fun q => exists_congr fun r => and_congr ?_ ?_
  · rw [midX_tr, radius_tr hl, tr_zero, mul_assoc,
      show l * midX a b + t 0 + l * (radius a b * (r * Real.cos (q * Real.pi))) =
        l * (midX a b + radius a b * (r * Real.cos (q * Real.pi))) + t 0 by ring, aff_eq hl]
  · rw [radius_tr hl, tr_one, tr_one, mul_assoc,
      show l * a 1 + t 1 - l * (radius a b * (r * Real.sin (q * Real.pi))) =
        l * (a 1 - radius a b * (r * Real.sin (q * Real.pi))) + t 1 by ring, aff_eq hl]

theorem flanked_tr (S : Finset P) (z : P) :
    Flanked (S.image (tr l t)) (tr l t z) ↔ Flanked S z := by
  unfold Flanked
  simp only [Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl]

theorem good_tr (S : Finset P) (z p : P) :
    Good (S.image (tr l t)) (tr l t z) (tr l t p) ↔ Good S z p := by
  have h2 : l ^ 2 ≠ 0 := by positivity
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by
    rw [Finset.image_insert]
  unfold Good Free
  simp only [hi, Finset.forall_mem_image, out_tr, tr_one, tr_zero, aff_eq hl, aff_lt hl, ratPt_tr hl,
    turn_tr, ne_eq, (tr_injective hl t).eq_iff, mul_eq_zero, h2, false_or]

theorem aim_tr (S : Finset P) (z : P) {f g : ℝ × ℝ → P} (h : ∀ w, g w = tr l t (f w)) :
    aim (S.image (tr l t)) (tr l t z) g = tr l t (aim S z f) := by
  have e : (fun w => Good (S.image (tr l t)) (tr l t z) (g w)) = fun w => Good S z (f w) := by
    funext w; rw [h w]; exact propext (good_tr hl t S z _)
  unfold aim
  rw [e, h]

variable (z a b : P) (S : Finset P)

theorem col3_tr (w : ℝ) : col3 (tr l t z) (S.image (tr l t)) w = l * col3 z S w + t 0 := by
  unfold col3; rw [horiz_tr hl, tr_zero]; ring

theorem rise_tr2 : rise (tr l t z) (S.image (tr l t)) = tr l t (rise z S) := by
  unfold rise
  refine aim_tr hl t S z fun w => ?_
  rw [col3_tr hl, near_tr hl]
  refine P_ext (by simp) ?_
  simp; ring

theorem room_tr (y r : ℝ) : room (S.image (tr l t)) (l * y + t 1) (l * r) = l * room S y r := by
  have hf : ((S.image (tr l t)).filter fun q => l * y + t 1 < q 1) =
      (S.filter fun q => y < q 1).image (tr l t) := by
    rw [Finset.filter_image]; congr 1
    exact Finset.filter_congr fun q _ => by rw [tr_one, aff_lt hl]
  have hlow : lowOf ((S.filter fun q => y < q 1).image (tr l t)) (fun q => q 1 - (l * y + t 1)) =
      l * lowOf (S.filter fun q => y < q 1) (fun q => q 1 - y) := by
    rw [lowOf_image]
    exact lowOf_scale hl _ fun q _ => by rw [tr_one, sub_tr]
  unfold room
  rw [hf, hlow]
  simp only [Finset.image_nonempty]
  split_ifs
  · exact (mul_min_of_nonneg _ _ hl.le).symm
  · rfl

theorem lift_tr : lift (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    tr l t (lift a b z S) := by
  unfold lift
  refine aim_tr hl t S z fun w => ?_
  rw [col3_tr hl, radius_tr hl, tr_one, room_tr hl]
  refine P_ext (by simp) ?_
  simp; ring

theorem lower_tr (x : ℝ) : lower (tr l t a) (tr l t b) (l * x + t 0) = tr l t (lower a b x) := by
  have e : √((l * radius a b) ^ 2 - (l * x + t 0 - (l * midX a b + t 0)) ^ 2) =
      l * √(radius a b ^ 2 - (x - midX a b) ^ 2) := by
    rw [show (l * radius a b) ^ 2 - (l * x + t 0 - (l * midX a b + t 0)) ^ 2 =
      l ^ 2 * (radius a b ^ 2 - (x - midX a b) ^ 2) by ring, Real.sqrt_mul (sq_nonneg l),
      Real.sqrt_sq hl.le]
  unfold lower
  rw [radius_tr hl, midX_tr, e]
  refine P_ext (by simp) ?_
  simp; ring

theorem shift_tr : shift (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    tr l t (shift a b z S) := by
  have h : away (tr l t a) (tr l t b) (tr l t z) = away a b z := by
    unfold away; simp only [midX_tr, tr_zero, aff_lt hl]
  unfold shift
  exact aim_tr hl t S z fun w => by rw [h, col3_tr hl, lower_tr hl]

theorem perform2_tr (x : Act) : perform2 (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) x =
    tr l t (perform2 a b z S x) := by
  cases x with
  | stay => rfl
  | project => exact shift_tr hl t z a b S
  | jump s => rfl
  | go u => exact Program.perform_tr hl t z a b S (.go u)

omit hl in
theorem sqDist_tr (q : P) : (tr l t q 0 - midX (tr l t a) (tr l t b)) ^ 2 +
    (tr l t q 1 - tr l t a 1) ^ 2 = l ^ 2 * ((q 0 - midX a b) ^ 2 + (q 1 - a 1) ^ 2) := by
  rw [midX_tr, tr_zero, tr_one, tr_one]; ring

theorem onCirc_tr (q : P) : OnCirc (tr l t a) (tr l t b) (tr l t q) ↔ OnCirc a b q := by
  unfold OnCirc
  rw [sqDist_tr, radius_tr hl, mul_pow]
  exact mul_right_inj' (by positivity)

theorem exists_above (A : P → Prop) : (∃ q, Above (tr l t a) (tr l t b) (S.image (tr l t)) q ∧ A q) ↔
    ∃ q, Above a b S q ∧ A (tr l t q) := by
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩
    obtain ⟨q, h, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨q, ⟨h, fun e => h2 (by rw [e]), fun e => h3 (by rw [e]), by
      rwa [tr_one, tr_one, aff_le hl] at h4⟩, h5⟩
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨_, ⟨Finset.mem_image_of_mem _ h1, (tr_injective hl t).ne h2, (tr_injective hl t).ne h3, by
      rwa [tr_one, tr_one, aff_le hl]⟩, h5⟩

theorem exists_loose (A : P → Prop) : (∃ q, Loose (tr l t a) (tr l t b) (S.image (tr l t)) q ∧ A q) ↔
    ∃ q, Loose a b S q ∧ A (tr l t q) := by
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4, h6⟩, h5⟩
    obtain ⟨q, h, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨q, ⟨h, fun e => h2 (by rw [e]), fun e => h3 (by rw [e]), by
      rwa [tr_one, tr_one, aff_lt hl] at h4, by rwa [onCirc_tr hl] at h6⟩, h5⟩
  · rintro ⟨q, ⟨h1, h2, h3, h4, h6⟩, h5⟩
    exact ⟨_, ⟨Finset.mem_image_of_mem _ h1, (tr_injective hl t).ne h2, (tr_injective hl t).ne h3, by
      rwa [tr_one, tr_one, aff_lt hl], by rwa [onCirc_tr hl]⟩, h5⟩

theorem forall_loose (A : P → Prop) : (∀ q, Loose (tr l t a) (tr l t b) (S.image (tr l t)) q → A q) ↔
    ∀ q, Loose a b S q → A (tr l t q) := by
  have h := not_congr (exists_loose hl t a b S fun q => ¬ A q)
  push Not at h; exact h

theorem no_above : (∀ q, ¬ Above (tr l t a) (tr l t b) (S.image (tr l t)) q) ↔
    ∀ q, ¬ Above a b S q := by
  have h := not_congr (exists_above hl t a b S fun _ => True)
  simpa only [and_true, not_exists] using h

theorem some_loose : (∃ q, Loose (tr l t a) (tr l t b) (S.image (tr l t)) q) ↔
    ∃ q, Loose a b S q := by
  simpa only [and_true] using exists_loose hl t a b S fun _ => True

theorem no_loose : (∀ q, ¬ Loose (tr l t a) (tr l t b) (S.image (tr l t)) q) ↔
    ∀ q, ¬ Loose a b S q := by
  simpa only [not_exists] using not_congr (some_loose hl t a b S)

theorem clean_tr : Clean (tr l t a) (tr l t b) (S.image (tr l t)) ↔ Clean a b S := by
  unfold Clean
  rw [no_above hl, forall_loose hl]
  simp only [inDisc_tr hl]

theorem blocks_tr : Blocks (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) ↔ Blocks a b z S := by
  have h2 : l ^ 2 ≠ 0 := by positivity
  have hi : ({tr l t a, tr l t b} : Finset P) = ({a, b} : Finset P).image (tr l t) := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hmin : ∀ x y : ℝ, min (l * x + t 0) (l * y + t 0) = l * min x y + t 0 := fun x y => by
    rw [min_add_add_right, mul_min_of_nonneg _ _ hl.le]
  have hmax : ∀ x y : ℝ, max (l * x + t 0) (l * y + t 0) = l * max x y + t 0 := fun x y => by
    rw [max_add_add_right, mul_max_of_nonneg _ _ hl.le]
  unfold Blocks
  rw [exists_loose hl]
  simp only [forall_loose hl, inDisc_tr hl, hi, Finset.exists_mem_image, turn_tr, tr_zero, tr_one,
    hmin, hmax, aff_le hl, aff_lt hl, mul_eq_zero, h2, false_or]

variable {m : ℕ} (V : Finset (P × Fin m))

theorem endDest_tr (s : ℝ) :
    endDest (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) s =
      tr l t (endDest a b z V S s) := by
  unfold endDest Leaves
  simp only [viewAt_tr hl, perform2_tr hl, Finset.forall_mem_image, ne_eq, (tr_injective hl t).eq_iff,
    onCirc_tr hl, tr_one, aff_eq hl, aff_lt hl]
  split_ifs <;> rfl

theorem endRule_tr (hS : S.Nonempty) :
    endRule (tr l t z) (V.image (trc l t)) (S.image (tr l t)) = tr l t (endRule z V S) := by
  have hi : insert (tr l t z) (S.image (tr l t)) = (insert z S).image (tr l t) := by
    rw [Finset.image_insert]
  have hI : (insert z S).Nonempty := Finset.insert_nonempty _ _
  unfold endRule
  simp only [hi, leftEnd_tr hl t S hS, rightEnd_tr hl t S hS, endDest_tr hl, leftTerm_tr hl,
    rightTerm_tr hl, bottom_tr hl t _ hI, dropL_tr hl t _ hI, dropR_tr hl t _ hI, Finset.forall_mem_image,
    Finset.exists_mem_image, tr_zero, tr_one, ne_eq, aff_eq hl, aff_le hl]
  split_ifs <;> rfl

theorem aboveRule_tr : aboveRule (tr l t a) (tr l t b) (tr l t z) (S.image (tr l t)) =
    tr l t (aboveRule a b z S) := by
  unfold aboveRule
  simp only [some_loose hl, exists_above hl, flanked_tr hl, rise_tr2 hl, shift_tr hl, Finset.exists_mem_image, tr_zero,
    tr_one, aff_eq hl, aff_lt hl]
  split_ifs <;> rfl

theorem circleRule_tr :
    circleRule (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (circleRule a b z V S) := by
  unfold circleRule
  simp only [no_above hl, no_loose hl, clean_tr hl, blocks_tr hl, viewAt_tr hl, perform2_tr hl,
    shift_tr hl]
  split_ifs <;> rfl

theorem looseRule_tr :
    looseRule (tr l t a) (tr l t b) (tr l t z) (V.image (trc l t)) (S.image (tr l t)) =
      tr l t (looseRule a b z V S) := by
  unfold looseRule
  simp only [exists_loose hl, clean_tr hl, inDisc_tr hl, viewAt_tr hl, unit_tr hl, rise_tr2 hl,
    lift_tr hl, Finset.exists_mem_image, tr_zero, tr_one, aff_eq hl, aff_lt hl, aff_le hl]
  split_ifs <;> rfl

/-- **Equivariance of the rule** under a change of the unit of length and of the origin (p. 3). -/
theorem rule2_tr : rule2 (tr l t z) (V.image (trc l t)) = tr l t (rule2 z V) := by
  have hS : (V.image (trc l t)).image Prod.fst = (V.image Prod.fst).image (tr l t) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  unfold rule2
  simp only [hS]
  generalize V.image Prod.fst = S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h : LeftTerm z ∅ ∨ RightTerm z ∅ := Or.inl fun q hq => by simp at hq
    have h' : LeftTerm (tr l t z) ∅ ∨ RightTerm (tr l t z) ∅ := Or.inl fun q hq => by simp at hq
    rw [Finset.image_empty, ite_eq_left h, ite_eq_left h']
    simp [endRule]
  · unfold midRule
    simp only [leftTerm_tr hl, rightTerm_tr hl, leftEnd_tr hl t S hne, rightEnd_tr hl t S hne,
      endRule_tr hl t z S V hne, rise_tr2 hl, aboveRule_tr hl, circleRule_tr hl, looseRule_tr hl,
      onCirc_tr hl, tr_zero, tr_one, aff_eq hl, aff_lt hl]
    split_ifs <;> rfl

end Equivariance

/-! ## A good short move always exists

All bad destinations are on countably many lines, and no line contains uncountably many points of the
curves used here. -/

section Existence

open Classical

variable {S : Finset P} {z : P}

theorem horiz_pos (h : ∃ q ∈ S, q 0 ≠ z 0) : 0 < horiz z S := by
  obtain ⟨q, hq, h0⟩ := h
  have hne : (S.filter fun q => q 0 ≠ z 0).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, h0⟩⟩
  unfold horiz lowOf
  rw [dite_eq_left hne, Finset.lt_inf'_iff]
  exact fun x hx => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hx).2)

theorem horiz_le {q : P} (hq : q ∈ S) (h0 : q 0 ≠ z 0) : horiz z S ≤ |q 0 - z 0| := by
  have hm : q ∈ S.filter fun q => q 0 ≠ z 0 := Finset.mem_filter.2 ⟨hq, h0⟩
  unfold horiz lowOf
  rw [dite_eq_left ⟨q, hm⟩]
  exact Finset.inf'_le _ hm

/-- The directions, seen from `z`, of the rational points whose semicircle has its ends behind `v` and `w`,
or one end at `z`. -/
def dirs (z : P) (x : (P × P) × ℚ × ℚ) : Fin 3 → ℝ × ℝ :=
  let u := (x.1.1 0 - z 0) / (x.1.1 1 - z 1)
  let v := (x.1.2 0 - z 0) / (x.1.2 1 - z 1)
  let c := (x.2.2 : ℝ) * Real.cos (x.2.1 * Real.pi)
  let s := (x.2.2 : ℝ) * Real.sin (x.2.1 * Real.pi)
  ![((u + v) / 2 + (v - u) / 2 * c, 1 - (v - u) / 2 * s), (1 + c, -s), (-1 + c, -s)]

/-- The directions that a free destination avoids. -/
def dirSet (S : Finset P) (z : P) : Set (ℝ × ℝ) :=
  {e | e ≠ (0, 0) ∧ ∃ v ∈ insert z S, ∃ w ∈ insert z S, ∃ (q r : ℚ) (i : Fin 3), dirs z ((v, w), q, r) i = e}

theorem dirSet_countable (S : Finset P) (z : P) : (dirSet S z).Countable := by
  let f : ({v // v ∈ insert z S} × {v // v ∈ insert z S}) × (ℚ × ℚ) × Fin 3 → ℝ × ℝ :=
    fun x => dirs z ((x.1.1.1, x.1.2.1), x.2.1) x.2.2
  refine (Set.countable_range f).mono ?_
  rintro e ⟨-, v, hv, w, hw, q, r, i, h⟩
  exact ⟨((⟨v, hv⟩, ⟨w, hw⟩), (q, r), i), h⟩

/-- A destination in none of these directions, nearer than the next column, and higher if `z` is flanked,
is free. -/
theorem free_of_dirs {p : P} (hp : p 0 ≠ z 0) (hn : |p 0 - z 0| < horiz z S)
    (hf : Flanked S z → z 1 < p 1)
    (h : ∀ e ∈ dirSet S z, e.2 * (p 0 - z 0) - e.1 * (p 1 - z 1) ≠ 0) : Free S z p := by
  intro v hv w hw c d hc hd hlev hlt ⟨⟨k0, k1, k2⟩, q, r, h0, h1⟩
  have key : ∀ (i : Fin 3) (τ : ℝ), p 0 - z 0 = τ * (dirs z ((v, w), q, r) i).1 →
      p 1 - z 1 = τ * (dirs z ((v, w), q, r) i).2 → False := by
    intro i τ e0 e1
    refine h _ ⟨fun e => hp ?_, v, hv, w, hw, q, r, i, rfl⟩ ?_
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
  by_cases hl : out z v c 1 = z 1
  · have hv1 : v 1 = z 1 := by
      have : c * (v 1 - z 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hw1 : w 1 = z 1 := by
      have : d * (w 1 - z 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hS : ∀ x ∈ insert z S, x 0 ≠ z 0 → x ∈ S := fun x hx h =>
      (Finset.mem_insert.1 hx).resolve_left fun e => h (by rw [e])
    obtain ⟨n1, n2⟩ := abs_lt.1 hn
    rcases lt_trichotomy (v 0) (z 0) with e | e | e
    · rcases lt_trichotomy (w 0) (z 0) with e' | e' | e'
      · have h3 := horiz_le (hS w hw e'.ne) e'.ne
        rw [abs_of_neg (by linarith)] at h3
        nlinarith
      · refine key 2 ((z 0 - out z v c 0) / 2) ?_ ?_
        · rw [h0, b0, e']; simp [dirs]; ring
        · rw [h1, hl, b0, e']; simp [dirs]
      · have := hf ⟨⟨v, hS v hv e.ne, hv1, e⟩, w, hS w hw e'.ne', hw1, e'⟩
        linarith
    · refine key 1 ((out z w d 0 - z 0) / 2) ?_ ?_
      · rw [h0, a0, e]; simp [dirs]; ring
      · rw [h1, hl, a0, e]; simp [dirs]
    · have h3 := horiz_le (hS v hv e.ne') e.ne'
      rw [abs_of_pos (by linarith)] at h3
      nlinarith
  · have hv1 : v 1 - z 1 ≠ 0 := fun e => hl (by rw [a1, e]; ring)
    have hw1 : w 1 - z 1 ≠ 0 := fun e => hl (by rw [hlev, b1, e]; ring)
    have hτ : d * (w 1 - z 1) = c * (v 1 - z 1) := by linarith
    have e2 : c * (v 0 - z 0) = c * (v 1 - z 1) * ((v 0 - z 0) / (v 1 - z 1)) := by field_simp
    have e3 : d * (w 0 - z 0) = c * (v 1 - z 1) * ((w 0 - z 0) / (w 1 - z 1)) := by
      rw [← hτ]; field_simp
    refine key 0 (c * (v 1 - z 1)) ?_ ?_
    · rw [h0, a0, b0, e2, e3]; simp only [dirs, Matrix.cons_val_zero]; ring
    · rw [h1, a1, a0, b0, e2, e3]; simp only [dirs, Matrix.cons_val_zero]; ring

/-- The curve `g` meets every line in countably many points only. -/
def Bent (g : ℝ → P) : Prop :=
  ∀ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) → {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ A * g t 0 + B * g t 1 = C}.Countable

theorem exists_good {g : ℝ → P} (hg : Bent g) (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t 0 ≠ z 0)
    (hn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t 0 - z 0| < horiz z S)
    (hf : Flanked S z → ∀ t ∈ Set.Ioo (0 : ℝ) 1, z 1 < g t 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, Good S z (g t) := by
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
  obtain ⟨t, ht, hn⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ B1 ∪ B2 ∪ B3 := by
    by_contra h
    push Not at h
    have hc : (Set.Ioo (0 : ℝ) 1).Countable := ((h1.union h2).union h3).mono h
    exact not_le_of_gt Cardinal.aleph0_lt_continuum
      ((Cardinal.mk_Ioo_real zero_lt_one).symm.le.trans hc.le_aleph0)
  simp only [Set.mem_union, not_or] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  refine ⟨t, ht, free_of_dirs (hz t ht) (hn t ht) (fun h => hf h t ht) fun e he h => n1 ?_, fun q hq h => n2 ?_,
    fun q hq q' hq' hne h => n3 ?_⟩
  · exact Set.mem_biUnion he ⟨ht, by linarith⟩
  · exact Set.mem_biUnion (show q ∈ (S : Set P) from hq) ⟨ht, by linarith⟩
  · refine Set.mem_biUnion (x := (q, q')) ⟨hq, hq', hne⟩ ⟨ht, ?_⟩
    unfold turn at h
    simp only; linarith

theorem quad_countable {a b : ℝ} (c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Countable := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left fun h => h ha
    refine (Set.countable_singleton (-c / b)).mono fun t ht => ?_
    simp only [Set.mem_ofPred_eq, ha] at ht
    rw [Set.mem_singleton_iff, eq_div_iff hb]; linarith
  · by_cases hx : ∃ x, a * x ^ 2 + b * x + c = 0
    · obtain ⟨x, hx⟩ := hx
      refine ((Set.countable_singleton (-b / a - x)).insert x).mono fun t ht => ?_
      simp only [Set.mem_ofPred_eq] at ht
      have e : (t - x) * (a * (t + x) + b) = 0 := by linear_combination ht - hx
      rcases mul_eq_zero.1 e with e | e
      · left; linarith
      · right
        rw [Set.mem_singleton_iff, eq_sub_iff_add_eq, eq_div_iff ha]; linarith
    · push Not at hx
      exact Set.countable_empty.mono fun t ht => hx t ht

/-- A short move upwards along a parabola. -/
theorem bent_up {x y h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    Bent fun t => !₂[x + t * h, y + t ^ 2 * k] := by
  intro A B C hAB
  refine (quad_countable (a := B * k) (b := A * h) (A * x + B * y - C) ?_).mono fun t ht => ?_
  · exact hAB.symm.imp (fun h => mul_ne_zero h hk.ne') fun h => mul_ne_zero h hh.ne'
  · have := ht.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [Set.mem_ofPred_eq]; linarith

/-- An arc of a semicircle. -/
theorem bent_lower {a b : P} {x h : ℝ} (hh : h ≠ 0)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (x + t * h - midX a b) ^ 2 ≤ radius a b ^ 2) :
    Bent fun t => lower a b (x + t * h) := by
  intro A B C hAB
  set M := midX a b
  set R := radius a b
  by_cases hB : B = 0
  · have hA : A ≠ 0 := hAB.resolve_right fun h => h hB
    refine (quad_countable (a := 0) (b := A * h) (A * x - C) (Or.inr (mul_ne_zero hA hh))).mono
      fun t ht => ?_
    have := ht.2
    simp only [lower, Matrix.cons_val_zero, Matrix.cons_val_one, hB] at this
    simp only [Set.mem_ofPred_eq]; linarith
  · refine (quad_countable (a := (A ^ 2 + B ^ 2) * h ^ 2)
      (b := 2 * h * (A * (A * x + B * a 1 - C) + B ^ 2 * (x - M)))
      ((A * x + B * a 1 - C) ^ 2 + B ^ 2 * (x - M) ^ 2 - B ^ 2 * R ^ 2)
      (Or.inl (by positivity))).mono fun t ht => ?_
    have e := ht.2
    have hs := Real.sq_sqrt (sub_nonneg.2 (hd t ht.1))
    simp only [lower, Matrix.cons_val_zero, Matrix.cons_val_one] at e
    set q := √(R ^ 2 - (x + t * h - M) ^ 2)
    have e' : B * q = A * (x + t * h) + B * a 1 - C := by linarith
    simp only [Set.mem_ofPred_eq]
    have e2 : B ^ 2 * q ^ 2 = (A * (x + t * h) + B * a 1 - C) ^ 2 := by rw [← e']; ring
    rw [hs] at e2
    linear_combination -e2

theorem near_pos (hS : S.Nonempty) (hz : z ∉ S) : 0 < near z S := by
  unfold near lowOf
  rw [dite_eq_left hS, Finset.lt_inf'_iff]
  exact fun x hx => dist_pos.2 fun e => hz (e ▸ hx)

theorem room_pos {y r : ℝ} (hr : 0 < r) : 0 < room S y r := by
  unfold room
  split_ifs with h
  · refine lt_min hr ?_
    unfold lowOf
    rw [dite_eq_left h, Finset.lt_inf'_iff]
    exact fun x hx => sub_pos.2 (Finset.mem_filter.1 hx).2
  · exact hr

/-- A good member of a family gives a good choice. -/
theorem aim_good {f : ℝ × ℝ → P} (h : ∃ w, Unit2 w ∧ Good S z (f w)) : Good S z (aim S z f) :=
  chooseTwo_spec h

theorem unit2_sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Unit2 (t, t ^ 2) :=
  ⟨ht, by have := ht.1; positivity, by have h := ht.1; have h' := ht.2; show t ^ 2 < 1; nlinarith⟩

/-- A new column is nearer than the next one. -/
theorem near_col {w : ℝ} (hw : |w| < 1) (h : 0 < horiz z S) :
    |w * (horiz z S / 3)| < horiz z S := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < horiz z S / 3)]
  nlinarith [abs_nonneg w]

/-- **A short rise has a good destination.** -/
theorem rise_good (h : ∃ q ∈ S, q 0 ≠ z 0) (hz : z ∉ S) : Good S z (rise z S) := by
  have h1 := horiz_pos h
  have h2 := near_pos (z := z) (h.imp fun _ h => h.1) hz
  obtain ⟨t, ht, hg⟩ := exists_good (S := S) (z := z)
    (bent_up (x := z 0) (y := z 1) (h := horiz z S / 3) (k := near z S / 3) (by positivity) (by positivity))
    (fun t ht => by simpa using ⟨ht.1.ne', h1.ne'⟩)
    (fun t ht => by simpa using near_col (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩) h1)
    fun _ t ht => by have := ht.1; simp; positivity
  exact aim_good ⟨(t, t ^ 2), unit2_sq ht, hg⟩

/-- **A move over the diameter has a good destination**, for a robot not above it. -/
theorem lift_good {a b : P} (h : ∃ q ∈ S, q 0 ≠ z 0) (hab : a 0 < b 0) (hz : z 1 ≤ a 1) :
    Good S z (lift a b z S) := by
  have h1 := horiz_pos h
  have hr : 0 < radius a b := by unfold radius; rw [abs_of_pos (by linarith)]; linarith
  have h2 := room_pos (S := S) (y := a 1) hr
  obtain ⟨t, ht, hg⟩ := exists_good (S := S) (z := z)
    (bent_up (x := z 0) (y := a 1) (h := horiz z S / 3) (k := room S (a 1) (radius a b) / 3)
      (by positivity) (by positivity))
    (fun t ht => by simpa using ⟨ht.1.ne', h1.ne'⟩)
    (fun t ht => by simpa using near_col (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩) h1)
    fun _ t ht => by
      have := ht.1
      have h3 : 0 < t ^ 2 * (room S (a 1) (radius a b) / 3) := by positivity
      show z 1 < a 1 + t ^ 2 * (room S (a 1) (radius a b) / 3)
      linarith
  exact aim_good ⟨(t, t ^ 2), unit2_sq ht, hg⟩

/-- The new column of a short move stays strictly between those of the ends in sight. -/
theorem col3_between {a b : P} (ha : a ∈ S) (hb : b ∈ S) (h1 : a 0 < z 0) (h2 : z 0 < b 0) {w : ℝ}
    (hw : |w| < 1) : a 0 < col3 z S w ∧ col3 z S w < b 0 := by
  have h := horiz_le hb h2.ne'
  have h' := horiz_le ha h1.ne
  have h3 := horiz_pos ⟨a, ha, h1.ne⟩
  rw [abs_of_pos (by linarith)] at h
  rw [abs_of_neg (by linarith)] at h'
  obtain ⟨h4, h5⟩ := abs_lt.1 (near_col hw h3)
  unfold col3
  constructor <;> linarith

/-- **Landing, and a shift along the semicircle, have a good destination**; a flanked robot has to be on
the semicircle already, and then goes up. -/
theorem shift_good {a b : P} (ha : a ∈ S) (hb : b ∈ S) (h1 : a 0 < z 0) (h2 : z 0 < b 0)
    (hf : Flanked S z → z 1 < a 1 ∧ (z 0 - midX a b) ^ 2 + (z 1 - a 1) ^ 2 = radius a b ^ 2) :
    Good S z (shift a b z S) := by
  have h3 := horiz_pos ⟨a, ha, h1.ne⟩
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hs : away a b z = 1 ∨ away a b z = -1 := by unfold away; split_ifs <;> simp
  have hs0 : away a b z ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |away a b z * t| < 1 := fun t ht => by
    rcases hs with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  have e : ∀ t, col3 z S (away a b z * t) = z 0 + t * (away a b z * (horiz z S / 3)) := fun t => by
    unfold col3; ring
  have hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (z 0 + t * (away a b z * (horiz z S / 3)) - midX a b) ^ 2 ≤ radius a b ^ 2 := fun t ht => by
    obtain ⟨h4, h5⟩ := col3_between ha hb h1 h2 (hw t ht)
    rw [e] at h4 h5
    refine sq_le_sq' ?_ ?_ <;> rw [hr] <;> unfold midX <;> linarith
  obtain ⟨t, ht, hg⟩ := exists_good (S := S) (z := z)
    (bent_lower (a := a) (b := b) (x := z 0) (h := away a b z * (horiz z S / 3))
      (mul_ne_zero hs0 (by positivity)) hin)
    (fun t ht => by simpa [lower] using ⟨ht.1.ne', hs0, h3.ne'⟩)
    (fun t ht => by
      have := near_col (hw t ht) h3
      rw [show away a b z * t * (horiz z S / 3) = t * (away a b z * (horiz z S / 3)) by ring] at this
      simpa [lower] using this)
    fun h t ht => by
      obtain ⟨h4, h5⟩ := hf h
      have h6 := hin t ht
      have h7 : 0 < t * (horiz z S / 3) := mul_pos ht.1 (by positivity)
      have h8 : (z 0 - midX a b) ^ 2 < (z 0 + t * (away a b z * (horiz z S / 3)) - midX a b) ^ 2 := by
        unfold away
        split_ifs with h
        · nlinarith
        · nlinarith [not_lt.1 h]
      have h9 : √(radius a b ^ 2 - (z 0 + t * (away a b z * (horiz z S / 3)) - midX a b) ^ 2) <
          a 1 - z 1 := by
        rw [Real.sqrt_lt' (by linarith)]
        nlinarith
      show z 1 < a 1 - √(radius a b ^ 2 - (z 0 + t * (away a b z * (horiz z S / 3)) - midX a b) ^ 2)
      linarith
  exact aim_good ⟨(t, t ^ 2), unit2_sq ht, by simp only [e]; exact hg⟩

/-- **Every short move of a robot between the ends in sight is good** (R6): it stays, or its destination is
`Good`, or it makes a long move of the stages 3 to 5. -/
theorem midRule_good {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (h1 : a 0 ≤ z 0) (h2 : z 0 ≤ b 0) (hab : a 0 < b 0) :
    midRule a b z V S = z ∨ Good S z (midRule a b z V S) ∨
      ∃ u, OnCirc a b z ∧ act2 (viewAt a b z V) = .go u ∧
        midRule a b z V S = perform2 a b z S (.go u) := by
  have hc : ∃ q ∈ S, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have hR := rise_good hc hz
  unfold midRule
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
  by_cases c5 : OnCirc a b z
  · rw [ite_eq_left c5]
    have hlt : z 1 < a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
    have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    have c6 := c5
    unfold OnCirc at c6
    have hsq : 0 < (z 1 - a 1) ^ 2 := by
      have : z 1 - a 1 ≠ 0 := sub_ne_zero.2 hlt.ne
      positivity
    have hS : Good S z (shift a b z S) := by
      refine shift_good ha hb (lt_of_le_of_ne h1 fun h => ?_) (lt_of_le_of_ne h2 fun h => ?_)
        fun _ => ⟨hlt, c6⟩
      · rw [hr, ← h] at c6; unfold midX at c6; nlinarith
      · rw [hr, h] at c6; unfold midX at c6; nlinarith
    unfold circleRule
    split_ifs with d1 d2
    · cases h : act2 (viewAt a b z V) with
      | stay => exact Or.inl rfl
      | project => exact Or.inr (Or.inl hS)
      | jump s => exact Or.inl rfl
      | go u => exact Or.inr (Or.inr ⟨u, c5, rfl, rfl⟩)
    · exact Or.inr (Or.inl hS)
    · exact Or.inl rfl
  · rw [ite_eq_right c5]
    unfold looseRule
    split_ifs
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inl (lift_good hc hab (not_lt.1 c4)))

/-- The place chosen by `aim` belongs to two numbers between `0` and `1`. -/
theorem aim_eq (f : ℝ × ℝ → P) : ∃ w, Unit2 w ∧ aim S z f = f w := ⟨_, chooseTwo_unit _, rfl⟩

/-- **The short moves of a robot strictly between the ends in sight stay strictly between their columns.**
The other case is a long move of the stages 3 to 5. -/
theorem midRule_inside {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (ha : a ∈ S) (hb : b ∈ S)
    (h1 : a 0 < z 0) (h2 : z 0 < b 0) :
    (a 0 < midRule a b z V S 0 ∧ midRule a b z V S 0 < b 0) ∨
      ∃ u, OnCirc a b z ∧ act2 (viewAt a b z V) = .go u ∧
        midRule a b z V S = perform2 a b z S (.go u) := by
  have hz : a 0 < z 0 ∧ z 0 < b 0 := ⟨h1, h2⟩
  have hR : a 0 < rise z S 0 ∧ rise z S 0 < b 0 := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]
    unfold rise; rw [e]
    exact col3_between ha hb h1 h2 (abs_lt.2 ⟨by linarith, w1⟩)
  have hL : a 0 < lift a b z S 0 ∧ lift a b z S 0 < b 0 := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => !₂[col3 z S w.1, a 1 + w.2 * (room S (a 1) (radius a b) / 3)]
    unfold lift; rw [e]
    exact col3_between ha hb h1 h2 (abs_lt.2 ⟨by linarith, w1⟩)
  have hS : a 0 < shift a b z S 0 ∧ shift a b z S 0 < b 0 := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => lower a b (col3 z S (away a b z * w.1))
    unfold shift; rw [e]
    refine col3_between ha hb h1 h2 (abs_lt.2 ?_)
    unfold away
    split_ifs <;> constructor <;> linarith
  unfold midRule aboveRule circleRule looseRule
  by_cases c5 : OnCirc a b z
  · cases h : act2 (viewAt a b z V) with
    | go u =>
      split_ifs <;> first
        | exact Or.inl hz | exact Or.inl hR | exact Or.inl hS | exact Or.inl hL
        | exact Or.inr ⟨u, c5, rfl, rfl⟩
    | _ =>
      left
      split_ifs <;> first | exact hz | exact hR | exact hS
  · left
    split_ifs <;> first | exact hz | exact hR | exact hS | exact hL

/-- **A robot in the column of an end in sight, over that end, stays or goes up.** -/
theorem midRule_column {m : ℕ} {a b : P} (V : Finset (P × Fin m)) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (h : (z 0 = a 0 ∧ a 1 < z 1) ∨ (z 0 = b 0 ∧ b 1 < z 1)) :
    midRule a b z V S = z ∨ z 1 < midRule a b z V S 1 := by
  have hR : z 1 < rise z S 1 := by
    obtain ⟨w, ⟨-, w0, -⟩, e⟩ := aim_eq (S := S) (z := z)
      fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]
    have h2 := near_pos ⟨a, ha⟩ hz
    have h3 : 0 < w.2 * (near z S / 3) := by positivity
    unfold rise; rw [e]
    show z 1 < z 1 + w.2 * (near z S / 3)
    linarith
  unfold midRule
  by_cases c1 : ¬ (a 1 = b 1 ∧ a 0 < b 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr hR
    · exact Or.inl rfl
  have hl := (not_not.1 c1).1
  have c4 : a 1 < z 1 := by rcases h with h | h <;> linarith [h.2]
  have hc : ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1 := by
    rcases h with h | h
    · exact ⟨a, ha, h.1.symm, h.2⟩
    · exact ⟨b, hb, h.1.symm, h.2⟩
  rw [ite_eq_right c1, ite_eq_right c4.ne', ite_eq_left c4]
  unfold aboveRule
  split_ifs with d1 d2
  · exact Or.inl rfl
  · exact Or.inr hR
  · exact absurd (Or.inl hc) d2

/-- The destination of an end that goes inside (R9): the free grid point of least index of the side `s`. -/
def innerDest {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (s : ℝ) : P :=
  !₂[midX a b + radius a b * ((viewAt a b z V).grid s (freeIdx (viewAt a b z V) s)).1,
    a 1 + radius a b * ((viewAt a b z V).grid s (freeIdx (viewAt a b z V) s)).2]

theorem endDest_eq {m : ℕ} (a b z : P) (V : Finset (P × Fin m)) (S : Finset P) (s : ℝ) :
    endDest a b z V S s = if Leaves a b z V S s then innerDest a b z V s else z := rfl

/-- **A drop goes outwards and down.**  An end stays, or goes inside, or takes a place that is no higher
than any robot in sight and no nearer to the middle than any column in sight, its own place included. -/
theorem endRule_out {m : ℕ} (V : Finset (P × Fin m)) (hT : LeftTerm z S ∨ RightTerm z S) :
    endRule z V S = z ∨
      (Leaves z (rightEnd S) z V S (-1) ∧ endRule z V S = innerDest z (rightEnd S) z V (-1)) ∨
      (Leaves (leftEnd S) z z V S 1 ∧ endRule z V S = innerDest (leftEnd S) z z V 1) ∨
      ((∀ q ∈ insert z S, endRule z V S 1 ≤ q 1) ∧
        ((LeftTerm z S ∧ ∀ q ∈ insert z S, endRule z V S 0 ≤ q 0) ∨
          (RightTerm z S ∧ ∀ q ∈ insert z S, q 0 ≤ endRule z V S 0))) := by
  have hB : ∀ q ∈ insert z S, bottom (insert z S) ≤ q 1 := fun q hq => Distinct.lowOf_le hq _
  unfold endRule
  simp only [endDest_eq]
  split_ifs with h1 h2 h3 h3 h4 h5
  · exact Or.inr (Or.inl ⟨h3, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · refine Or.inr (Or.inr (Or.inr ⟨hB, Or.inr ⟨h5, fun q hq => ?_⟩⟩))
    have h := Distinct.le_highOf hq fun q : P => q 1 + q 0
    have h' := hB q hq
    simp only at h
    show q 0 ≤ highOf (insert z S) (fun q => q 1 + q 0) - bottom (insert z S)
    linarith
  · refine Or.inr (Or.inr (Or.inr ⟨hB, Or.inl ⟨hT.resolve_right h5, fun q hq => ?_⟩⟩))
    have h := Distinct.le_highOf hq fun q : P => q 1 - q 0
    have h' := hB q hq
    simp only at h
    show bottom (insert z S) - highOf (insert z S) (fun q => q 1 - q 0) ≤ q 0
    linarith

end Existence

/-! ## The program, and its look at the model -/

section Bridge

/-- The rule of the second revision, for every palette. -/
def revisedTwo : RuleFn := fun _ => rule2

theorem revisedTwo_equivariant : Equivariant revisedTwo := fun _ t hl _ z V => rule2_tr hl t z V

/-- **The revised program, second revision**: one program for every number of robots and of colours.  It
reads the palette `m` through the type of the colours (R4). -/
def program2 : ColouredProgram axes_v_opaque.multiplicity.level := programOf revisedTwo

/-- **The step of the second revision.** -/
def revStep2 : StepRule := fun _ _ => stepOf revisedTwo

/-- **The look at the model**: every admitted run of `program2` is a run of `revStep2`. -/
theorem run_eq_revStep2 (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque program2 w j0)
    (he : Admitted axes_v_opaque w e) :
    ∃ s : ℕ → Fin w.n → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧ e.pos 0 = w.start ∧
      ∀ t, e.pos (t + 1) = revStep2 w.n w.m w.col (e.sched t) (s t) (e.pos t) :=
  run_eq_stepOf revisedTwo_equivariant w j0 e he

end Bridge

/-! ## All robots on the semicircle -/

section OnCircle

open Classical

variable {n m : ℕ} {q : Config n} {a b : Fin n} {col : Fin n → Fin m}

theorem onCirc_of_onC (H : Diam q a b) {i : Fin n} (h : OnC (unitOf q a b i)) :
    OnCirc (q a) (q b) (q i) := by
  have hr := H.radius_pos
  unfold OnC unitOf Program.unit at h
  simp only at h
  unfold OnCirc
  field_simp at h
  linarith

/-- **With all robots on the semicircle and in sight, a robot between the ends performs `act2`.** -/
theorem rule2_circle (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) {i : Fin n} (ha : i ≠ a)
    (hb : i ≠ b) : rule2 (q i) (allOthers q col i) =
      perform2 (q a) (q b) (q i) ((allOthers q col i).image Prod.fst) (act2 (viewIn q a b col i)) := by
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
  unfold rule2 midRule circleRule
  simp only
  rw [(ends H ha hb).1, (ends H ha hb).2, ite_eq_right h1, ite_eq_right (not_not.2 ⟨H.level, H.left⟩),
    ite_eq_right hbl.ne, ite_eq_right (not_lt.2 hbl.le), ite_eq_left (onCirc_of_onC H (hC i)),
    ite_eq_left ⟨h2, Or.inl h3⟩, viewAt_all]

theorem k_le_one (hc : ∀ i j, col i = col j) (e e' z : P) (i : Fin n) :
    (viewAt e e' z (allOthers q col i)).k ≤ 1 := by
  unfold View.k
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ho
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 ho'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hu'
  exact hc j j'

/-- **An end on the level of a robot in sight, alone in its column, stays, or goes inside** (R9, R10). -/
theorem rule2_hold {z : P} {V : Finset (P × Fin m)}
    (hT : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst))
    (hs : (∀ x ∈ V.image Prod.fst, x 0 ≠ z 0) ∧ ∃ x ∈ V.image Prod.fst, x 1 = z 1) :
    rule2 z V = if LeftTerm z (V.image Prod.fst)
      then endDest z (rightEnd (V.image Prod.fst)) z V (V.image Prod.fst) (-1)
      else endDest (leftEnd (V.image Prod.fst)) z z V (V.image Prod.fst) 1 := by
  unfold rule2 endRule
  simp only
  rw [ite_eq_left hT, ite_eq_left hs]

/-- **The left end**: it goes to the free grid point of least index of its own half if a robot is on the heir
place there, and else it stays. -/
theorem rule2_left (H : Diam q a b) : rule2 (q a) (allOthers q col a) =
    if Leaves (q a) (q b) (q a) (allOthers q col a) ((allOthers q col a).image Prod.fst) (-1) then
      !₂[midX (q a) (q b) + radius (q a) (q b) *
          ((viewIn q a b col a).grid (-1) (freeIdx (viewIn q a b col a) (-1))).1,
        q a 1 + radius (q a) (q b) *
          ((viewIn q a b col a).grid (-1) (freeIdx (viewIn q a b col a) (-1))).2]
    else q a := by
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
  rw [rule2_hold (Or.inl hL) ⟨fun x hx => ?_, q b, hB, H.level.symm⟩, ite_eq_left hL, hE]
  · unfold endDest; rw [viewAt_all]; rfl
  · obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne'

/-- **The right end**, likewise. -/
theorem rule2_right (H : Diam q a b) : rule2 (q b) (allOthers q col b) =
    if Leaves (q a) (q b) (q b) (allOthers q col b) ((allOthers q col b).image Prod.fst) 1 then
      !₂[midX (q a) (q b) + radius (q a) (q b) *
          ((viewIn q a b col b).grid 1 (freeIdx (viewIn q a b col b) 1)).1,
        q a 1 + radius (q a) (q b) *
          ((viewIn q a b col b).grid 1 (freeIdx (viewIn q a b col b) 1)).2]
    else q b := by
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
  rw [rule2_hold (Or.inr hR) ⟨fun x hx => ?_, q a, hA, H.level⟩, ite_eq_right hL, hE]
  · unfold endDest; rw [viewAt_all]; rfl
  · obtain ⟨l, hl, rfl⟩ := mem_pos.1 hx; exact (hlt l hl).ne

/-- With one colour, nobody on the semicircle moves (G6). -/
theorem rule2_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (i : Fin n) : rule2 (q i) (allOthers q col i) = q i := by
  have hend : ∀ j, ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) → rule2 (q i) (allOthers q col i) = q i := by
    rintro j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [rule2_left H, ite_eq_right fun h => absurd h.2.2.1 (not_lt.2 (k_le_one hc _ _ _ _))]
    · rw [rule2_right H, ite_eq_right fun h => absurd h.2.2.1 (not_lt.2 (k_le_one hc _ _ _ _))]
  by_cases ha : i = a
  · exact hend b (Or.inl ⟨ha, rfl⟩)
  by_cases hb : i = b
  · exact hend a (Or.inr ⟨hb, rfl⟩)
  have hk : (viewIn q a b col i).k ≤ 1 := by
    rw [← viewAt_all]; exact k_le_one hc _ _ _ i
  rw [rule2_circle H hC ha hb]
  unfold act2
  rw [ite_eq_left hk]
  rfl

/-- One colour, all on the semicircle: no step moves anybody. -/
theorem step2_oneColour (H : Diam q a b) (hC : ∀ i, OnC (unitOf q a b i)) (hc : ∀ i j, col i = col j)
    (hsee : ∀ i j, i ≠ j → SeesOpaque q i j) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : stepOf revisedTwo col σ s q = q := by
  funext i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi, destOf, globalView_all hsee]
    show flip (s i) (rule2 _ _) = q i
    rcases hs i with e | e
    · rw [e]; simp only [flip_one]; exact rule2_oneColour H hC hc i
    · rw [e]
      have h := rule2_oneColour (col := col) (diam_mirror H) (fun j => ?_) hc i
      · rw [h]; exact flip_flip (Or.inr rfl) _
      · rw [unitOf_mirror H j]
        have := hC j
        unfold OnC InnerPoint.refl at *
        simp only; linarith
  · rw [stepOf, ite_eq_right hi]

/-- **Repair G6 for the second revision**: with one colour, distinct robots on the semicircle are in the
final configuration.  The separation part is that of `oneColour_revStep`. -/
theorem oneColour_revStep2 : OneColour revStep2 := by
  intro n m col p htw h1 hp hC
  refine ⟨(oneColour_revStep n m col p htw h1 hp hC).1, fun σ s hs => ?_⟩
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => hC.sees hp hij
  obtain ⟨a, b, H, hC⟩ := hC
  have hc : ∀ i j, col i = col j := fun i j => by
    by_contra h; exact h1 ⟨i, j, h⟩
  exact step2_oneColour H hC hc hsee σ hs

end OnCircle

/-! ## The stages of the second revision, as statements -/

section Statements

/-- `a` and `b` are the unique leftmost and the unique rightmost robot. -/
def Ends {n : ℕ} (p : Config n) (a b : Fin n) : Prop :=
  p a 0 < p b 0 ∧ ∀ i, i ≠ a → i ≠ b → p a 0 < p i 0 ∧ p i 0 < p b 0

/-- **Level ends** (goal of the new Lemma 1): unique extreme robots, on one level.  Unlike `Tri`, this asks
nothing of the other robots. -/
def Level {n : ℕ} (p : Config n) : Prop := ∃ a b, Ends p a b ∧ p a 1 = p b 1

/-- What the robot `i` sees, in its own frame with the sign `s`. -/
def seenBy {n m : ℕ} (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : Finset (P × Fin m) :=
  (globalView col p i).image fun o => (flip s o.1, o.2)

/-- **In one step, an end of a `Level` configuration does not drop**, whoever is hidden: it stays, or it goes
inside, to `innerDest`, because of a robot on the heir place of its own side (`Leaves`).  In its own frame it
is the left end if it is `a` and `s = 1`, or `b` and `s = -1`, and the right end otherwise; the other end is the
one that it sees.  This says nothing about the other robots or about later rounds. -/
theorem level_end_stays {n m : ℕ} (col : Fin n → Fin m) {p : Config n}
    {a b : Fin n} (H : Ends p a b) (hl : p a 1 = p b 1) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n}
    (hi : i = a ∨ i = b) :
    let z := flip s (p i)
    let V := seenBy col s p i
    let S := V.image Prod.fst
    destOf revisedTwo col s p i = p i ∨
      ((i = a ∧ s = 1 ∨ i = b ∧ s = -1) ∧ Leaves z (rightEnd S) z V S (-1) ∧
        destOf revisedTwo col s p i = flip s (innerDest z (rightEnd S) z V (-1))) ∨
      ((i = b ∧ s = 1 ∨ i = a ∧ s = -1) ∧ Leaves (leftEnd S) z z V S 1 ∧
        destOf revisedTwo col s p i = flip s (innerDest (leftEnd S) z z V 1)) := by
  intro z V S
  classical
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hside : (∀ j, j ≠ i → p i 0 < p j 0) ∨ ∀ j, j ≠ i → p j 0 < p i 0 := by
    rcases hi with rfl | rfl
    · left; intro j hj
      by_cases h : j = b
      · rw [h]; exact H.1
      · exact (H.2 j hj h).1
    · right; intro j hj
      by_cases h : j = a
      · rw [h]; exact H.1
      · exact (H.2 j h hj).2
  have hcol : ∀ j, j ≠ i → p j 0 ≠ p i 0 := fun j hj => by
    rcases hside with h | h
    · exact (h j hj).ne'
    · exact (h j hj).ne
  have hx : ∀ x, x ∈ ((globalView col p i).image fun o => (flip s o.1, o.2)).image Prod.fst ↔
      ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ flip s (p j) = x := fun x => by
    simp [globalView, and_assoc]
  -- the nearest robot on the level is in sight
  obtain ⟨j, hj, hjl, hsee⟩ : ∃ j, j ≠ i ∧ p j 1 = p i 1 ∧ SeesOpaque p i j := by
    let L : Finset (Fin n) := Finset.univ.filter fun j => j ≠ i ∧ p j 1 = p i 1
    have hL : L.Nonempty := by
      have hab : a ≠ b := fun h => by have := H.1; rw [h] at this; exact lt_irrefl _ this
      rcases hi with rfl | rfl
      · exact ⟨b, by simp [L, hab.symm, hl]⟩
      · exact ⟨a, by simp [L, hab, hl]⟩
    obtain ⟨j, hjL, hmin⟩ := L.exists_min_image (fun j => |p j 0 - p i 0|) hL
    obtain ⟨-, hj, hjl⟩ := Finset.mem_filter.1 hjL
    refine ⟨j, hj, hjl, Distinct.sees_of fun l h1 h2 t t0 t1 e0 e1 => ?_⟩
    have h3 := hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by rw [← e1, hjl]; ring⟩)
    have h4 : 0 < |p j 0 - p i 0| := abs_pos.2 (sub_ne_zero.2 (hcol j hj))
    simp only at h3
    rw [← e0, show p i 0 + t * (p j 0 - p i 0) - p i 0 = t * (p j 0 - p i 0) by ring, abs_mul,
      abs_of_pos t0] at h3
    nlinarith
  have hT : LeftTerm (flip s (p i)) (((globalView col p i).image fun o => (flip s o.1, o.2)).image
      Prod.fst) ∨ RightTerm (flip s (p i)) (((globalView col p i).image fun o =>
        (flip s o.1, o.2)).image Prod.fst) := by
    rcases hs with rfl | rfl <;> rcases hside with h | h
    · left; intro x h'; obtain ⟨l, hl, -, rfl⟩ := (hx x).1 h'
      left; rw [flip_fst, flip_fst]; linarith [h l hl]
    · right; intro x h'; obtain ⟨l, hl, -, rfl⟩ := (hx x).1 h'
      left; rw [flip_fst, flip_fst]; linarith [h l hl]
    · right; intro x h'; obtain ⟨l, hl, -, rfl⟩ := (hx x).1 h'
      left; rw [flip_fst, flip_fst]; linarith [h l hl]
    · left; intro x h'; obtain ⟨l, hl, -, rfl⟩ := (hx x).1 h'
      left; rw [flip_fst, flip_fst]; linarith [h l hl]
  have hold := rule2_hold hT ⟨fun x h' => by
    obtain ⟨l, hl, -, rfl⟩ := (hx x).1 h'
    rw [flip_fst, flip_fst]
    exact fun e => hcol l hl (mul_left_cancel₀ hs0 e), _, (hx _).2 ⟨j, hj, hsee, rfl⟩, by
      rw [flip_snd, flip_snd, hjl]⟩
  have hd : destOf revisedTwo col s p i = flip s (rule2 (flip s (p i))
      ((globalView col p i).image fun o => (flip s o.1, o.2))) := rfl
  have hj' := (hx _).2 ⟨j, hj, hsee, rfl⟩
  have hja : i = a → p i 0 < p j 0 := fun h => by
    subst h
    by_cases h : j = b
    · rw [h]; exact H.1
    · exact (H.2 j hj h).1
  have hjb : i = b → p j 0 < p i 0 := fun h => by
    subst h
    by_cases h : j = a
    · rw [h]; exact H.1
    · exact (H.2 j h hj).2
  have hL : LeftTerm z S → (i = a ∧ s = 1 ∨ i = b ∧ s = -1) := fun h => by
    have h3 : s * p i 0 ≤ s * p j 0 := by
      have := h _ hj'
      rw [flip_fst, flip_fst] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
    rcases hi with e | e <;> rcases hs with e' | e'
    · exact Or.inl ⟨e, e'⟩
    · rw [e'] at h3; linarith [hja e]
    · rw [e'] at h3; linarith [hjb e]
    · exact Or.inr ⟨e, e'⟩
  have hR : RightTerm z S → (i = b ∧ s = 1 ∨ i = a ∧ s = -1) := fun h => by
    have h3 : s * p j 0 ≤ s * p i 0 := by
      have := h _ hj'
      rw [flip_fst, flip_fst] at this
      rcases this with h | ⟨h, -⟩ <;> linarith
    rcases hi with e | e <;> rcases hs with e' | e'
    · rw [e'] at h3; linarith [hja e]
    · exact Or.inr ⟨e, e'⟩
    · exact Or.inl ⟨e, e'⟩
    · rw [e'] at h3; linarith [hjb e]
  rw [hd, hold]
  simp only [endDest_eq]
  split_ifs with h1 h2 h2
  · exact Or.inr (Or.inl ⟨hL h1, h2, rfl⟩)
  · exact Or.inl (flip_flip hs _)
  · exact Or.inr (Or.inr ⟨hR (hT.resolve_left h1), h2, rfl⟩)
  · exact Or.inl (flip_flip hs _)

/-- No robot is on a heir place of level ends, true or false, for the palette `m` and the grid of any number
`k ≤ n` of robots.  Here `e` and `e'` are a true end and any other robot on its level, in the order of their
columns: if that robot hides the other true end, the true end takes it for the other end.  The number `k`
varies, since an end that does not see everybody uses the grid of a smaller number.  On the semicircle all
robots are in sight and no third robot is on the level of the ends, so there only the true ends and `k = n`
count. -/
def NoHeir {n : ℕ} (m : ℕ) (p : Config n) : Prop :=
  ∀ a b, Ends p a b → p a 1 = p b 1 →
    ∀ e e', (e = a ∧ e' ≠ a) ∨ (e' = b ∧ e ≠ b) → p e 1 = p e' 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (k = n ∨ ¬ Circle p) →
        ∀ i, i ≠ e → i ≠ e' → ∀ s : ℝ, (s = 1 ∨ s = -1) →
          unitOf p e e' i ≠ polar s (Real.pi / (2 * ((2 * k * m : ℕ) : ℝ)) / 2) 1

/-- **The flag of repair G9, second form**: the extreme robots have one colour (`SameExt`), and nobody is on
a heir place of the ends, or of an end and another robot on its level (`NoHeir`).  So, if the ends are level, no
end goes inside in the next step, whoever is hidden from it (by hand, NOT PROVED).  For ends that are not level
`NoHeir` says nothing, and that later steps keep the flag is part of the stage lemmas. -/
def SameExt2 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop := SameExt col p ∧ NoHeir m p

/-- The flag `f` holds: nothing for `false`, `SameExt2` for `true`. -/
def Flag2 {n m : ℕ} (f : Bool) (col : Fin n → Fin m) (p : Config n) : Prop := f = true → SameExt2 col p

/-- All robots are on one circle.  So nobody is hidden, and an end that drops goes to the lowest level of all. -/
def OneCircle {n : ℕ} (p : Config n) : Prop :=
  ∃ c : P, ∃ r : ℝ, ∀ i, (p i 0 - c 0) ^ 2 + (p i 1 - c 1) ^ 2 = r ^ 2

/-- The flag `f` at the start of Lemma 1: nothing for `false`; for `true`, `SameExt2` and `OneCircle`.  `SameExt2`
alone does not suffice, since it says nothing about heir places while the ends are not level. -/
def Flag1 {n m : ℕ} (f : Bool) (col : Fin n → Fin m) (p : Config n) : Prop :=
  f = true → SameExt2 col p ∧ OneCircle p

/-- **Sectors partitioned, second form** (goal of Lemma 5): a legal state with all robots on the semicircle,
in which no robot is on a marked slot, every leader shows a quiet code, and of two leaders each shows `1`
or the number of the other one's colour.  So all marks and codes are right for the present leaders. -/
def Sectors2 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop :=
  TwoColours col ∧ Circle p ∧ ∃ a b, Diam p a b ∧ col a = col b ∧ ∀ i, i ≠ a → i ≠ b →
    (Revised.viewOf col 1 p i).Legit ∧
    ((Revised.viewOf col 1 p i).Arc (Revised.viewOf col 1 p i).me ∨
      (Revised.viewOf col 1 p i).mark ((Revised.viewOf col 1 p i).idx (Revised.viewOf col 1 p i).me) = 0) ∧
    ((Revised.viewOf col 1 p i).Arc (Revised.viewOf col 1 p i).me →
      (Revised.viewOf col 1 p i).Quiet ((Revised.viewOf col 1 p i).code (Revised.viewOf col 1 p i).me) ∧
      ∀ o ∈ (Revised.viewOf col 1 p i).arcs,
        (Revised.viewOf col 1 p i).code (Revised.viewOf col 1 p i).me = 1 ∨
        (Revised.viewOf col 1 p i).code (Revised.viewOf col 1 p i).me =
          1 + (Revised.viewOf col 1 p i).rank o.2)

theorem Sectors2.sectors {n m : ℕ} {col : Fin n → Fin m} {p : Config n} (h : Sectors2 col p) :
    Sectors col p := by
  obtain ⟨-, hC, a, b, H, hc, h⟩ := h
  exact ⟨hC, a, b, H, hc, fun i ha hb => (h i ha hb).1⟩

theorem Circle.level {n : ℕ} {p : Config n} (h : Circle p) : Level p := by
  obtain ⟨a, b, H, -⟩ := h
  exact ⟨a, b, ⟨H.left, fun i ha hb => H.between ha hb⟩, H.level⟩

/-- **Lemma 1, second form** (p. 16): from any configuration to level ends.  OPEN: a bound `c n` on the number
of drops of the ends before they are level; in the tests one robot dropped at most 3 times.  With the flag, the
start is on one circle (`Flag1`), as it is after `ReturnG9'`. -/
def Lemma1' (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c (fun _ _ col p => Flag1 f col p)
  (fun _ _ col p => Level p ∧ Flag2 f col p)

/-- **Lemmas 2 and 3, second form** (pp. 18-19): from level ends to the semicircle, or to a legal state of the
last stage.  Robots that misread the ends are not excluded.  Level ends do not drop in one step (`level_end_stays`); OPEN:
how often an end goes inside while a robot outside is hidden from it, after which the ends may drop. -/
def Lemma3' (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => Level p ∧ Flag2 f col p)
  (fun _ _ col p => (Circle p ∧ Flag2 f col p) ∨ (TwoColours col ∧ Legal col p))

/-- **Lemma 4, second form** (p. 20): from the semicircle to the grid points. -/
def Lemma4' (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag2 f col p)
  (fun _ _ col p => Grid col p ∧ Flag2 f col p)

/-- **The return of repair G9, second form**: from the grid points to extreme robots of one colour, in any
configuration on one circle.  The start may show any code, so one wrong heir may come from the start. -/
def ReturnG9' (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid col p) (fun _ _ col p => SameExt2 col p ∧ OneCircle p)

/-- **Lemma 5, second form** (p. 21): from the grid points, with ends of one colour, to the sectors with
right marks and codes, or at once to the final configuration. -/
def Lemma5' (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid col p ∧ SameExt2 col p)
  (fun n m col p => Done St n m col p ∨ Sectors2 col p)

/-- **The return of repair G13, second form**: a legal state, however it was reached and whatever its marks
are, ends in the final configuration, or all robots are on the semicircle again. -/
def ReturnG13' (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Legal col p)
  (fun n m col p => Done St n m col p ∨ (Circle p ∧ SameExt2 col p))

/-- **Lemma 6, second form** (p. 22): from the sectors, with right marks and codes, to the concentric
semicircles. -/
def Lemma6' (St : StepRule) (c : ℕ) : Prop := LeadsTo St c (fun _ _ col p => Sectors2 col p) (Done St)

/-- **All statements about the stages of the second revision**, with one constant.  `KeepsDistinct` is that of
`Stages`. -/
structure StageProps2 (St : StepRule) (c : ℕ) : Prop where
  distinct : KeepsDistinct St
  oneColour : OneColour St
  lemma1 : Lemma1' St c
  lemma3 : Lemma3' St c
  lemma4 : Lemma4' St c
  returnG9 : ReturnG9' St c
  lemma5 : Lemma5' St c
  returnG13 : ReturnG13' St c
  lemma6 : Lemma6' St c

end Statements

/-! ## The assembly -/

section Assembly

variable {St : StepRule} {c : ℕ}

/-- **The stages up to the grid points**, once. -/
theorem to_grid2 (h : StageProps2 St c) (f : Bool) :
    LeadsTo St (4 * c) (fun _ _ col p => Flag1 f col p) fun n m col p =>
      Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ Flag2 f col p) := by
  have e1 : LeadsTo St c (fun _ _ col p => Flag1 f col p)
      fun n m col p => Done St n m col p ∨ (Level p ∧ Flag2 f col p) :=
    (h.lemma1 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e2 : LeadsTo St c (fun _ _ col p => Level p ∧ Flag2 f col p)
      fun n m col p => Done St n m col p ∨
        ((Circle p ∧ Flag2 f col p) ∨ (TwoColours col ∧ Legal col p)) :=
    (h.lemma3 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St c (fun _ _ col p => (Circle p ∧ Flag2 f col p) ∨ (TwoColours col ∧ Legal col p))
      fun n m col p => Done St n m col p ∨ (Circle p ∧ Flag2 f col p) :=
    LeadsTo.or (LeadsTo.of_imp fun _ _ _ _ h => Or.inr h)
      (h.returnG13.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => h.imp id fun h => ⟨h.1, fun _ => h.2⟩)
  have e4 : LeadsTo St c (fun _ _ col p => Circle p ∧ Flag2 f col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ Flag2 f col p) := by
    intro n m col σ p hr t T hA hT
    by_cases h2 : TwoColours col
    · obtain ⟨u, h3, h4, h5⟩ := h.lemma4 f n m col σ p hr t T ⟨h2, hA⟩ hT
      exact ⟨u, h3, h4, Or.inr ⟨h2, h5⟩⟩
    · exact ⟨t, le_rfl, hT.le, Or.inl (h.oneColour n m col (p t) hr.twice h2 (hr.inj t) hA.1)⟩
  exact (((e1.trans_or e2).trans_or e3).trans_or e4).mono (by omega)

/-- **From any configuration to the final one in `11 * c * n` epochs.**  The grid points are reached at most
twice: before and after the return of G9. -/
theorem to_done2 (h : StageProps2 St c) : LeadsTo St (11 * c) (fun _ _ _ _ => True) (Done St) := by
  have e1 : LeadsTo St (4 * c) (fun _ _ _ _ => True)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p) :=
    (to_grid2 h false).imp (fun _ _ _ _ _ h => by cases h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1⟩
  have e2 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid col p)
      fun n m col p => Done St n m col p ∨ (SameExt2 col p ∧ OneCircle p) :=
    h.returnG9.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St (4 * c) (fun _ _ col p => SameExt2 col p ∧ OneCircle p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ SameExt2 col p) :=
    (to_grid2 h true).imp (fun _ _ _ _ h _ => h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1, h.2.2 rfl⟩
  have e5 : LeadsTo St c (fun _ _ col p => Sectors2 col p)
      fun n m col p => Done St n m col p ∨ Done St n m col p :=
    h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h
  exact ((((e1.trans_or e2).trans_or e3).trans_or h.lemma5).trans_or e5).mono (by omega) |>.imp
    (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id

/-- **The assembly**, for any step rule: the statements about the stages give, in every abstract run from a
well-formed start, a stationary separated configuration after `11 * c * n` epochs. -/
theorem holdsFrom_of_stages2 (h : StageProps2 St c) (w : model_v_opaque.World)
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
  obtain ⟨u, -, huT, hsep, hfix⟩ := to_done2 h _ _ _ σ p hr 0 T trivial hT
  refine holdsFrom_monotone w.1.col p huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- **The assembly for the second revision**: the statements about its stages give `Theorem1`.  The hypothesis
is proved nowhere here; `oneColour_revStep2` proves one of its nine parts. -/
theorem theorem1_of_stages2 (h : StageProps2 revStep2 c) : Theorem1 :=
  theorem1_of_rule revisedTwo_equivariant (11 * c) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_of_stages2 h w σ s p hσ hs h0 hp T hT

/-- Sanity: the hypotheses of the statements can hold: two robots on one level and staying there are a run
of the second revision, with level ends, the flag, and on one circle. -/
theorem pair_run2 : Level pair ∧ SameExt2 (fun _ => (0 : Fin 1)) pair ∧ OneCircle pair ∧
    Run revStep2 (fun _ => (0 : Fin 1)) (fun _ => Set.univ) fun _ => pair := by
  obtain ⟨hC, hr⟩ := pair_run
  have hE : Ends pair 0 1 := ⟨by simp [pair], fun i h0 h1 => by
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1⟩
  refine ⟨⟨0, 1, hE, by simp [pair]⟩, ⟨⟨0, 1, hE.1, rfl, hE.2⟩, ?_⟩, ⟨!₂[0, 0], 1, ?_⟩, hr.twice, hr.ssync, hr.inj,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩⟩
  · intro a b _ _ e e' he _ _ _ _ _ i h1 h2
    have h3 : e ≠ e' := by
      rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact h.symm
      · exact h
    exfalso; omega
  · intro i; fin_cases i <;> simp [pair]
  · exact ((oneColour_revStep2 2 1 _ pair hr.twice (fun ⟨_, _, h⟩ => h rfl) (hr.inj 0) hC).2 _ _
      fun _ => Or.inl rfl).symm

end Assembly

end

end MobilityMatters.Survey.Separation.Opaque.RevisedTwo
