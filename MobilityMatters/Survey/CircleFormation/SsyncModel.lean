module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.CircleFormation.Ssync

@[expose] public section

/-!
# Circle formation: the model of the variant `ssync` (SSYNC, oblivious, disoriented, non-rigid)

Hand-written leaf model over the plane engine (hub task #6903, contract approved 24 Dec 2026).

**Sources.** [Defago2002Circle] (goal p. 97, step cap of one local unit p. 98, Theorem 2) and
[Defago2008NonUniform] (Problem 3.2, p. 8; Theorem 5.15, p. 20; chirality p. 6; step cap p. 7).

**What the model says.**
* `Algo`: one deterministic, oblivious program for every team size (`PlaneUniformProgram`).
* `World`: a team of `k ≥ 2` robots at distinct points (the pattern field is not read by the goal).
* `Solves`: the goal on **every** admitted fair run, for every choice of frames and stops.
* Frames: any similarity, reflections included, new at each *Look* (no chirality, no common unit).
* Moves: non-rigid with `δ = 1`; the program does not know `δ`, and with frames of every scale this
  stands for an unknown `δ`.
* `team`: the number `k` of robots; `size`: the number of distinct start points; `colours`: the lights
  of the program, `0` for an oblivious one; `time`: the least uniform number of epochs after which the
  goal holds for ever.  The rows read time only as `finite`, which puts **no** constraint on it, and no
  time bound is claimed.  `bits = 0` is the engine's constant; no state survives a cycle here, so it
  hides no cost.  `edges = degree = 0` have no meaning in the plane and no row reads them.
* `n = 1` is **outside the model**: the team value `.any` of the engine means `2 ≤ k`
  (`Problems/Other.lean`), so one robot is not an instance and is NOT FORMALISED as a row instance.

**Goal and deviations.** `GoalSsync = GoalOnCircle`: the robots may keep moving on the circle.  The
model is **stronger** than both sources: no step cap (the adversary stops a move anywhere after
`δ`) and no chirality.  The preconditioned rows of hub task #352 (C) are not part of this file.

| item | Lean name | status |
|---|---|---|
| the model of `ssync` | `model_ssync` | DEFINED |
| it carries the survey's assumptions | `model_ssync_assumptions` | PROVED |
| admitted instance (three robots on the unit circle), solver, failing algorithm | `SsyncSolver.lean` | PROVED there |
-/

namespace MobilityMatters.Survey.CircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant `ssync`: the survey's assumptions, and the plane defaults for the rest. -/
def axes_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant `ssync`: the robots are eventually and for ever at distinct points of one fixed circle (`GoalSsync`). -/
def goal_ssync : PlaneGoal where
  family := .circleFormation
  reading := .goal
  measure := .rounds
  team := .any
  circleOnCircle := true

/-- The **meanings of the assumptions** of the variant `ssync`. -/
noncomputable def parts_ssync : Compose.Parts where
  body := Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := Assemble.Plane.Assumptions.Family.CircleFormation.Goal.meaning goal_ssync

/-- The **model** of the variant `ssync` of circle formation. -/
noncomputable def model_ssync : Model :=
  Compose.composeT axes_ssync goal_ssync parts_ssync rfl

/-- The model carries exactly the assumptions the survey records for the variant. -/
theorem model_ssync_assumptions : model_ssync.assumptions = Claims.circle_formation.assumptions_ssync := by decide

end MobilityMatters.Survey.CircleFormation.Models
