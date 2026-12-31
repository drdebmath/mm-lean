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
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ssync` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "SSYNC, oblivious" of the family
`uniform-circle-formation`, as the survey records them: `body = point`,
`faults = none`, `opacity = transparent`, `scheduler = ssync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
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

/-- The **goal** of the variant "SSYNC, oblivious" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2). -/
def goal_ssync : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "SSYNC, oblivious" of
the family `uniform-circle-formation`: one value file per axis of the model
and the goal of the family, read with the variant's goal record (the split of
the engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026).
-/
noncomputable def parts_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal.meaning goal_ssync

/-- The **model** of the variant "SSYNC, oblivious" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2).

**The assumptions of [Dieudonne2008Circle] and their Lean reading** (hub
task 323, coordinator ruling of 23 Nov 2026; the arXiv version cs/0607060v1
was checked, the TAAS 2008 version is not on file). Robots are points of the
Euclidean plane ("Each robot r_i, viewed as a point in the Euclidean plane",
§2 p.3): `body := .point`. Scheduler: "At each instant t_j the scheduler
arbitrarily activates a (non empty) set of robots. Fairness means that every
robot is infinitely often activated" (p.3): `scheduler := .ssync`
(`IsSSync`). Robots are oblivious, uniform and anonymous, the algorithm
deterministic (p.3, Theorem 16): `memory := .oblivious`,
`ids := .anonymous`, `algorithm := .deterministic`. Frames: no agreement on
the axes, the orientation or the unit, possibly opposite clockwise
directions (p.3, p.12): `frames := .none` (every similarity, reflections
included). Movement: the paper adopts the SSM model of [SY96] (§2 p.3),
whose moves are non-rigid: `movement := .nonRigid 1` (`δ = 1`, harmless
under the scale-free frames). Co-location is allowed, without multiplicity
detection (p.3): `multiplicity := .none`; visibility unlimited, robots
transparent, no faults.

Start: distinct initial positions (p.4), `Function.Injective` of the start.
Goal: a regular polygon with `n` vertices (Definition 1, p.3) formed in
finite time (the CFP, p.4); `FormsRegularPolygon` also asks the robots to
stay, which Algorithm 1 (p.10) and [Kat05] do (the family's goal). Team
`n > 2` (p.4): `team := .threePlus`. Time: rounds; the source proves finite
time only.

Rows: the result row is stated on the source's exact team class, `n ≥ 3` and
`n ∉ {4, 6, 8}` (Theorem 16 p.10; §5 p.14 leaves 4, 6, 8 open), as
`ClaimTOn` (changed by design: the survey's "n ≥ 5" admits 6 and 8 and drops
3). The colours row (no lights, every n ≥ 3) rests on [Flocchini2017Uniform]
(ASYNC, oblivious, non-rigid, no chirality, hence also SSYNC), which defers
n = 4 to [Mamino2016Square] ("the case with four robots has been solved
separately", p.2); one program that dispatches on n covers every n ≥ 3.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_ssync goal_ssync` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_ssync goal_ssync parts_ssync rfl

/-- The team belongs to the instance. -/
theorem model_ssync_teamAt (u : model_ssync.Algo) (w : model_ssync.World) :
    model_ssync.teamAt u w = model_ssync.team w := rfl

end MobilityMatters.Survey.UniformCircleFormation.Models
