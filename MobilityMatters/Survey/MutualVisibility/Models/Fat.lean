module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fat` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Fat robots, ASYNC, rigid, one axis" of the
family `mutual-visibility`, as the survey records them: `body = fat`,
`faults = none`, `frames = one-axis`, `memory = lights`, `movement = rigid`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **unit of distance** of the frames is `known`
(`PlaneUnit`; not an assumption the survey records, routed from the source):
[Bhagat2024Fat] §2 p. 85: "Each robot knows that all of them have unit radius"
(the robots' common radius 1 is the model's radius 1). -/
def axes_fat : PlaneAxes where
  body := .fat
  scheduler := .async
  memory := .lights
  frames := .oneAxis
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  fatBoundarySight := true
  unit := .known
  recorded := ["body"]

/-- The **goal** of the variant "Fat robots, ASYNC, rigid, one axis" of the
family `mutual-visibility`: the fat robots (unit discs) never overlap and
reach a configuration in which every robot sees every other one (`GoalFat`).
-/
def goal_fat : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .fat

/-- The **meanings of the assumptions** of the variant "Fat robots, ASYNC,
rigid, one axis" of the family `mutual-visibility`: one value file per axis of
the model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_fat : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.boundaryMeaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.boundaryMeaning goal_fat

/-- The **model** of the variant "Fat robots, ASYNC, rigid, one axis" of the
family `mutual-visibility`: the fat robots (unit discs) never overlap and
reach a configuration in which every robot sees every other one (`GoalFat`).

**The assumptions of [Bhagat2024Fat] §§1.1-2 pp. 84-86, Theorem 1 and Lemma
3.17 p. 93, and their Lean reading** (hub task 290, ruling of 25 Nov 2026).

* n ≥ 3 fat robots, unit discs, anonymous, autonomous, opaque, one common
  algorithm, n not known (§2 p. 85 "they do not have any knowledge of n"):
  `body = fat` (closed discs of radius 1), one program for every team
  written without the team size (`composeT`, `Knowledge.nothing` ); the row
  reads the team class n ≥ 3; `M.size w = M.team w` on every admitted world
  because starts are injective;
* start: stationary, all lights off (§2 p. 85), touching allowed (p. 86
  "allows all the initial configurations in which a robot touches one or
  more robots"): `FatConfig` starts (`2 ≤ dist` of the centres,
  `Plane/Robots.lean` ), the program's uniform initial light;
* the unit: "Each robot knows that all of them have unit radius" (§2 p. 85):
  `unit = known` (`PLANE_UNIT_ROUTING`, #290 finding 4);
* lights (LUMI), persistent and externally visible, otherwise oblivious (§2
  p. 85): `memory = lights`, the colour count is the program's palette; the
  source counts "only O(1)" colours and gives no total;
* ASYNC, rigid moves (§2 p. 85): the event runs (look, compute, progress
  along the segment, arrive), `movement = rigid`; one-axis agreement, signed
  Y axis, X orientation free (§2 p. 85): `frames = oneAxis`
  (`Plane/Frames.lean`); no faults;
* time: rounds in which every robot completes a cycle (§1.1 p. 84), the
  model's full-team epochs (`EpochOn`); Theorem 1 gives O(n); the goal
  record's `measure := .rounds` is not read;
* Bhagat §2 p.86 defines sight by a segment between boundary points missing
  every third circumference. The Look and goal use the closed-disc check,
  including contact at the endpoints.
* Bhagat calls contact during a move a collision and exempts contact after
  arrival. The touchAtRest route exempts only the common start pair of two
  robots touching at the step start, so a robot may leave a contact. Every
  other swept pair needs strict separation when either robot moves. It is
  stricter for contact at arrival.
* **model-fidelity qualification, completion**: the source's robots test
  completion locally and terminate (§3.6 pp. 92-93); the model has no halt
  (`terminate` not routed) and the event goal `.fat` asks for a sight
  configuration once, by the time bound;
* The upper row and colour optimality stay STATED ONLY. Swept safety is
  stricter at arrival and the engine goal still asks for sight once. The
  source tests completion locally.
* the open questions (non-rigid, SSYNC and ASYNC extensions of
  [Alsaedi2022Fat]; non-rigid ASYNC without axis agreement, [Bhagat2024Fat]
  §4 p. 93) concern other variants and are text only (`OPEN_NOT_STATED` of
  `scripts/formalize.py` );
* the recorded axes (#290 follow-up 2): `axes_fat.recorded := ["body"]`
  lists only the axes the survey records at their level-0 value
  (`PlaneAxes.recorded`); `faults = none`, `frames`, `memory`, `movement`
  and `visibility` differ from level 0 and enter the assumptions anyway, and
  the scheduler (ASYNC, the level-0 value) is the source's and not recorded
  by the survey, so the model's assumptions are the six of
  `assumptions_fat`;
* sanity facts (#290 contract part 10/11, checked in a scratch file, not in
  the library: `ownscratch/lane3/t290/Sanity.lean` ): the idle program meets
  the goal on the admitted team of three at (0,0), (6,0), (0,6)
  (`fat_success`), and fails on (0,0), (3,0), (6,0) in a fair event run
  (`fat_failure`); checked before the unit routing, which the idle program
  does not read.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat goal_fat` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat : Model :=
  Assemble.Plane.Compose.composeT axes_fat goal_fat parts_fat rfl (some .touchAtRest)

/-- The team belongs to the instance. -/
theorem model_fat_teamAt (u : model_fat.Algo) (w : model_fat.World) :
    model_fat.teamAt u w = model_fat.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
