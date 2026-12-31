module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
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
# The model of the variant `fat_fsync` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Fat robots, FSYNC, rigid" of the family
`mutual-visibility`, as the survey records them: `body = fat`,
`faults = none`, `memory = lights`, `movement = rigid`, `scheduler = fsync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **unit of distance** of the frames is `known`
(`PlaneUnit`; not an assumption the survey records, routed from the source):
[Sharma2018Fat] p. 2: "The robots are disoriented ... but have a common unit
of measure provided by the common unit diameter of robots"; [Alsaedi2022Fat]
§2 p. 4: "Since all the robots are of unit size, they agree implicitly on the
unit of measure" (the sources' diameter 1 is the model's radius 1, a rescaling
once the unit is common). -/
def axes_fat_fsync : PlaneAxes where
  body := .fat
  scheduler := .fsync
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  recorded := ["body"]

/-- The **goal** of the variant "Fat robots, FSYNC, rigid" of the family
`mutual-visibility`: the fat robots (unit discs) never overlap and reach a
configuration in which every robot sees every other one (`GoalFat`). -/
def goal_fat_fsync : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .fat

/-- The **meanings of the assumptions** of the variant "Fat robots, FSYNC,
rigid" of the family `mutual-visibility`: one value file per axis of the model
and the goal of the family, read with the variant's goal record (the split of
the engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026).
-/
noncomputable def parts_fat_fsync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_fat_fsync

/-- The **model** of the variant "Fat robots, FSYNC, rigid" of the family
`mutual-visibility`: the fat robots (unit discs) never overlap and reach a
configuration in which every robot sees every other one (`GoalFat`).

**The assumptions of [Sharma2018Fat] §§1-2 pp. 1-2 and [Alsaedi2022Fat] §2
pp. 4-5, and their Lean reading** (hub task 291, ruling of 25 Nov 2026).

* fat robots, unit discs, anonymous, deterministic, one common algorithm, n
  not known (Sharma p. 2; Alsaedi p. 4): `body = fat` (closed discs of
  radius 1), one program for every team written without the team size
  (`composeT`, `Knowledge.nothing` );
* team sizes: [Sharma2018Fat] Theorem 1.1 admits every N ≥ 1; the model's
  `team = any` is n ≥ 2 (`Team.any`, `Problems/Other.lean` ), so the upper
  rows cover fewer teams than the source and are implied by it there; one
  robot is solved at once (no engine change; review finding 8);
* Sharma Thm 1.1 says "without touching each other": the Sharma sibling has
  a strict start. Alsaedi p.5 gives distance ≥ 1 in diameter units at all
  times: the Alsaedi sibling admits touching and uses that inequality. The
  base variant retains its legacy start and goal.
* the unit: common, the robots' size (Sharma p. 2 "common unit of measure
  provided by the common unit diameter"; Alsaedi p. 4 "agree implicitly on
  the unit of measure"): `unit = known` (`PLANE_UNIT_ROUTING`, #291 M1); the
  sources' diameter 1 is the model's radius 1, a rescaling once the unit is
  common;
* lights (LUMI), persistent and visible: `memory = lights`, the colour count
  is the program's palette;
* FSYNC, rigid moves, no chirality (Sharma p. 2 "we do not assume it";
  Alsaedi p. 4): `scheduler = fsync`, `movement = rigid`, `frames = none`;
  time in rounds;
* Sharma p.2 describes obstruction in the line of sight without fixing
  endpoints. The Sharma route keeps centre sight. Alsaedi §2 p.4 uses a
  boundary segment which "does not intersect any other robot". The Alsaedi
  route uses the closed-disc check for Look and goal.
* Sharma p.2 says the paths cannot cross. The strict swept reading
  additionally requires positive clearance throughout. Alsaedi p.4 calls a
  shared point of the bounding circles a collision, in tension with p.5
  allowing distance ≥ 1. The Alsaedi route formalises the inequality, with
  the tension unresolved. Independent swept timing is stronger than
  common-progress motion. Both upper rows remain STATED ONLY.
* termination: the goal `GoalFat` asks for a sight configuration once (no
  stillness, no halt);
* NOT STATED: the one-colour lower bound (inherited from point robots,
  [Alsaedi2022Fat] pp. 3, 16, not reproved for discs; the point argument
  [DiLuna2017Mutual] §7 p. 55 needs irrevocable termination; reviewed table
  `RESULT_NOT_STATED` of `scripts/formalize.py` ); the colour optimality
  states its upper half only (`_upper`, `COLOUR_TIGHT_UPPER_ONLY`,
  `TightnessLedger.json` ); restated after engine tasks #718 and #1405;
* sanity facts (#291 contract part 4/4, argued): the idle one-colour program
  meets the goal on the admitted team of two at (0,0), (4,0) (`SeesFat`
  vacuous, `GoalFat` at round 0), and fails on (0,0), (4,0), (8,0), where
  the middle disc meets the open segment between the outer centres in every
  round.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat_fsync goal_fat_fsync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat_fsync : Model :=
  Assemble.Plane.Compose.composeT axes_fat_fsync goal_fat_fsync parts_fat_fsync rfl

/-- The team belongs to the instance. -/
theorem model_fat_fsync_teamAt (u : model_fat_fsync.Algo) (w : model_fat_fsync.World) :
    model_fat_fsync.teamAt u w = model_fat_fsync.team w := rfl

/-- The axes for the Sharma source model: `axes_fat_fsync` with
`fatBoundarySight := false`, so sight is read by centre sight (`SeesFat`)
rather than boundary-point sight. Every other axis is unchanged from
`axes_fat_fsync`. -/
def axes_fat_fsync_sharma : PlaneAxes :=
  { axes_fat_fsync with fatBoundarySight := false }

/-- The parts for the Sharma source model: `parts_fat_fsync` with the goal
meaning reset to
`MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_fat_fsync`
(centre sight), then `.withStrictFatStart`, which additionally requires
`StrictFatConfig` of the start configuration. Used with
`axes_fat_fsync_sharma` in `model_fat_fsync_sharma`. -/
noncomputable def parts_fat_fsync_sharma : Assemble.Plane.Compose.Parts :=
  ({ parts_fat_fsync with
      goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_fat_fsync } : Assemble.Plane.Compose.Parts).withStrictFatStart

/-- Source model for `obligation_Sharma2018Fat_fat_fsync_0`, with strict
start, centre sight and contact rule `noTouch` (hub #1482). -/
noncomputable def model_fat_fsync_sharma : Model :=
  Assemble.Plane.Compose.composeT axes_fat_fsync_sharma goal_fat_fsync parts_fat_fsync_sharma rfl (some .noTouch)

/-- The axes for the Alsaedi source model: `axes_fat_fsync` with
`fatBoundarySight := true`, so sight is read by boundary-point sight
(`SeesFatBoundary`) for an opaque fat body. Every other axis is unchanged from
`axes_fat_fsync`. -/
def axes_fat_fsync_alsaedi : PlaneAxes :=
  { axes_fat_fsync with fatBoundarySight := true }

/-- The parts for the Alsaedi source model: `parts_fat_fsync` with `body`
replaced by
`MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.boundaryMeaning`
(boundary-point sight) and with the goal meaning reset to
`MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.boundaryMeaning goal_fat_fsync`
(boundary-point sight); the start is not made strict, so touching starts are
retained. Used with `axes_fat_fsync_alsaedi` in `model_fat_fsync_alsaedi`. -/
noncomputable def parts_fat_fsync_alsaedi : Assemble.Plane.Compose.Parts :=
  ({ parts_fat_fsync with
      body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.boundaryMeaning
      goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.boundaryMeaning goal_fat_fsync } : Assemble.Plane.Compose.Parts)

/-- Source model for `obligation_Alsaedi2022Fat_fat_fsync_1`,
`obligation_optimal_colours_fat_fsync_upper`, with touching start, boundary
sight and contact rule `touchAllowed` (hub #1482). -/
noncomputable def model_fat_fsync_alsaedi : Model :=
  Assemble.Plane.Compose.composeT axes_fat_fsync_alsaedi goal_fat_fsync parts_fat_fsync_alsaedi rfl (some .touchAllowed)

end MobilityMatters.Survey.MutualVisibility.Models
