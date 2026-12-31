module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `randomized` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Randomized, ASYNC, no agreement" of the
family `pattern-formation`, as the survey records them:
`algorithm = randomized`, `body = point`, `faults = none`,
`opacity = transparent`, `visibility = unlimited`. The axes the variant does
not record are the defaults of the family. -/
def axes_randomized : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Randomized, ASYNC, no agreement" of the
family `pattern-formation`: the robots form the pattern of the instance and
keep it ([Suzuki1999Formation], §2). -/
def goal_randomized : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Randomized, ASYNC, no
agreement" of the family `pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_randomized : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_randomized

/-- The **model** of the variant "Randomized, ASYNC, no agreement" of the
family `pattern-formation`: the robots form the pattern of the instance and
keep it ([Suzuki1999Formation], §2).

**[Bramas2016Probabilistic], Thm 1 (§3 p.4), and its model (§2 p.3)** (hub
task 308, coordinator ruling of 25 Nov 2026).

* Anonymous oblivious point robots, unlimited transparent visibility,
  distinct initial positions, fair ASYNC and non-rigid moves with unknown
  minimum progress. Read as `nonRigid 1` after scaling (hub task 254). No
  common orientation or chirality and no multiplicity detection. The engine
  chooses frames per activation (PE-frames-per-activation); the source
  leaves frame persistence unstated.
* The paper requires a fixed final configuration similar to the target, with
  reflections allowed (`GoalTerminating`). The multiset target may have
  multiplicities. The exclusion of a single-point target and the team bound
  n ≥ 5 belong to the source row.
* The source uses a fresh private bit per cycle. In the generated model an
  oblivious robot has state `Unit` and the randomized label provides no
  coins (PE-random-tape). The result and its zero-colour upper bound are NOT
  STATED. [Cicerone2019Asynchronous] p.1 disputes the source proof.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_randomized goal_randomized` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_randomized : Model :=
  Assemble.Plane.Compose.composeT axes_randomized goal_randomized parts_randomized rfl

/-- The team belongs to the instance. -/
theorem model_randomized_teamAt (u : model_randomized.Algo) (w : model_randomized.World) :
    model_randomized.teamAt u w = model_randomized.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
