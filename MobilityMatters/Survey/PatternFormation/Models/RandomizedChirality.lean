module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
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
# The model of the variant `randomized_chirality` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Randomized, ASYNC, chirality" of the family
`pattern-formation`, as the survey records them: `algorithm = randomized`,
`body = point`, `faults = none`, `frames = chirality`,
`opacity = transparent`, `visibility = unlimited`. The axes the variant does
not record are the defaults of the family. -/
def axes_randomized_chirality : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Randomized, ASYNC, chirality" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2). -/
def goal_randomized_chirality : PlaneGoal where
  family := .patternFormation
  reading := .direct
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Randomized, ASYNC,
chirality" of the family `pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_randomized_chirality : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_randomized_chirality

/-- The **model** of the variant "Randomized, ASYNC, chirality" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2).

**[Yamauchi2014Randomized], Thm 5 (§4 p.151), and its model (§2
pp.140–141)** (hub task 308, coordinator ruling of 25 Nov 2026).

* Anonymous oblivious point robots, unlimited transparent visibility,
  distinct initial positions, fair ASYNC and non-rigid moves with unknown
  minimum progress (`nonRigid 1` after scaling). Right-handed local frames
  use arbitrary units and can change at activation
  (PE-frames-per-activation).
* The target is a set (`patternSet`). The paper requires direct similarity
  from some time on (`GoalDirect`). The source's n ≥ 5 belongs to the row
  and was missing from the withdrawn declaration's team bound.
* The paper requires strict progress during a move. The ASYNC engine permits
  pauses. The source provides independent private random rationals, and the
  adversary may adapt to draws after they occur. The generated model gives
  the program state `Unit` and has no probability-1 reading
  (PE-random-tape).
* The result and its zero-colour upper bound are NOT STATED. The second
  phase uses [Fujinaga2015Pattern], whose proof [Cicerone2019Asynchronous]
  §1.1 disputes.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_randomized_chirality goal_randomized_chirality`
-- of the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_randomized_chirality : Model :=
  Assemble.Plane.Compose.composeT axes_randomized_chirality goal_randomized_chirality parts_randomized_chirality rfl

/-- The team belongs to the instance. -/
theorem model_randomized_chirality_teamAt (u : model_randomized_chirality.Algo) (w : model_randomized_chirality.World) :
    model_randomized_chirality.teamAt u w = model_randomized_chirality.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
