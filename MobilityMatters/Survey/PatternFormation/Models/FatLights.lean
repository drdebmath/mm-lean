module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fat_lights` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Opaque fat robots with lights, ASYNC, one
axis" of the family `pattern-formation`, as the survey records them:
`body = fat`, `faults = none`, `frames = one-axis`, `memory = lights`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **unit of distance** of the frames is `known`
(`PlaneUnit`; not an assumption the survey records, routed from the source):
[Bose2020Fat] §2 p.2: "agree on the unit of length as the diameter of the
robots"; rescaled to radius units. -/
def axes_fat_lights : PlaneAxes where
  body := .fat
  scheduler := .async
  memory := .lights
  frames := .oneAxis
  movement := .nonRigid 1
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

/-- The **goal** of the variant "Opaque fat robots with lights, ASYNC, one
axis" of the family `pattern-formation`: the fat robots (unit discs) never
overlap, and they stop at a configuration similar to the pattern of the
instance, a set of distinct points (`GoalFat`). -/
def goal_fat_lights : PlaneGoal where
  family := .patternFormation
  reading := .fat
  measure := .rounds
  team := .threePlus
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Opaque fat robots with
lights, ASYNC, one axis" of the family `pattern-formation`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fat_lights : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.boundaryMeaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_fat_lights

/-- The **model** of the variant "Opaque fat robots with lights, ASYNC, one
axis" of the family `pattern-formation`: the fat robots (unit discs) never
overlap, and they stop at a configuration similar to the pattern of the
instance, a set of distinct points (`GoalFat`).

**The model of [Bose2020Fat] (Thm 1) and its reading here** (hub task 306).

* n >= 3 opaque discs of diameter 1, ASYNC, lights with 10 colours all off
  at start, agreement on the direction and orientation of one axis (§2,
  arXiv 1910.02706 p.3): `oneAxisFrames` (North), `Body fat`,
  `team threePlus`;
* Bose §2 pp.2–3 uses unit-diameter discs and says the robots "agree on the
  unit of length". The model uses radius units and known scales. A point is
  visible via an unobstructed segment from a boundary point. The opaque Look
  uses boundary-point sight.
* non-rigid moves with an unknown fixed δ (§2): `.nonRigid 1`; with the unit
  `known` δ = 1 global unit, half a diameter, a specialisation, so the row
  is implied by the source, not equal to it;
* local frames are re-chosen by the engine at every activation (engine
  finding PE-frames-per-activation, hub task 1407); the source does not
  state that they persist (hub task 305 F6 wording);
* The model retains its set-pattern, stop and sampled nonoverlap readings
  and adds swept nonoverlap with touching allowed. Bose §2 gives no stricter
  contact convention. Move duration is "finite but unbounded, unpredictable"
  under adversarial ASYNC.
* the row: Thm 1 (p.4) "solvable if and only if the initial configuration is
  not symmetric with respect to a line K which 1) is parallel to the agreed
  axis and 2) does not pass through the center of any robot"; stated on the
  class `¬ MirrorPairedStart` (the agreed axis is North, so K is vertical),
  **sufficiency half only**; the necessity half (Bose2021Opaque Thm 2) is a
  follow-up;
* Θ(n) moves (Thm 8, under SSYNC and rigid moves) is not a row; time
  `Bound.finite`.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat_lights goal_fat_lights` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat_lights : Model :=
  Assemble.Plane.Compose.composeT axes_fat_lights goal_fat_lights parts_fat_lights rfl (some .touchAllowed)

/-- The team belongs to the instance. -/
theorem model_fat_lights_teamAt (u : model_fat_lights.Algo) (w : model_fat_lights.World) :
    model_fat_lights.teamAt u w = model_fat_lights.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
