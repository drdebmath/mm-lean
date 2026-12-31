module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `limited` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Limited visibility" of the family
`pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `frames = chirality`, `memory = oblivious`,
`movement = rigid`, `opacity = transparent`, `scheduler = fsync`,
`visibility = limited`. The axes the variant does not record are the defaults
of the family. The **unit of distance** of the frames is `known` (`PlaneUnit`;
not an assumption the survey records, routed from the source): [Hahn2024Large]
§1 (arXiv v2 p.2): the robots' local coordinate systems are "arbitrarily
rotated and translated" (no reflection, no scaling), "and even vary over
time", and "the viewing range is normalized to 1" (§2 p.4: "Robots have a
limited viewing range of 1"). -/
def axes_limited : PlaneAxes where
  body := .point
  scheduler := .fsync
  memory := .oblivious
  frames := .chirality
  movement := .rigid
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  recorded := ["memory", "visibility"]

/-- The **goal** of the variant "Limited visibility" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2). -/
def goal_limited : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Limited visibility" of
the family `pattern-formation`: one value file per axis of the model and the
goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_limited : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning 1
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_limited

/-- The **model** of the variant "Limited visibility" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2).

**The model of [Hahn2024Large] (Thm 1.1) and its reading here** (hub task
306).

* OBLOT point robots: oblivious, anonymous, deterministic, transparent (§1,
  arXiv v2 p.2);
* FSYNC ("We consider the fully-synchronous (Fsync) time model", p.2), rigid
  moves ("oblivious robots with non-rigid moves cannot always form P", p.2),
  frames "arbitrarily rotated and translated" (chirality): survey-data
  corrections owed by the coordinator (hub task 306 C3); until they land the
  model is ASYNC, non-rigid and without agreement, weaker robots than the
  source's;
* the viewing range is normalised to 1 and the frames share that unit:
  `.limited 1`, unit `known` (`PLANE_UNIT_ROUTING`);
* local frames are re-chosen by the engine at every activation (engine
  finding PE-frames-per-activation, hub task 1407); the source does not
  state that they persist (hub task 305 F6 wording) (Hahn p.2: "and even
  vary over time");
* the pattern: a set of n points (§2 p.4): `patternSet`; the goal forms P
  without down-scaling, while `GoalTerminating` allows any similarity, a
  weaker goal the source implies; no collision-freedom clause;
* the rows: Thm 1.1 (p.2) "A connected pattern P can be formed by |P|
  oblivious OBLOT robots with limited viewing range in the Fsync model from
  a near-gathering I if and only if sym(I) | sym(P)", "O(n) rounds": the
  result and the colour optimality are stated on the class near-gathering
  start (diameter <= 1), ρ(I) | ρ(P), P connected in the unit-disc graph
  (`UnitDiscConnected`, Hahn §2 p.4), **sufficiency half only**; the
  necessity (Hahn Thm 2.2) is a follow-up; the general connected start is
  the survey's open question.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_limited goal_limited` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_limited : Model :=
  Assemble.Plane.Compose.composeT axes_limited goal_limited parts_limited rfl

/-- The team belongs to the instance. -/
theorem model_limited_teamAt (u : model_limited.Algo) (w : model_limited.World) :
    model_limited.teamAt u w = model_limited.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
