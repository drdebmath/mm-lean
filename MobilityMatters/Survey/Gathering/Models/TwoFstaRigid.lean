module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_fsta_rigid` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, internal light (FSTA), SSYNC,
rigid" of the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `memory = fsta`, `movement = rigid`, `opacity = transparent`,
`scheduler = ssync`, `team = two`, `visibility = unlimited`. The axes the
variant does not record are the defaults of the family. The **unit of
distance** of the frames is `fixed` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Flocchini2016Constant] §3: "each robot
use[s] its own unit of distance as a computational tool; recall that the two
robots might have different units"; [Masuzawa2026Disorientation] Thm 8: "Under
VD+FUD and Rigid movement, NS-FSTA-3-color solves Rendezvous". -/
def axes_two_fsta_rigid : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fsta
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .fixed

/-- The **goal** of the variant "Rendezvous, internal light (FSTA), SSYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2). -/
def goal_two_fsta_rigid : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, internal
light (FSTA), SSYNC, rigid" of the family `gathering`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_two_fsta_rigid : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fsta_rigid

/-- The **model** of the variant "Rendezvous, internal light (FSTA), SSYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2).

**Frames of [Masuzawa2026Disorientation], [Flocchini2016Constant] and
[Otaka2026TwoState] and their Lean reading** (hub task 263, ruling of 22 Nov
2026).

Frames: per-round similarities with a fixed unit (`frames = none`, unit
`fixed` ), SSYNC, rigid moves, preset light. This is exactly
[Masuzawa2026Disorientation] VD+FUD, so the PROVED Thm 8 row (3 colours) is
at the source's strength. [Flocchini2016Constant] Thm 13 p.9 ("even without
unit distance agreement") assumes each robot's frame fixed for the run: its
six-colour row is PROVED as a bound through NS-FSTA-3-color, and Algorithm 1
(S2left/S2right needs fixed directions) is not formalised.
[Otaka2026TwoState] Thm 1 p.7 assumes chirality, fixed frames and a shared
unit (§2 p.4), so the PROVED two-colour impossibility is weaker than Thm 1
(plane engine finding: frames are similarities).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_fsta_rigid goal_two_fsta_rigid` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fsta_rigid : Model :=
  Assemble.Plane.Compose.composeT axes_two_fsta_rigid goal_two_fsta_rigid parts_two_fsta_rigid rfl

/-- The team belongs to the instance. -/
theorem model_two_fsta_rigid_teamAt (u : model_two_fsta_rigid.Algo) (w : model_two_fsta_rigid.World) :
    model_two_fsta_rigid.teamAt u w = model_two_fsta_rigid.team w := rfl

end MobilityMatters.Survey.Gathering.Models
