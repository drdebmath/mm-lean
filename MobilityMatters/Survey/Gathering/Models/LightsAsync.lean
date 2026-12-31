module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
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
# The model of the variant `lights_async` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Gathering, full lights, ASYNC, no
multiplicity detection" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `frames = chirality`, `memory = lights`,
`opacity = transparent`, `team = three-plus`, `visibility = unlimited`. The
axes the variant does not record are the defaults of the family. -/
def axes_lights_async : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Gathering, full lights, ASYNC, no
multiplicity detection" of the family `gathering`: all the robots meet at one
point and stay there ([Suzuki1999Formation], §2). -/
def goal_lights_async : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Gathering, full
lights, ASYNC, no multiplicity detection" of the family `gathering`: one value
file per axis of the model and the goal of the family, read with the variant's
goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_lights_async : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_lights_async

/-- The **model** of the variant "Gathering, full lights, ASYNC, no
multiplicity detection" of the family `gathering`: all the robots meet at one
point and stay there ([Suzuki1999Formation], §2).

**The assumptions of [Terai2023Gathering], [Nakai2021Asynchronous] and
[Prencipe2007Impossibility] and their Lean reading** (hub task 259, ruling
of 22 Nov 2026).

View: [Terai2023Gathering] §2 pp.7-9 and [Nakai2021Asynchronous] use
set-view (the colours at a point as a set, no multiplicity); the Lean view
(multiplicity none: the support of the position-colour pairs) is that
set-view, but it also shows the colours of other robots at the observer's
own point, which local-unaware robots do not see (Terai fn. 4 p.9). Upper
rows proved here are therefore weaker than the sources at that point; the
one-colour impossibility is unaffected (one colour shows nothing extra).
Frames: per-round similarities with chirality and a variable unit (plane
engine finding: frames are similarities); the sources fix each robot's
frame, so proved upper rows are stronger and the impossibility weaker.
ASYNC: event runs (PE3), non-rigid delta = 1, arbitrary start (PE1), preset
colour, team >= 3.

Rows: the Terai <= 10 row (§6 p.37, 5k simulation of the 2-colour SSYNC
algorithm) is PROVED as a bound through Nakai's SIM-for-Unfair with 9
colours (LightsSimSolves.lean), not through Terai's construction. Nakai Thm
6 p.32 (<= 3) is PROVED for team three only (Nakai.nakai_three_claim,
NakaiSolves.lean l.420); every team >= 3 is STATED ONLY, so the colour
optimality is STATED ONLY. The one-colour lower bound
([Prencipe2007Impossibility] Thm 2 p.15; the adversary keeps a common
chirality) is PROVED. Open row 0 is Nakai's conjecture (p.32) that 3 colours
are necessary; its chirality half is not stated (frames none is another
variant).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_lights_async goal_lights_async` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_async : Model :=
  Assemble.Plane.Compose.composeT axes_lights_async goal_lights_async parts_lights_async rfl

/-- The team belongs to the instance. -/
theorem model_lights_async_teamAt (u : model_lights_async.Algo) (w : model_lights_async.World) :
    model_lights_async.teamAt u w = model_lights_async.team w := rfl

end MobilityMatters.Survey.Gathering.Models
