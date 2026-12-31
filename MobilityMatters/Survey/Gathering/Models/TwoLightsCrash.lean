module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_lights_crash` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, full lights, a crash, SSYNC" of
the family `gathering`, as the survey records them: `body = point`,
`faults = crash`, `frames = compass`, `memory = lights`, `movement = rigid`,
`opacity = transparent`, `scheduler = ssync`, `team = two`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_two_lights_crash : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .lights
  frames := .compass
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1

/-- The **goal** of the variant "Rendezvous, full lights, a crash, SSYNC" of
the family `gathering`: ordinary rendezvous without a crash, and reaching the
actual crash point when one robot crashes. -/
def goal_two_lights_crash : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two
  gatheringKind := .reachesCrashed

/-- The **meanings of the assumptions** of the variant "Rendezvous, full
lights, a crash, SSYNC" of the family `gathering`: one value file per axis of
the model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_two_lights_crash : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_lights_crash

/-- The **model** of the variant "Rendezvous, full lights, a crash, SSYNC" of
the family `gathering`: ordinary rendezvous without a crash, and reaching the
actual crash point when one robot crashes.

**The assumptions of [Bramas2023Indulgent] and their Lean reading** (hub
task 263, ruling of 22 Nov 2026).

[Bramas2023Indulgent] §2 pp.3-4: a crashed robot "is not activated at any
time t' >= t" (plane crash fault, budget 1); SUIR is the generated crash
goal; compass frames and rigid moves read "sharing a common coordinate
system" and "rigid movements" (Thm 1 p.4); LUMI SSYNC.

Deviations: (a) Thm 1's "full-lights with infinitely many colors" is not
expressible (lights are `Fin c` ): the impossibility is PROVED for every
finite colour count (engine finding PL-colours). (b) The unit is variable in
the statement, while the proof's scheduler uses the identity compass frame.
(c) Lean admits the crash at any time; Bramas crashes at the start without
loss of generality; harmless for an impossibility.

Sanity: the positive fact (TeamShapes.two_lights_crash_two_met) is
degenerate, an idle program on an already gathered world, since no program
solves a distinct start (IndulgentBridge.two_lights_crash_question).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_lights_crash goal_two_lights_crash` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_lights_crash : Model :=
  Assemble.Plane.Compose.composeT axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash rfl

/-- The team belongs to the instance. -/
theorem model_two_lights_crash_teamAt (u : model_two_lights_crash.Algo) (w : model_two_lights_crash.World) :
    model_two_lights_crash.teamAt u w = model_two_lights_crash.team w := rfl

end MobilityMatters.Survey.Gathering.Models
