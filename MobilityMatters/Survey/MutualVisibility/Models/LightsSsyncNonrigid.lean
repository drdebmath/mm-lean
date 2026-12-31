module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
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
# The model of the variant `lights_ssync_nonrigid` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, SSYNC, non-rigid" of the family
`mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `memory = lights`, `scheduler = ssync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_lights_ssync_nonrigid : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .lights
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Lights, SSYNC, non-rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_lights_ssync_nonrigid : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, SSYNC,
non-rigid" of the family `mutual-visibility`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_lights_ssync_nonrigid : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_lights_ssync_nonrigid

/-- The **model** of the variant "Lights, SSYNC, non-rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [DiLuna2017Mutual] §§2.1-2.2 pp. 7-9 and
[Sharma2015Optimal] §§1-2 pp. 197-200, and their Lean reading** (hub task
294, ruling of 25 Nov 2026).

* point robots at distinct points of the plane, anonymous, deterministic,
  one common algorithm, n and δ not known ([Sharma2015Optimal] p. 199: "n is
  not assumed to be known"): `body = point`, injective starts
  (`Function.Injective w.2.start`, family goal adapter), one program for
  every team written without the team size (`composeT`, `Knowledge.nothing`
  );
* team sizes: the sources admit every n ≥ 1 ([Sharma2015Optimal] §3 p. 207
  and Algorithm 1 l. 4 treat n = 1); the model's `team = any` is n ≥ 2
  (`Team.any`, `Problems/Other.lean` ), so the upper rows cover fewer teams
  than the sources and are implied by them there; a single robot halts at
  once on its empty view, with no further colour (no engine change, as #291
  finding 8 and #292);
* lights (LUMI), a common initial colour Off ([DiLuna2017Mutual] §4.1 p. 22;
  [Sharma2015Optimal] §2 p. 200): `memory = lights`, `alg.initLight`; the
  colour count is the program's palette (`Lights.meaning`);
* unlimited visibility, opaque robots (a robot hides those behind it):
  `visibility = unlimited`, `opacity = opaque`, Look through the body's line
  of sight;
* private coordinate systems, scale and handedness free and changing between
  Looks ([DiLuna2017Mutual] §2.1): `frames = none`, `unit = variable`;
* SSYNC, non-rigid moves with an undisclosed minimum travel δ > 0:
  `scheduler = ssync`, `movement = nonRigid 1`; δ = 1 is a normalisation
  under `unit = variable` (divide the plane by δ and compose every local
  frame with the inverse dilation: snapshots, commands, opacity and
  collisions are unchanged), not δ given to the program;
* scheduler: the sources allow empty rounds ([DiLuna2017Mutual] §2.1 p. 8;
  [Sharma2015Optimal] §2 p. 200); the model's rounds are nonempty and fair
  for every robot (`Common/Schedule.lean`); for finite completion inserting
  or deleting empty rounds changes a trace only by stuttering;
* no faults: `faults = none`, fault budget 0;
* explicit, irrevocable termination ([DiLuna2017Mutual] §1.2 p. 5 and §2.1
  p. 8: a terminated robot is no longer activated, its light and position
  frozen; [Sharma2015Optimal] Algorithm 1, `Terminate` ): the round runs
  have no halt (`terminate` is read in the event runs only,
  `Assemble/Plane/Core.lean` ), and the goal
  `visibilityReading = terminating` reads `StoppedFrom` (positional
  stillness from some round on, collision-free, mutual visibility;
  `Survey/MutualVisibility/Goal.lean` ), weak termination in the sense of
  [DiLuna2017Mutual] fn. 1 p. 55 (finding PE-weak-termination). The upper
  rows ([DiLuna2017Mutual] Theorem 1.2(c), 3 colours; [Sharma2015Optimal]
  Theorem 6, 2 colours) stay STATED: the statement is not weaker than the
  sources, but a proof transfer needs terminal-view stability or the
  round-based halt of engine task #1405;
* NOT STATED: the one-colour lower bound [DiLuna2017Mutual] §7 p. 55
  (reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ); the
  colour optimality states its upper half only (`_upper`,
  `COLOUR_TIGHT_UPPER_ONLY`, `TightnessLedger.json` ); both restated after
  engine task #1405;
* time: the rows read finite time only (`.finite`); no source gives a round
  bound, and the time optimality is recorded unknown with no declaration;
  the goal record's `measure := .rounds` is not read;
* sanity facts (#294, checked in a scratch file, not in the library:
  `ownscratch/lane3/Task294Sanity.lean` ): the one-colour idle program meets
  the goal on an admitted team of two (`idle_two_met`), and fails on the
  collinear start (0,0), (2,0), (1,0) under the synchronous identity-frame
  run (`idle_three_not_solves`).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid`
-- of the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_ssync_nonrigid : Model :=
  Assemble.Plane.Compose.composeT axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid parts_lights_ssync_nonrigid rfl

/-- The team belongs to the instance. -/
theorem model_lights_ssync_nonrigid_teamAt (u : model_lights_ssync_nonrigid.Algo) (w : model_lights_ssync_nonrigid.World) :
    model_lights_ssync_nonrigid.teamAt u w = model_lights_ssync_nonrigid.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
