module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Survey.Gathering.DefectedAdversarialView
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Gathering.DefectedAdversarialOneAxis

@[expose] public section


/-!
# The model of the variant `defected_adversarial_one_axis` of the family `gathering`

Hub task 814 (9-10 Dec 2026), on the source contract of hub task 853 (approved 8 Dec 2026).
Hand-written leaf module (accepted LEAF-ONLY, 10 Dec 2026: `Models/` holds generator output only).
The model is to be emitted by `scripts/generate_models.py` at step 2b; the generator patch is posted on hub task
814 (a `DEFECTED_VIEW_VARIANTS` route, as `LOCAL_UNAWARE_VARIANTS` for `LocalUnawareLook`).

Source: [Shukla2026Gathering] (arXiv 2603.05788 v1, a preprint), Sect. 2 pp. 4-5 (the adversarial
(N, K) defected view), p. 3 (K may differ between robots), Theorem 6.1 p. 16.

The defected Look, its event runs and their admissibility are the leaf runtime
`Survey/Gathering/DefectedAdversarialView.lean` (namespace
`MobilityMatters.Survey.Gathering.DefectedAdversarialView`; coordinator ruling 9 Dec 2026 04:3x,
item 5). This file keeps only the axes, the goal, the parts, the model and its lemmas, and the
spread world. The readings are those of the parts (`Parts.readings`) with the defected event branch
`DefectedAdversarialView.events`; the model is `Compose.modelOfT` of them, with the assumptions of
the axes and `view = points-defected`. The move is the engine's `planeMove`, so the non-rigid rule
(stop at the target or after at least delta, `stopPoint`) is part of the move, not a run predicate:
the leaf's `Admitted` drops none of the engine's run conditions.

Readings recorded here:
* **The own position is not one of the K** (declared deviation D8, approved by the coordinator
  9 Dec 2026). "the other N - 1 robots ... (excluding r_i)" is read as the positions of the other
  robots minus the robot's own (`DefectedAdversarialView.othersPositions`). The literal reading (a
  co-located robot's position, which is the own one, may be one of the K) lets the adversary blind
  two co-located robots with `K = 1`: with one robot at `A` and two at `B` below it, the robots at
  `B` see only `B` forever while the robot at `A` waits for the robots below it (Algorithm 2), so the
  theorem would fail. The source's own position is observed anyway (p. 5).
* **Frames are re-chosen at every activation** (the default `framePersistence = .perActivation`,
  engine finding PE-frames-per-activation): the source does not say whether frames persist
  (contract of hub task 853, (c)); the model is the stronger one for an upper row.
* **delta = 1** with a variable unit (task 254); ASYNC as event runs (PE3); the start is unrestricted,
  co-location allowed (p. 4, PE1); no multiplicity detection (`multiplicity = none`).

| fact | Lean name | status |
|---|---|---|
| the defected Look, legal choices, event branch | `DefectedAdversarialView.*` (leaf runtime) | PROVED (see the leaf's table) |
| the model reads the event branch (ASYNC) | `model_defected_adversarial_one_axis_events` | PROVED |
| the model's assumptions are the variant's (claims file) | `model_defected_adversarial_one_axis_assumptions_eq` | PROVED (`decide`) |
| an admitted world (three robots, two co-located, one below) | `model_defected_adversarial_one_axis_admitted_world` | PROVED |
| the idle program fails on that world (an admitted run exists) | `DefectedAdversarialOneAxis/IdleFails.lean` (hub task 3221) | PROVED |
| some admitted program solves that world | `DefectedAdversarialOneAxis/Solver.lean` (hub task 3222) | PROVED |
| R1 Thm 6.1, R2 colours optimal | `Claims.gathering.obligation_*` (claims file) | STATED ONLY (binding: generator patch) |

Out of scope: R3 (time, unknown in the source) and R4 (open question, outside the variant), as in
the contract of hub task 853.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant: point robots, ASYNC, oblivious, one common axis, non-rigid
moves (delta = 1), no multiplicity detection, unlimited visibility, transparent, no faults. -/
def axes_defected_adversarial_one_axis : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .oneAxis
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  recorded := ["memory", "movement", "multiplicity", "scheduler"]

/-- The **goal**: all the robots meet at one point and stay there; at least three robots. -/
def goal_defected_adversarial_one_axis : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant, one value file per axis. -/
noncomputable def parts_defected_adversarial_one_axis : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_defected_adversarial_one_axis

/-- The **model** of the variant: the readings of its parts with the defected event branch, the
team in the instance, and the assumptions of the axes with `view = points-defected`. -/
noncomputable def model_defected_adversarial_one_axis : Model :=
  { Compose.modelOfT axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis)
      (DefectedAdversarialView.admitsIdle _ _ _ rfl) with
    assumptions := insertAssumption ("view", "points-defected")
      (axesToAssumptions axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis) }

/-- The model carries the assumptions of the variant as the claims file records them. -/
theorem model_defected_adversarial_one_axis_assumptions_eq :
    model_defected_adversarial_one_axis.assumptions =
      Claims.gathering.assumptions_defected_adversarial_one_axis := by decide

/-- The team belongs to the instance. -/
theorem model_defected_adversarial_one_axis_teamAt (u : model_defected_adversarial_one_axis.Algo)
    (w : model_defected_adversarial_one_axis.World) :
    model_defected_adversarial_one_axis.teamAt u w = model_defected_adversarial_one_axis.team w :=
  rfl

/-- The model reads the event branch (the defected event runs): the scheduler is ASYNC. -/
theorem model_defected_adversarial_one_axis_events :
    (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis).events :=
  ⟨rfl, rfl⟩


/-- A spread start of three robots: two at `(0, 1)`, one at `(0, 0)`. -/
noncomputable def world_spread : PlaneWorld :=
  ⟨3, { start := ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1, 0], pattern := 0 }⟩

/-- The spread start is a world of the model. -/
theorem world_spread_wellFormed :
    (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis).wellFormed
      world_spread := by
  refine ⟨?_, ?_, ?_⟩
  · show MobilityMatters.Problems.GatherThreePlus 3
    unfold MobilityMatters.Problems.GatherThreePlus; omega
  · exact trivial
  · exact trivial

/-- **An admitted world**: the spread start of three robots. -/
theorem model_defected_adversarial_one_axis_admitted_world :
    ∃ w : model_defected_adversarial_one_axis.World, w.1 = world_spread ∧
      model_defected_adversarial_one_axis.team w = 3 :=
  ⟨⟨world_spread, world_spread_wellFormed⟩, rfl, rfl⟩

end MobilityMatters.Survey.Gathering.Models
