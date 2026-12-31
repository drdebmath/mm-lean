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
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Partitioning.Goal
public import MobilityMatters.Assemble.Plane.Landmarks
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `k_epf` of the family `partitioning-plane`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PartitioningPlane.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Exactly $n/k$ robots at each fixed point" of
the family `partitioning-plane`, as the survey records them: `body = point`,
`faults = none`, `frames = one-axis`, `opacity = transparent`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_k_epf : PlaneAxes where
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

/-- The **goal** of the variant "Exactly $n/k$ robots at each fixed point" of
the family `partitioning-plane`: the robots partition themselves into k groups
of n/k robots, each group at its own given fixed point visible as a landmark,
and stay there ([Bhagat2021kCircle], §1, k-EPF). -/
def goal_k_epf : PlaneGoal where
  family := .kGrouping
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Exactly $n/k$ robots
at each fixed point" of the family `partitioning-plane`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_k_epf : Assemble.Plane.Compose.Parts where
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
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Partitioning.Goal.meaning goal_k_epf
  startCondition := .distinct

/-- The **model** of the variant "Exactly $n/k$ robots at each fixed point" of
the family `partitioning-plane`: the robots partition themselves into k groups
of n/k robots, each group at its own given fixed point visible as a landmark,
and stay there ([Bhagat2021kCircle], §1, k-EPF).

**The model of [Bhagat2021kCircle] (§§1-2, pp. 1-4; Thms 1, 4, pp. 6, 23)
and its Lean reading** (hub tasks 302 and 724).

* fixed points visible as landmarks (`composeLandmarkT`,
  `Assemble/Plane/Landmarks.lean` ): at every Look each robot receives the
  fixed points `F` mapped into its current local frame, respecting variable
  scale and self-inconsistent frames (`modelOfT` branches on `R.events`
  identically to `modelOf` );
* goal (`Assemble/Plane/Assumptions/Family/Partitioning/Goal.lean`):
  `Survey.PartitioningPlane.Goal`, `k` groups of `n/k` robots standing at
  the `k` distinct fixed points forever (`Nodup F`, `0 < |F|`, `|F| ∣ n`,
  `0 < n` ); `goal_k_epf.family := .kGrouping` is used only for
  `familyAssumptions = []` while `parts_k_epf.goal` carries the partitioning
  meaning directly;
* start (`StartCondition.distinct`, `PLANE_START_CONDITIONS` ): pairwise
  distinct initial robot positions (§2 p. 4, §6 p. 22); the Thm 1 / Thm 4
  unsolvable-start exclusion `¬ (C(0) ∈ I5 ∧ n/|F| odd)` is the instance
  class of the rows (`IsI5Odd`, `Survey/PartitioningPlane/StartClass.lean`
  );
* scheduler and time: fair ASYNC event runs (`atomicAsync := false`),
  non-rigid moves (`.nonRigid 1`), one-axis agreement, oblivious, anonymous,
  deterministic, point, unlimited visibility, transparent, fault-free; time
  counted in epochs in the source ([Bhagat2021kCircle] §2 p. 4), rounds of
  the schedule in the model (any future time-bound row would need a real
  timed reading, as `holdsEvFrom` ignores `T` ).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions
-- (`scripts/plane_assumption_files.json`) via `composeLandmarkT`
-- (`Assemble/Plane/Landmarks.lean`, hub task 724): fixed points are delivered in
-- each robot's local frame at Look.
noncomputable def model_k_epf : Model :=
  MobilityMatters.Assemble.Plane.Compose.composeLandmarkT axes_k_epf goal_k_epf parts_k_epf rfl

/-- The team belongs to the instance. -/
theorem model_k_epf_teamAt (u : model_k_epf.Algo) (w : model_k_epf.World) :
    model_k_epf.teamAt u w = model_k_epf.team w := rfl

end MobilityMatters.Survey.PartitioningPlane.Models
