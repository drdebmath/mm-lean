module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Centralised
public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding
public import MobilityMatters.Assemble.Matter.Centralised.Parallel
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CentralisedTransformations.Models.Common

@[expose] public section

/-!
# The model of the variant `sliding` of the family `centralised-transformations`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Rotation and sliding" of the family
`centralised-transformations`, as the survey records them:
`mechanism = sliding`. The axes the variant does not record are the defaults
of the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_sliding : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .sliding
  space := .twoD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Rotation and sliding"
of the family `centralised-transformations`: one value file per assumption its
assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_sliding : Assemble.Matter.Centralised.Parts where
  mechanism := Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding.meaning

/-- The **model** of the variant "Rotation and sliding" of the family
`centralised-transformations`: the modules are transformed into the target
shape ([Michail2019Transformation]), scored by the number of **moves**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Michail2019Transformation] and their Lean reading** (hub
task 178, 20 Nov 2026).

Mechanism: rotations and slidings ("a one-step horizontal or vertical movement
'over' a horizontal or vertical line of (neighboring) nodes of length 2", §2):
`Problems.RotationOrSlidingMove`; sequential moves are the steps of
`model_sliding`; parallel time (§2 fn. 1, §5.1) is read over
`model_sliding_parallel` (valid parallel steps with disjoint swept areas and a
connected shape after each step, task 112).

Space: "a 2-dimensional grid" of unit cells (§2): the cells are `ℤ × ℤ` with
the four side neighbours (`Survey.CentralisedTransformations.grid`);
`space := .twoD` is a label (the family does not read the axis).

Instance: "any two connected shapes A, B of the same order" with n nodes (§2,
§5): `Instance` asks both shapes connected, the start shape finite
(`start_finite`, task 178) and equal `ncard`.

Goal: the shape reached is the target "possibly after rotations and
translations" (§2 p.7; §2.1 p.9; Def. 16 p.30; [Almethen2020Pushing] fn. 2
p.7): the run reaches `Placed target` (`RunGoalPlaced`: a translation and one
of the four quarter turns, reading G2 of the task-178 contract).

Controller: a centralised algorithm that sees the whole instance (§5; the
distributed case is §6, not modelled): `Algo := Instance → CentralPlan`; no
faults; `orientation`, `scheduler`, `memory`, `algorithm`, `shape` and
`connectivity` are ignored axes; `movement := .stationary` is unread.

Connectivity: the sequential goal does not require the intermediate shapes to
be connected. Upper rows are therefore weaker than Thm 14 on that point (its
strategy preserves connectivity, row note "connectivity preserved"); lower
rows are at full strength (Thm 18 remark p.31: "independent of connectivity
preservation").

NOT STATED: the [Almethen2020Pushing] row (line pushing is not on the
`mechanism` axis; task 149) (`RESULT_NOT_STATED`). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_sliding familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_sliding : Model :=
  Assemble.Matter.Centralised.assembleT axes_sliding familyGoal parts_sliding

/-- The team belongs to the instance. -/
theorem model_sliding_teamAt (u : model_sliding.Algo) (w : model_sliding.World) :
    model_sliding.teamAt u w = model_sliding.team w := by
  exact Assemble.Matter.Centralised.assembleT_teamAt _ _ u w

/-- The **parallel model** of the variant "Rotation and sliding" of the family
`centralised-transformations`, for the rows whose measure `time` is **parallel
time** ([Michail2019Transformation] §2 fn. 1 p. 6, §5.1 p. 32; reviewed table
`PARALLEL_TIME_ROWS` ): valid parallel steps (pairwise disjoint swept areas,
connected shape after each step), scored by the number of parallel steps. The
variant's own model, `model_sliding`, counts sequential moves. -/
noncomputable def model_sliding_parallel : Model :=
  Assemble.Matter.Centralised.Parallel.assembleParT axes_sliding familyGoal parts_sliding

/-- The team belongs to the instance. -/
theorem model_sliding_parallel_teamAt (u : model_sliding_parallel.Algo) (w : model_sliding_parallel.World) :
    model_sliding_parallel.teamAt u w = model_sliding_parallel.team w := by
  exact Assemble.Matter.Centralised.Parallel.assembleParT_teamAt _ _ u w

end MobilityMatters.Survey.CentralisedTransformations.Models
