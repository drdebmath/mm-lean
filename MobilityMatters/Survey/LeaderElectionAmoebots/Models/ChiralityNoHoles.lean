module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `chirality_no_holes` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, chirality, no holes" of the
family `leader-election-amoebots`, as the survey records them:
`memory = constant`, `movement = stationary`, `orientation = chirality`,
`scheduler = strong`, `shape = simply-connected`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_chirality_no_holes : MatterAxes where
  orientation := .chirality
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary, chirality,
no holes" of the family `leader-election-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_chirality_no_holes : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, chirality, no holes" of the
family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Gastineau2019Leader] and their Lean reading** (hub task
272, 20 Nov 2026).

Graph: square, triangular and king grids (abstract): the triangular lattice,
its triangular case.

Start: "each particle occupies one vertex", all "in the same state" (p. 4),
hole-free (Thm 1, p. 7): `SimplyConnectedShape`, the uniform `p.init`;
expanded starts are also admitted (E3; target predicate `InitiallyContracted`
).

Communication: each particle "knows the state of the neighbors" (p. 4): not
readable (E1).

Orientation: ports "labeled following the same clockwise order" (p. 4), fixed:
`CommonChirality`, re-rotatable every round (E2), harmless for Algorithm 1
(rotation-invariant S-contractibility).

Scheduler: "no local computation occurs simultaneously on two particles at
distance at most 2" (p. 4): `Scheduler/Strong` = `IsSequential`, a sub-case;
the Lean row is implied by the paper's.

Time: a round is "each particle does at least one local computation" (p. 5),
matching `MatterEpochs`; Prop. 1 (p. 13): r(P)+m_tree(P)+1 rounds, fewer than
2n (§3, p. 5): `Bound.bigO (M.size)`.

Goal: "exactly one particle in the state L", L and N terminal (Thm 1 and Alg.
1, p. 7): the family goal (eventual stable unique leader), implied by the
paper's.

NOT STATED: the rows [Gastineau2019Leader] and optimal moves (reviewed table
`RESULT_NOT_STATED` of `scripts/formalize.py` ): false over this model by E1
(T272.rows_false); restated as is after the engine follow-up.

Engine readings (hub task 272, pilot audit of the matter engine; engine
findings E1-E6): E1, no communication: `MatterProgram.toAlgorithm` passes
`fun _ => none` as the neighbours' flags, the view `AmpView` is occupancy only
and the lights are `Unit`, so a particle's next state depends only on its own
state and the occupancy around it; no program solves the admitted two-particle
line (T272.rows_false, ownscratch/lane3/t272/Sanity.lean). E2: the orientation
`Adv` is chosen anew every round. E3: expanded starts are admitted (the family
`input` is `True` ). E4: the weak scheduler admits every fair round schedule,
FSYNC included, with no Lock. E5: a `MatterEpoch` needs every particle
activated once. E6: the model reads the family goal `ExecutionGoal`, not the
per-variant goal of Survey/LeaderElectionAmoebots/Goal.lean. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_chirality_no_holes familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_chirality_no_holes : Model :=
  Assemble.Matter.Amoebot.assembleT axes_chirality_no_holes familyGoal parts_chirality_no_holes

/-- The team belongs to the instance. -/
theorem model_chirality_no_holes_teamAt (u : model_chirality_no_holes.Algo) (w : model_chirality_no_holes.World) :
    model_chirality_no_holes.teamAt u w = model_chirality_no_holes.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
