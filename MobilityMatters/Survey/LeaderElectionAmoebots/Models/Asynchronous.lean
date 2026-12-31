module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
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
# The model of the variant `asynchronous` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, asynchronous, no orientation, no
holes" of the family `leader-election-amoebots`, as the survey records them:
`memory = constant`, `movement = stationary`, `scheduler = weak`,
`shape = simply-connected`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_asynchronous : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .constant
  algorithm := .deterministic
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary,
asynchronous, no orientation, no holes" of the family
`leader-election-amoebots`: one value file per assumption its assembler reads
(the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_asynchronous : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, asynchronous, no orientation, no
holes" of the family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Briones2023Asynchronous] and their Lean reading** (hub
task 272, 20 Nov 2026).

Space: "2D or 3D geometric space" (Cor. 6, p. 16): the triangular lattice
(`Matter/Amoebots.lean`), the 2D case; the labels `space := .threeD`,
`mechanism := .rotation` are not read by leader election (engine finding F1).

Start: "any connected system of initially contracted amoebots with
well-initialized memories" (§4, p. 7), connected and contractible (Thm 3, Cor.
6): `SimplyConnectedShape` and the uniform `p.init`; expanded starts are also
admitted (E3; target predicate `InitiallyContracted` ).

Agents: anonymous, constant memory, public memory read and written by
neighbours (p. 3): the uniform program with `ConstantMemoryRule`; neighbours'
memory is not readable (E1).

Orientation: "assorted orientations" (p. 5), "local, persistent orientation"
(p. 3): `NoOrientation`, re-chosen every round (E2).

Scheduler: "unfair" asynchronous adversary (p. 4) with the Lock of the
canonical model (§7, p. 15): `WeakScheduler`, fair round runs with no Lock
(E4); fairness admits fewer runs than the paper.

Goal: "eventually a single amoebot irreversibly declares itself the system's
leader and no other amoebot ever does so" (§4, p. 7): the documented target is
`GoalAsynchronous` = `GoalIrrevocable`; the model reads the family goal
`ExecutionGoal` (eventual stable unique leader), weaker (E6).

Time: "has not yet been analyzed" (Cor. 6, p. 16): the row's time is
`.finite`; the canonical-model round (p. 4) is not the `MatterEpoch` (E5),
which no row reads here.

NOT STATED: the rows [Briones2023Asynchronous] and optimal moves (reviewed
table `RESULT_NOT_STATED` of `scripts/formalize.py` ): false over this model
by E1 (T272.rows_false); restated after the engine follow-up.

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
-- it is the model `assembleT axes_asynchronous familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_asynchronous : Model :=
  Assemble.Matter.Amoebot.assembleT axes_asynchronous familyGoal parts_asynchronous

/-- The team belongs to the instance. -/
theorem model_asynchronous_teamAt (u : model_asynchronous.Algo) (w : model_asynchronous.World) :
    model_asynchronous.teamAt u w = model_asynchronous.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
