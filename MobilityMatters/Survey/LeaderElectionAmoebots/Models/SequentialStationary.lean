module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Assemble.Matter.SequentialStationaryRuntime
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `sequential_stationary` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, sequential, no orientation, no
holes" of the family `leader-election-amoebots`, as the survey records them:
`memory = constant`, `movement = stationary`, `scheduler = sequential`,
`shape = simply-connected`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_sequential_stationary : MatterAxes where
  orientation := .none
  scheduler := .sequential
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
sequential, no orientation, no holes" of the family
`leader-election-amoebots`: one value file per assumption its assembler reads
(the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_sequential_stationary : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, sequential, no orientation, no
holes" of the family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Briones2023Asynchronous] and their Lean reading** (hub
task 275, 25 Nov 2026; contract of 25 Nov 2026, approved with conditions).

Space: Thm 3 (p. 14) is stated in 3D, Cor. 4 (p. 15): "Theorem 3 also holds in
2D geometric space": the triangular lattice, the 2D case; the labels
`space := .threeD`, `mechanism := .rotation` are not read (engine finding F1).

Start: "any connected and contractible system of n amoebots" (Thm 3),
"initially contracted amoebots with well-initialized memories" (§4, p. 7):
`SimplyConnectedShape` and the uniform `p.init`; expanded starts are also
admitted (E3; target predicate `InitiallyContracted` ).

Agents: anonymous, constant-size memories, public memory read and written by
neighbours (§2, pp. 3-4): the uniform program with `Memory/Constant`;
neighbours' memory is not readable (E1).

Orientation: "assorted orientations", local and persistent (p. 3):
`Orientation/None`, re-chosen every round (E2).

Scheduler: "unfair sequential adversary", at most one amoebot active, which
"may activate any enabled amoebot" (p. 4): `Scheduler/Sequential`, one
particle per step and fair; the fair runs are a subset of the unfair ones, so
the Lean row is implied by the paper's. Activation: the file
`Family/ScatteringAmoebots/Activation/Adversarial` (a scattering-family file
whose meaning is the plain run; no effect on this variant).

Time: a round completes when every amoebot enabled at its start has acted or
become disabled (p. 4): `MatterEpochs` (E5); every epoch contains a paper
round, so O(n) rounds give O(n) epochs.

Goal: "eventually a single amoebot irreversibly declares itself the system's
leader and no other amoebot ever does so" (§4, p. 7): the model reads the
family goal `ExecutionGoal` (eventual stable unique leader), weaker (E6;
target `GoalIrrevocable` ).

Row [Briones2023Asynchronous] (time): stated over
`model_sequential_stationary_briones` (`SequentialStationaryRuntime.model`,
hub task 3734), not over the generic model, where it is false by E1
(T275.rows_false). Its reading: 2D only; persistent assorted frames; public
memory with neighbour Read/Write in one atomic action; the link labels of p.
3; contracted starts; `MatterEpochs`; `GoalIrrevocable`. Its scheduler is fair
sequential, the paper's adversary is unfair: an algorithm that acts when the
paper's rules call it disabled is not covered by the paper's reading, so a
proof of the row does not by itself give the theorem against the unfair
adversary.

NOT STATED: optimal moves (`RESULT_NOT_STATED` of `scripts/formalize.py` ): a
program of the source runtime cannot move, so the bound 0 holds for every
program and the row would be vacuous.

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
-- it is the model `assembleT axes_sequential_stationary familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_sequential_stationary : Model :=
  Assemble.Matter.Amoebot.assembleT axes_sequential_stationary familyGoal parts_sequential_stationary

/-- Source runtime of [Briones2023Asynchronous] Thm 3 / Cor. 4 in 2D (hub task #3734,
`Assemble/Matter/SequentialStationaryRuntime.lean`): persistent assorted frames, public
memory with neighbour Read/Write, fair sequential activations, `GoalIrrevocable`. -/
noncomputable def model_sequential_stationary_briones : Model :=
  MobilityMatters.Assemble.Matter.SequentialStationaryRuntime.model (axesToAssumptions axes_sequential_stationary familyGoal)

/-- The team belongs to the instance. -/
theorem model_sequential_stationary_teamAt (u : model_sequential_stationary.Algo) (w : model_sequential_stationary.World) :
    model_sequential_stationary.teamAt u w = model_sequential_stationary.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
