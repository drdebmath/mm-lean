module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `randomized_stationary` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, randomized, sequential, holes
allowed" of the family `leader-election-amoebots`, as the survey records them:
`algorithm = randomized`, `memory = constant`, `movement = stationary`,
`scheduler = sequential`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_randomized_stationary : MatterAxes where
  orientation := .none
  scheduler := .sequential
  memory := .constant
  algorithm := .randomized
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary,
randomized, sequential, holes allowed" of the family
`leader-election-amoebots`: one value file per assumption its assembler reads
(the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_randomized_stationary : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, randomized, sequential, holes
allowed" of the family `leader-election-amoebots`: the particles elect a
leader ([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Warner2026FaultTolerant] and their Lean reading** (hub
task 274, ruling of 25 Nov 2026).

Space: the triangular lattice and the FCC lattice (§2 pp. 25:2-25:3): the
triangular lattice only; FCC is outside the 2D engine (survey-data question);
the labels `space := .threeD`, `mechanism := .rotation` are not read (matter
finding 0, hub task 131).

Start: identical anonymous contracted particles, connected, holes allowed
(§2): `Shape/Holes`, `Connectivity/Connected`; expanded starts also admitted
(E3).

Agents: constant memory (logarithmic coordinates streamed or distributed),
reads of the neighbours' states, coins (§2, §3.2): the uniform program with
`Memory/Constant`; no neighbour reads (E1), no coins (R1).

Orientation: private frames, reflections included, fixed; neighbours know
their relative orientation across each occupied edge; no common compass (§2):
`Orientation/None`; frames re-chosen every round (E2), relative orientations
not readable (E1).

Scheduler: sequential atomic activations (§2.3), no explicit per-particle
fairness clause: `Scheduler/Sequential` = fair `IsSequential` (fewer runs than
the paper's, implied).

Movement and connectivity: no physical movement in §3.2:
`Movement/Stationary`; faithful.

Time: §3.2 (p. 25:3) asserts O(n log n) "runtime" w.h.p. after the last crash
without proof and without naming the unit; the model counts `MatterEpoch`
rounds of universal success (E5, R1).

Goal: one particle irreversibly declares leader and all others declare
non-leader (§2.4): the family goal (E6).

Faults: crash-recovery, a crash clears memory into a detectable state,
finitely many crashes, progress after the last (§2): NOT FORMALISED (C1); the
model has `faultBudget := 0`.

NOT STATED: the row [Warner2026FaultTolerant] (result) and optimal moves
(reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ): false over
this model by E1 (two-particle line, audit 274), and not faithful (R1, E1, C1,
E6); the moves row was stated on the time slot (contract M1 of hub task 275)
and is retired (hub task 151); restated after hub tasks 143, 144 and 1376.
Optimality of time: unknown, no declaration; the two open questions are text
only.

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
per-variant goal of Survey/LeaderElectionAmoebots/Goal.lean.

Engine readings (hub task 274; E1-E6 of hub task 272 cited): R1 (matter
finding 2), no random runs: the axis `algorithm = randomized` is recorded but
not read, so expected and w.h.p. bounds cannot be stated (planned: hub task
143). S1, every particle starts at the uniform `p.init`
(Assemble/Matter/Amoebot/Base.lean), so self-stabilisation from arbitrary
registers cannot be stated. S2, the schedulers are per-particle fair
`IsSequential`; Gouda fairness (successor coverage of recurrent
configurations) is not available. C1, no crash-recovery events: NOT FORMALISED
(no task). Regression example for hub task 144: the two-particle line with
frames a half-turn apart refutes every stationary model here only by E1; after
E1 is fixed it must no longer do so. The activation part
`Family/ScatteringAmoebots/Activation/Adversarial` of all three models is a
scattering-family file whose meaning is the plain run (no effect). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_randomized_stationary familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_randomized_stationary : Model :=
  Assemble.Matter.Amoebot.assembleT axes_randomized_stationary familyGoal parts_randomized_stationary

/-- The team belongs to the instance. -/
theorem model_randomized_stationary_teamAt (u : model_randomized_stationary.Algo) (w : model_randomized_stationary.World) :
    model_randomized_stationary.teamAt u w = model_randomized_stationary.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
