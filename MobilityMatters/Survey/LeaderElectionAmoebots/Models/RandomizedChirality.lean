module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `randomized_chirality` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Randomized, with chirality" of the family
`leader-election-amoebots`, as the survey records them:
`algorithm = randomized`, `memory = constant`, `movement = moving`,
`orientation = chirality`, `scheduler = strong`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_randomized_chirality : MatterAxes where
  orientation := .chirality
  scheduler := .strong
  memory := .constant
  algorithm := .randomized
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Randomized, with
chirality" of the family `leader-election-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_randomized_chirality : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Randomized, with chirality" of the family
`leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Derakhshandeh2015Leader] and [Daymude2017Improved] and
their Lean reading** (hub task 274, ruling of 25 Nov 2026).

Space: the triangular lattice (both papers, §1.1): match; the labels
`space := .threeD`, `mechanism := .rotation` are not read (matter finding 0,
hub task 131).

Start: connected, holes allowed (Derakhshandeh Fig. 3, §3.1; Daymude §3.1 p.
14), contracted with empty memory (Derakhshandeh §1.2 pp. 4-5; Daymude §1.3 p.
4; expanded starts by simulation only, Daymude Appendix A.1 p. 25):
`Shape/Holes`, `Connectivity/Connected`; expanded starts admitted with no
simulation semantics (E3).

Agents: anonymous, constant memory, no estimate of n, fixed local ports; bond
memory that both neighbours read and write (Derakhshandeh p. 2; Daymude §1.1
pp. 2-3); coin flips: the uniform program with `Memory/Constant`; no neighbour
memory (E1), no coins (R1).

Orientation: common chirality, no common compass (Derakhshandeh p. 4; Daymude
§1.1): `Orientation/Chirality` within a round, re-chosen every round (E2).

Scheduler: asynchronous, serialised after conflict resolution (Derakhshandeh
§1.1 p. 3; Daymude §1.1 p. 3): `Scheduler/Strong` = fair `IsSequential`; match
for the serialised event order.

Movement: both elections are stationary; the survey records
`movement = moving` (survey-data question for the user).

Time: a round activates every particle at least once (both papers, p. 3) =
`MatterEpoch` (E5). Derakhshandeh Thm 2 (p. 11) is an expected O(Lmax) in a
lockstep cycle model; Daymude Cor. 3 (p. 22) O(n) w.h.p., Thm 2 (p. 21) O(L)
w.h.p., Cor. 4 (p. 25) O(L + D) with termination of all particles. The model's
time is universal success over deterministic runs (R1); Lmax, L and D are not
model measures (hub task 273, C2).

Goal: a unique leader that declares irreversibly and knows it is the only one,
no other particle ever declares (Derakhshandeh p. 5; Daymude §1.3 p. 4): the
family goal, an eventual stable leader flag (E6; `GoalIrrevocable` still
allows a transient earlier flag of the eventual leader).

Faults: none (`faultBudget := 0`); faithful.

NOT STATED: both result rows (reviewed table `RESULT_NOT_STATED` of
`scripts/formalize.py` ): not statable faithfully (E1, R1, E3, irrevocable
goal); restated after hub tasks 143, 144 and 1376. Optimality of moves and
time: unknown, no declaration.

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
-- it is the model `assembleT axes_randomized_chirality familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_randomized_chirality : Model :=
  Assemble.Matter.Amoebot.assembleT axes_randomized_chirality familyGoal parts_randomized_chirality

/-- The team belongs to the instance. -/
theorem model_randomized_chirality_teamAt (u : model_randomized_chirality.Algo) (w : model_randomized_chirality.World) :
    model_randomized_chirality.teamAt u w = model_randomized_chirality.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
