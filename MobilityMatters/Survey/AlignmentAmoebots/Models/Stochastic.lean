module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.AlignmentAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.AlignmentAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stochastic` of the family `alignment-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.AlignmentAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Markov chain, sequential" of the family
`alignment-amoebots`, as the survey records them: `algorithm = randomized`,
`memory = constant`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_stochastic : MatterAxes where
  orientation := .none
  scheduler := .sequential
  memory := .constant
  algorithm := .randomized
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .twoD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Markov chain,
sequential" of the family `alignment-amoebots`: one value file per assumption
its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_stochastic : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.AlignmentAmoebots.meaning

/-- The **model** of the variant "Markov chain, sequential" of the family
`alignment-amoebots`: the particles agree on an orientation
([Kedia2022Alignment]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Kedia2022Alignment] and their Lean reading** (hub task
131, 17 Nov 2026).

Graph: "a finite triangular lattice G∆ of N > n vertices with the toroidal
topology", the particles "connected and hole-free" (§2.1, p. 5): the infinite
lattice and a connected start with holes allowed (`Shape/Holes`). Start: "any
simply connected set of particles" (§3, p. 7), each particle with one of q
orientations (§2, p. 5): every particle starts in `p.init` (C2), so all spins
are equal at round 0. q: "for any q ≥ 2" (abstract): `q` is chosen by the
program (`MatterProgram k q`), the instance has no q.

Communication: a particle compares its orientation with its neighbours' (§3,
p. 7): not readable (C3). Agents: anonymous, constant memory, no global
information (§2, p. 5): the uniform program, `Memory/Constant`,
`Orientation/None` (match).

Goal: δ-aligned (Def. 10, p. 17); Thm 11 (p. 17) bounds the stationary
probability of not being (1-η)-aligned: `AlignmentTask` (∃ t o, (1-δ) n ≤
spinCount), which every run meets at round 0 (C2; scratch
`T131.alignment_task_trivial` ).

Engine (C1-C3, hub task 131): C1 no randomness: `algorithm := .randomized` is
a label only; `Amoebot.Parts` has no random component and
`MatterProgram.compute` is a function, so there is no Markov chain, no
stationary distribution and no bias parameter. C2 uniform start state:
`MatterProgram.toAlgorithm` starts every particle in `p.init`. C3
occupancy-only view: a particle sees for each port only empty / own / other
contracted / other expanded (`Matter.AmpView`), no neighbour state and not its
own colour.

Scheduler: the source activates a particle chosen uniformly at random (Poisson
clocks); the model has the adversarial fair sequential scheduler
(`Scheduler/Sequential`, `Activation/Adversarial` ), every fair run
quantified. Graph: the source's lattice versus the infinite triangular lattice
of the engine, connected start with holes allowed, every n >= 1; the source's
results hold for n large. Time: the source counts chain iterations at
stationarity; the model scores rounds, which no row reads.

NOT STATED: the row [Kedia2022Alignment] (reviewed table `RESULT_NOT_STATED`
of `scripts/formalize.py` ): a stationary-distribution result the
deterministic engine cannot state, whose deterministic reading is trivially
true.

Space and mechanism (hub task 167, 20 Nov 2026): the 2D triangular lattice
with expansion/contraction moves ([Kedia2022Alignment] §2, §2.1, pp. 4-5):
`space := .twoD`. Mechanism: not read (the family's axes exclude it,
`axesToAssumptions` ); the amoebot engine's expansion/contraction is the
paper's spatial move, and the `mechanism` label (rotation | sliding) has no
amoebot value.

Sanity (hub task 167; scratch proof `T167.sanity`, checked on 20 Nov 2026, not
in the library): the idle program solves the one-particle instance (δ = 0),
and the program that always contracts its head fails on an admitted start with
an expanded particle (the configuration disconnects). The task itself is
trivial; only the connectivity clause separates algorithms, and the failing
witness relies on an expanded start (engine finding E3). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_stochastic familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_stochastic : Model :=
  Assemble.Matter.Amoebot.assembleT axes_stochastic familyGoal parts_stochastic

/-- The team belongs to the instance. -/
theorem model_stochastic_teamAt (u : model_stochastic.Algo) (w : model_stochastic.World) :
    model_stochastic.teamAt u w = model_stochastic.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.AlignmentAmoebots.Models
