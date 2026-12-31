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
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.BridgingAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BridgingAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stochastic` of the family `bridging-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BridgingAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Markov chain, sequential" of the family
`bridging-amoebots`, as the survey records them: `algorithm = randomized`,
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
sequential" of the family `bridging-amoebots`: one value file per assumption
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
  goal := Assemble.Matter.Assumptions.Goal.BridgingAmoebots.meaning

/-- The **model** of the variant "Markov chain, sequential" of the family
`bridging-amoebots`: the particles bridge the two sites
([AndresArroyo2018Bridging]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [AndresArroyo2018Bridging] and [Oh2024Bridge] and their
Lean reading** (hub task 131, 17 Nov 2026).

Instance: "(L, O, σ0, c, α)" with land L, two objects O, a valid start that is
connected and "connects the objects" (§1.3, p. 4), and particles that tell
land from gap: `MatterInstance` with two bare sites `site₁ site₂`, no land, no
objects, no c, any connected start (the goal's `input` is `True` ),
occupancy-only view (C3).

Goal: the weighted perimeter p(σ, c) within an α-factor of its minimum "with
high probability" (pp. 4-5; Thm 3.6, p. 12; gap-angle trade-off, Thms 4.5,
4.9, pp. 19, 22); [Oh2024Bridge]: a single bridge forms almost certainly for
large biases η, β (abstract; Thms 5, 10): the bridge goal (eventually forever
the tail configuration contains both sites and is connected), no perimeter, no
cost, no α.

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

NOT STATED: the rows [AndresArroyo2018Bridging] and [Oh2024Bridge] (reviewed
table `RESULT_NOT_STATED` of `scripts/formalize.py` ): stationary-distribution
results; the deterministic reading is false over this model (one particle, two
distinct sites; scratch `T131.bridging_row_false` ).

Space and mechanism (hub task 174, 20 Nov 2026): the 2D triangular lattice
with expansion/contraction moves ([AndresArroyo2018Bridging] §1.2):
`space := .twoD`. Mechanism: not read (the family's axes exclude it,
`axesToAssumptions` ); the amoebot engine's expansion/contraction is the
paper's movement, and the `mechanism` label (rotation | sliding) has no
amoebot value. -/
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

end MobilityMatters.Survey.BridgingAmoebots.Models
