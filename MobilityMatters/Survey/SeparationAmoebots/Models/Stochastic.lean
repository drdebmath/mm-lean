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
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.SeparationAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.SeparationAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stochastic` of the family `separation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.SeparationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Markov chain, sequential" of the family
`separation-amoebots`, as the survey records them: `algorithm = randomized`,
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
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Markov chain,
sequential" of the family `separation-amoebots`: one value file per assumption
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
  goal := Assemble.Matter.Assumptions.Goal.SeparationAmoebots.meaning

/-- The **model** of the variant "Markov chain, sequential" of the family
`separation-amoebots`: the coloured particles are separated
([Cannon2019Separation]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cannon2019Separation] and their Lean reading** (hub task
131, 17 Nov 2026).

Colours: a 2-heterogeneous system whose particles read their own and their
neighbours' colours (chain M, p. 8): `MatterInstance.colour`, never shown to
the program (C2, C3).

Parameters: "two bias parameters, λ and γ" (p. 2); Thm 6.8 (p. 21) compression
and Thm 7.10 (p. 30) (β, δ)-separation at stationarity for n large: the
instance has α and h only (the goal's `input` is 1 < α), no λ, γ, β, δ.

Goal: (β, δ)-separated (Def. 2.3, p. 6; Def. 7.1, p. 23): `SeparationTask` (∃
t, α-compressed and `heteroPairs ≤ h` ) with a free h and no δ tolerance.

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

NOT STATED: the row [Cannon2019Separation] (reviewed table `RESULT_NOT_STATED`
of `scripts/formalize.py` ): a stationary-distribution result; the
deterministic reading is false over this model (two particles of distinct
colours, h = 0; finding S1, scratch `T131.separation_row_false` ). -/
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

end MobilityMatters.Survey.SeparationAmoebots.Models
