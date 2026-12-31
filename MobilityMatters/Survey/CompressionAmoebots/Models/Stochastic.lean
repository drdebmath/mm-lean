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
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CompressionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CompressionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stochastic` of the family `compression-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CompressionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Markov chain, sequential" of the family
`compression-amoebots`, as the survey records them: `algorithm = randomized`,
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
sequential" of the family `compression-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_stochastic : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.CompressionAmoebots.meaning

/-- The **model** of the variant "Markov chain, sequential" of the family
`compression-amoebots`: the configuration is compressed
([Cannon2016Compression]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cannon2016Compression] and their Lean reading** (hub
task 131, 17 Nov 2026).

Start: "an arbitrary connected starting configuration σ0" (§3.1, p. 11): a
connected start, holes allowed (match). Memory and orientation: "constant-size
memory" (p. 4), no compass or coordinate system (p. 6): `Memory/Constant`,
`Orientation/None` (match).

Chain: a particle and a neighbouring location chosen uniformly at random, bias
λ (chain M, §3.1, p. 11; Poisson clocks, §3.2, p. 12): a deterministic program
(C1).

Goal: Thm 4.5 (p. 28): for α > 1, λ > (2+√2)^(α/(α-1)) and n > n*, the
stationary probability that p(σ) ≥ α·pmin is below ζ^√n; Thm 5.2 (p. 31):
expansion for small λ: `CompressionTask` (∃ t, perimeter ≤ α · minPerimeter)
with α in the instance, which the program, chosen first, must meet for every α
> 1 and every n.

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

NOT STATED: the row [Cannon2016Compression] (reviewed table
`RESULT_NOT_STATED` of `scripts/formalize.py` ): a stationary-distribution
result; the deterministic reading asks for minimum-perimeter formation, which
the paper does not claim.

Space and mechanism (hub task 188, 22 Nov 2026): the paper is 2D, the
triangular lattice G∆ with expansion/contraction moves (§3.1, p. 11). The
model's `mechanism := .rotation` and `space := .threeD` are inert level-0
defaults: `MatterFamily.axes` (Assemble/Matter/Core.lean) reads mechanism only
for centralised-transformations and space only for hybrid-shape-formation,
`recorded` drops them from the assumptions, and the parts of this model read
neither. They are not a claim of 3D or of rotations.

Goal read (hub task 188): the model reads the deterministic `CompressionTask`
(Assemble/Matter/Assumptions/Goal/CompressionAmoebots.lean), not the
stationary-distribution predicate `Compresses` of
Survey/CompressionAmoebots/Goal.lean; hence the row is NOT STATED.

Communication (hub task 188): Algorithm A reads occupancy, whether neighbours
are expanded, and the head vs tail of an expanded neighbour (pp. 13-14); the
engine view `AmpView` (Matter/LCM.lean) has occupancy and contracted/expanded
but no head/tail split. No row depends on it.

Perimeter (hub task 188): the paper's p(σ) is the length of the walk around
the outside; `Specs.perimeter` = 3n − e − 3 (Specs/Matter.lean) equals it only
without holes (Lemma 2.3), while the start shape admits holes (`Shape/Holes`),
so `CompressionTask` reads a number that is not p(σ) on a configuration with
holes. No row is stated over it.

Sanity (hub task 188; scratch proofs `T188.S1`, `T188.S2`, checked on 20 Nov
2026, not in the library): the idle program meets the goal on one particle (α
= 2: perimeter 0 ≤ 2·0) and fails on the line of three particles (α = 6/5:
perimeter 4 > 6/5 · 3, the triangle has perimeter 3) on the round-robin fair
run. So the goal is neither unsatisfiable nor met by every algorithm. -/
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

end MobilityMatters.Survey.CompressionAmoebots.Models
