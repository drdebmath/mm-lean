module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Assemble.Matter.BazziStationaryRuntime
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stationary_chirality` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, chirality, weak scheduler" of the
family `leader-election-amoebots`, as the survey records them:
`memory = constant`, `movement = stationary`, `orientation = chirality`,
`scheduler = weak`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_stationary_chirality : MatterAxes where
  orientation := .chirality
  scheduler := .weak
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary, chirality,
weak scheduler" of the family `leader-election-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_stationary_chirality : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, chirality, weak scheduler" of
the family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bazzi2019Stationary] and their Lean reading** (hub task
276, ruling of 25 Nov 2026).

Space: hexagonal cells, the triangular lattice (§2 p. 4): match; the labels
`space := .threeD`, `mechanism := .rotation` are not read (engine finding F1).

Start: connected, holes allowed (p. 2; p. 4: "we do not assume that the graph
is simply connected"), contracted (p. 4: "Without loss of generality we
consider a system in which each particle initially occupies one cell"):
`Shape/Holes` (`ConnectedShape`); expanded starts are also admitted (E3;
target predicate `InitiallyContracted` ). The non-vacuity witness of the lower
bound uses an expanded start (W1).

Agents: anonymous, finite memory; "Particles communicate by writing to their
local memory and reading the local memory of adjacent particles", and "Two
adjacent particles know the port numbers that form the edge between them" (p.
4): the uniform program with `Memory/Constant`; neighbours' memory and ports
are not readable (E1).

Orientation: common chirality, ports 0-5 clockwise from a per-particle port 0,
fixed (p. 4): `Orientation/Chirality` = `CommonChirality` within a round,
re-rotatable every round (E2).

Scheduler: weak, "reading, writing and moving are individually atomic, but
cannot be combined in one atomic step" (p. 2); "a node can be activated any
finite number of times before another node is activated" (p. 5):
`Scheduler/Weak`, every fair round schedule, FSYNC included (E4), and its runs
are fair (fewer than the paper's, implied). Activation: the file
`Family/ScatteringAmoebots/Activation/Adversarial` (a scattering-family file
whose meaning is the plain run; no effect on this variant).

Movement and connectivity: "our leader election algorithm does not involve any
expansion" (p. 4): `Movement/Stationary`, `Connectivity/Connected`; faithful.

Time: "A round is a sequence of steps in which each particles executes at
least one step" (p. 5) = `MatterEpoch` (E5). The O(n^2) bound (abstract p. 1,
Table 1 p. 3) is stated without proof.

Goal: a unique leader if and only if the start has no k-fold rotational
symmetry, otherwise exactly k leaders, k in {2, 3, 6} (abstract p. 1; §6 p.
14): the model reads the family goal, one stable leader on every admitted
start (E6), which §5.3 refutes (`Proofs.not_solves_pair_weak`); the documented
target `GoalStationaryChirality` (`GoalAtMost 6`) is weaker than the paper on
asymmetric starts, and Lean has no symmetry predicate on starts (K1).

Faults: none (`faultBudget := 0`); faithful.

Source rows (hub #2982): the quadratic result uses
BazziStationaryRuntime.upperModel (fixed private clockwise frames, reciprocal
ports, separate atomic reads and owner-only writes, fair activation epochs,
exact stable maximal free orbit). STATED ONLY; the paper states the time bound
without proof and the upper bridge is a proof obligation. The §5.3 row uses
lowerModel on SymmetricStart, with FewerGoal indexed by that start's
symmetricity. The historical exact-two proof is preserved as a separately
named legacy corollary; credit for the stronger binding requires its own proof
and admitted class witness. Move optimality is retired (#151); the open
questions are text only.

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

Engine readings (hub task 276; E1-E6 of hub task 272 cited): K1 (under E6), no
rotational-symmetry predicate on starts and no k-leader goal:
[Bazzi2019Stationary]'s goal and impossibility are indexed by the k-fold
symmetry of the start (k in {2, 3, 6}), while the model asks one leader on
every start and `GoalAtMost 6` allows up to six leaders on asymmetric starts.
T1 (generator), an impossible record whose bound names explicit termination is
generated as a plain `QuestionT` on a goal without termination
(`impossible_prop` of `scripts/formalize.py` reads only the first precondition
and the note, not the bound). W1 (consequence of E3), the non-vacuity witness
of the stationary-chirality lower bound
(`TeamShapes.lb_Bazzi2019Stationary_stationary_chirality_0_met`) uses an
expanded start; with contracted starts every admitted two-particle start is
symmetric, and the witness is replaced by an `Inhabited` theorem on
`pairInstance` plus a cross-class witness (planned with the contracted-starts
task). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_stationary_chirality familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_stationary_chirality : Model :=
  Assemble.Matter.Amoebot.assembleT axes_stationary_chirality familyGoal parts_stationary_chirality

noncomputable def model_stationary_chirality_bazzi : Model :=
  MobilityMatters.Assemble.Matter.BazziStationaryRuntime.upperModel (axesToAssumptions axes_stationary_chirality familyGoal)

noncomputable def model_stationary_chirality_bazzi_fewer : Model :=
  MobilityMatters.Assemble.Matter.BazziStationaryRuntime.lowerModel (axesToAssumptions axes_stationary_chirality familyGoal)

/-- The team belongs to the instance. -/
theorem model_stationary_chirality_teamAt (u : model_stationary_chirality.Algo) (w : model_stationary_chirality.World) :
    model_stationary_chirality.teamAt u w = model_stationary_chirality.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
