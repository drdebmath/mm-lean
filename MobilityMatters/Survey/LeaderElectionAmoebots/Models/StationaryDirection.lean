module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Assemble.Matter.StationaryDirectionRuntime
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `stationary_direction` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, common direction, no chirality"
of the family `leader-election-amoebots`, as the survey records them:
`memory = constant`, `movement = stationary`, `orientation = direction`,
`scheduler = strong`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_stationary_direction : MatterAxes where
  orientation := .direction
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary, common
direction, no chirality" of the family `leader-election-amoebots`: one value
file per assumption its assembler reads (the split of the engine by
assumption, `scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_stationary_direction : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Direction.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, common direction, no chirality"
of the family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Chalopin2026Stationary] and their Lean reading** (hub
task 276, ruling of 25 Nov 2026).

Space: the triangular grid G∆ (§2 p. 4): the triangular lattice; the labels
`space := .threeD`, `mechanism := .rotation` are not read (engine finding F1).

Start: "a finite, connected subset of G∆, such that each of the nodes in this
subset contains exactly one particle" (p. 4), obstacles (holes) allowed:
`Shape/Holes` (`ConnectedShape`); expanded starts are also admitted (E3;
target predicate `InitiallyContracted` ).

Agents: "constant memory and they cannot move, but they can communicate with
particles at distance one by exchanging messages"; "both p and p' know the
ports m is sent and received through" (p. 4): the uniform program with
`Memory/Constant`; no communication (E1).

Orientation: ports 0 (East) and 3 (West) common, "For directions that are not
0 or 3, the port numbers are not consistent" (p. 4), fixed; chirality
agreement is detected by exchanging ports (Notes 1-3, pp. 4-5):
`Orientation/Direction` = `CommonDirection` within a round, each particle's
flip re-chosen every round (E2).

Scheduler: "fair asynchronous scheduler so that every particle is activated
infinitely often and it is possible but not necessary that all particles are
activated simultaneously" (p. 4): `Scheduler/Strong` = `IsSequential`, fair;
admits fewer runs than the paper (weaker, implied by the paper). The survey
records `scheduler = strong`; `weak` would match the paper (survey-data
decision of the user, pending). Activation: the file
`Family/ScatteringAmoebots/Activation/Adversarial` (a scattering-family file
whose meaning is the plain run; no effect on this variant).

Movement and connectivity: stationary (p. 4: "they cannot move"):
`Movement/Stationary`, `Connectivity/Connected`; faithful.

Time: "In each activation unit, every particle is activated at least once",
"usually called a round" (§6 p. 20) = `MatterEpoch` (E5); O(n^3) is the
analysis of §6 p. 20, tight for the algorithm (Fig. 5), with no lower bound
for the problem.

Goal: implicit termination, "a unique particle eventually switches its state
to leader and no particle ever changes state again, but particles never know
whether the algorithm has terminated" (p. 2): the family goal (eventual stable
unique leader), weaker (G1: no irrevocability, no silence). Theorem 1 (p. 6)
is about explicit termination, which the goal cannot express (T1).

Faults: none (`faultBudget := 0`); faithful.

NOT STATED: the rows [Chalopin2026Stationary] (result) and optimal moves
(reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ): false over
this model by E1 (twin configuration, argued in audit 276); the moves row was
stated on the time slot (contract M1 of hub task 275) and is retired (hub task
151). Optimality of time: unknown, no declaration.

Explicit reader (hub task #2983): `model_stationary_direction_explicit_sync`
(`StationaryDirectionRuntime.modelExplicitSync`), Thm 1 p. 6 only: contracted
starts with holes, one fixed reflection per particle with common East/West,
one-hop messages with both port labels, `IsFSync`, `Stationary.ExplicitGoal`
with the program's own terminal marking. The lower bound (Thm 1) is bound to
it alone (`ROW_BINDINGS`), as the uniform `QuestionT`; STATED ONLY. The async
implicit reader `modelImplicitAsync` is staged until the strong→weak decision
(survey-data-batch-23nov.md:75); `model_stationary_direction` stays the strong
builder.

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
-- it is the model `assembleT axes_stationary_direction familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_stationary_direction : Model :=
  Assemble.Matter.Amoebot.assembleT axes_stationary_direction familyGoal parts_stationary_direction

/-- Explicit-termination, fully synchronous reader of [Chalopin2026Stationary] Thm 1 p. 6 (hub task
#2983, `Assemble/Matter/StationaryDirectionRuntime.lean`): contracted stationary starts with holes
allowed, one fixed private reflection per particle with common East/West, one-hop messages with both
port labels, `IsFSync`, `Stationary.ExplicitGoal` with the program's own terminal marking. It does
not read `scheduler = strong` (its scheduler is Thm 1's own). -/
noncomputable def model_stationary_direction_explicit_sync : Model :=
  MobilityMatters.Assemble.Matter.StationaryDirectionRuntime.modelExplicitSync (axesToAssumptions axes_stationary_direction familyGoal)

/-- The team belongs to the instance. -/
theorem model_stationary_direction_teamAt (u : model_stationary_direction.Algo) (w : model_stationary_direction.World) :
    model_stationary_direction.teamAt u w = model_stationary_direction.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
