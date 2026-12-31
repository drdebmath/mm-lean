module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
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
# The model of the variant `deterministic_none` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Deterministic, no orientation" of the family
`leader-election-amoebots`, as the survey records them: `memory = constant`,
`movement = moving`, `scheduler = strong`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_deterministic_none : MatterAxes where
  orientation := .none
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Deterministic, no
orientation" of the family `leader-election-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_deterministic_none : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Deterministic, no orientation" of the family
`leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Emek2019Deterministic] and their Lean reading** (hub
task 273, ruling of 25 Nov 2026).

Space: the triangular grid (§1.1): the triangular lattice; the labels are not
read (F1).

Start: "the particles are, initially, in a contracted configuration" (p. 3),
holes allowed (§1.1.4 p. 7): `Shape/Holes`; expanded starts are also admitted
(E3; target `InitiallyContracted` ).

Agents: constant memory; "P reads the memories of adjacent particles" and may
update theirs (p. 5), per-port mailboxes (fn. 6 p. 6), per-node state in an
expanded particle (p. 6): `Memory/Constant`; no neighbour memory (E1),
head-only view (N2).

Orientation: chirality chosen by an adversary, unknown to the particles, ports
fixed (p. 3): `Orientation/None`, re-chosen every round (E2), stronger than
the paper's adversary.

Scheduler: atomic activations (p. 6), finite inter-activation times (p. 5):
`Scheduler/Strong` = `IsSequential`, fair; faithful.

Movement: expand, contract, push and pull handovers (p. 6): `Movement/Moving`;
split pull, no push (N5).

Connectivity: "the shape is connected at all times" (p. 3):
`Connectivity/Connected` = `StaysConnected`; faithful (but see N5).

Goal: a terminating algorithm, one particle with status L and the others U
(§1.1.4 p. 7): the family goal, no termination (G1), weaker.

Time: "One asynchronous round is completed when each particle is activated at
least once" (p. 6) = `MatterEpoch`; O(L n^2) (Thm 13 p. 23) and chirality
agreement O(L_max^2) (Thm 14 p. 31) need L_out, which is not a model measure.

NOT STATED: the row [Emek2019Deterministic] (`RESULT_NOT_STATED`): the
algorithm needs E1/E2/N2/N5 and the generated row is not comparable with the
paper (not refuted); restated after planned hub task 144 with N2, N5, E3,
`GoalIrrevocable` and L_out as a measure. The team-2 theorem
`TeamShapes.proof_Emek2019Deterministic_deterministic_none_0_team2` is a
lemma, not credit.

Engine readings (hub task 273, findings N1-N5 added to the matter engine
findings; E1-E6 of hub task 272 cited): N1, an oblivious program
(`Memory/Oblivious`, `k ≤ 1` ) has one state and the family goal reads
leadership from the state (`amoebaRun`), so no oblivious program elects one of
two or more particles (`ObliviousNoElection.not_solves_of_oblivious`). N2, an
expanded particle sees only the six neighbours of its head (`lookFrom`,
Matter/LCM.lean), not the union of both endpoints' neighbourhoods, and cannot
tell one expanded particle from two particles. N3, one action per activation
(`AmpAction`), no atomic contraction-then-expansion. N4, `MayDisconnect` reads
connectivity at 0 and at the program constant `p.bound` (`ConnectedAtEnds`),
the same for every instance, so `bound := 0` meets it from every admitted
start. N5, a handover only contracts the puller; the pulled particle expands
later, and there is no push. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_deterministic_none familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_deterministic_none : Model :=
  Assemble.Matter.Amoebot.assembleT axes_deterministic_none familyGoal parts_deterministic_none

/-- The team belongs to the instance. -/
theorem model_deterministic_none_teamAt (u : model_deterministic_none.Algo) (w : model_deterministic_none.World) :
    model_deterministic_none.teamAt u w = model_deterministic_none.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
