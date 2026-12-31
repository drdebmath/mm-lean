module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `deterministic_chirality` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Deterministic, with chirality" of the family
`leader-election-amoebots`, as the survey records them:
`connectivity = may-disconnect`, `memory = constant`, `movement = moving`,
`orientation = chirality`, `scheduler = strong`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_deterministic_chirality : MatterAxes where
  orientation := .chirality
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .mayDisconnect
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Deterministic, with
chirality" of the family `leader-election-amoebots`: one value file per
assumption its assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_deterministic_chirality : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Deterministic, with chirality" of the family
`leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Dufoulon2021Efficient] and their Lean reading** (hub
task 273, ruling of 25 Nov 2026).

Space: the triangular grid (§2, pp. 6-7): the triangular lattice; the labels
`space := .threeD`, `mechanism := .rotation` are not read by leader election
(engine finding F1).

Start: "connected, non-empty contracted configurations" (p. 8), holes allowed
(p. 2): `Shape/Holes` (`ConnectedShape`); expanded starts are also admitted
(E3; target predicate `InitiallyContracted` ).

Agents: anonymous, constant memory, read and write the neighbours' memory and
know their port numbers (pp. 7-8): `Memory/Constant`; neighbours' memory and
ports are not readable (E1), and an expanded particle sees only its head's
neighbours (N2).

Orientation: common chirality, clockwise, fixed ports (p. 7):
`Orientation/Chirality` = `CommonChirality` within a round, re-rotatable every
round (E2).

Scheduler: atomic activations, fair (p. 8), "strong" (p. 2):
`Scheduler/Strong` = `IsSequential`, fair; faithful.

Movement: expand, contract to head or tail, handover performed by either
particle (p. 8): `Movement/Moving`; the handover is a split pull, no push
(N5).

Connectivity: "connected at the beginning and at the end of an algorithm" (p.
8): `MayDisconnect` = `ConnectedAtEnds p.bound`, read at a program constant
(N4), weaker than the paper.

Goal: unique leader, all others follower, system connected, and the algorithm
terminates (§2.3 p. 9, p. 8): the family goal (eventual stable unique leader),
no termination (G1), no end connectivity (N4).

Time: asynchronous rounds (p. 8) = `MatterEpoch` (E5); O(L_out + D) (Thm 41 p.
41) and O(D_A) (Thm 18 p. 16) need L_out, D, D_A, which are not model
measures.

NOT STATED: the row [Dufoulon2021Efficient] (reviewed table
`RESULT_NOT_STATED` of `scripts/formalize.py` ): the algorithm needs
E1/E2/N2/N5 and the generated row is not comparable with the paper (not
refuted); restated after planned hub task 144 with N2, N4, E3,
`GoalIrrevocable` and L_out, D as measures. The team-2 theorem
`TeamShapes.proof_Dufoulon2021Efficient_deterministic_chirality_0_team2` is a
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
-- it is the model `assembleT axes_deterministic_chirality familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_deterministic_chirality : Model :=
  Assemble.Matter.Amoebot.assembleT axes_deterministic_chirality familyGoal parts_deterministic_chirality

/-- The team belongs to the instance. -/
theorem model_deterministic_chirality_teamAt (u : model_deterministic_chirality.Algo) (w : model_deterministic_chirality.World) :
    model_deterministic_chirality.teamAt u w = model_deterministic_chirality.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
