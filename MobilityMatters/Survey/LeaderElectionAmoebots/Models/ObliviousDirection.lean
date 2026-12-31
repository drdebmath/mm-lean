module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `oblivious_direction` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Oblivious, common compass, holes allowed" of
the family `leader-election-amoebots`, as the survey records them:
`memory = oblivious`, `movement = moving`, `orientation = full`,
`scheduler = sequential`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_oblivious_direction : MatterAxes where
  orientation := .full
  scheduler := .sequential
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Oblivious, common
compass, holes allowed" of the family `leader-election-amoebots`: one value
file per assumption its assembler reads (the split of the engine by
assumption, `scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_oblivious_direction : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Full.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Oblivious, common compass, holes allowed" of
the family `leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Chalopin2026Holes] and their Lean reading** (hub task
273, ruling of 25 Nov 2026).

Space: the triangular grid G∆ (§2 p. 6): the triangular lattice; the labels
are not read (F1).

Start: "P occupies a connected subset of nodes" (p. 6), holes allowed,
self-stabilising: "any number of particles may initially be expanded" (p. 8):
`Shape/Holes`, expanded starts admitted (E3 matches the paper here).

Agents: "each particle is oblivious (i.e., has no memory), has no
communication capabilities" (p. 6): `Memory/Oblivious` (`k ≤ 1`, the action
blind to the state) and no communication (E1 matches). With one state the
family goal, read from the state, fails for n ≥ 2 (N1,
`ObliviousNoElection.not_claimT_oblivious_direction` ).

View: an expanded particle has eight ports, the union of both endpoints'
neighbourhoods, and knows whether two adjacent occupied nodes are one expanded
particle or two (p. 6, essential p. 10): the head-only six-node view (N2).

Orientation: "all particles agree on all directions" (p. 7), fixed:
`Orientation/Full` = `FullOrientation` within a round; the common compass may
rotate every round (E2).

Scheduler: "sequential unfair scheduler" (p. 7): `Scheduler/Sequential` =
`IsSequential`, fair; admits fewer runs than the paper (weaker, implied by the
paper).

Movement: an atomic move is at most one contraction then at most one expansion
(p. 7): one `AmpAction` per activation (N3).

Connectivity: moves keep the system connected (p. 7): `Connectivity/Connected`
= `StaysConnected`; faithful.

Goal: "eventually reaches a final configuration that contains exactly one
particle without neighbours in directions 0,1,2 and 5, in a silent and
self-stabilising manner" (Thm 1 p. 17); no leader state (p. 2): the family
goal reads a state-held leader (N1); no silence requirement.

Restated (hub task #2981): the row [Chalopin2026Holes] is
`HolesRuntime.ClaimHoles` (Assemble/Matter/HolesRuntime.lean), a source
runtime with N2 (two-endpoint view), N3 (atomic contract-then-expand), one
common compass and the unfair sequential scheduler, read with the positional
goal `VariantGoals.Holes.Goal`; this generated model keeps N1-N3 and is not
used by the row. STATED ONLY.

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
-- it is the model `assembleT axes_oblivious_direction familyGoal` of the old
-- engine (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_oblivious_direction : Model :=
  Assemble.Matter.Amoebot.assembleT axes_oblivious_direction familyGoal parts_oblivious_direction

/-- The team belongs to the instance. -/
theorem model_oblivious_direction_teamAt (u : model_oblivious_direction.Algo) (w : model_oblivious_direction.World) :
    model_oblivious_direction.teamAt u w = model_oblivious_direction.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
