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
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CoatingAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `universal` of the family `coating-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CoatingAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Universal coating" of the family
`coating-amoebots`, as the survey records them: `algorithm = randomized`,
`memory = constant`, `orientation = chirality`, `scheduler = strong`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_universal : MatterAxes where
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

/-- The **meanings of the assumptions** of the variant "Universal coating" of
the family `coating-amoebots`: one value file per assumption its assembler
reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_universal : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning

/-- The **model** of the variant "Universal coating" of the family
`coating-amoebots`: the particles coat the object
([Derakhshandeh2017Coating]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Derakhshandeh2017Coating] / [Daymude2018Coating] and
their Lean reading** (hub task 132, step-1 contract of 17 Nov 2026).

Space: the triangular lattice G_eqt, particles expand and contract
(Derakhshandeh p.3): `amoebaSystem` on the triangular lattice; the labels
`space := .threeD`, `mechanism := .rotation` are unread (engine finding F1).

Object and valid instance: "The particles are all contracted and start in an
idle state"; V(O) and V(P) ∪ V(O) connected; V_eqt \ V(O) connected (no
holes); V_eqt \ V(O) 2(⌈B/n⌉+1)-connected (Derakhshandeh §1.2 p.4-5; Daymude
§1.2 p.4): the family goal's input is `True`, so any object is admitted, the
empty one included (contract D1); the paper's reading is
`Survey.CoatingAmoebots.ValidUniversal`. The object is read only by the goal:
particles neither see it nor are kept out of it (E7).

Start shape: `ConnectedShape` of V(P) alone, while the papers ask V(P) ∪ V(O)
connected (D2); expanded starts are admitted (E3).

Connectivity: `StaysConnected` of V(P) at every step; the papers ask
connectivity of the start only (D3).

Communication: "a constant-size shared local memory that can be read and
written to by any neighboring particle" (Derakhshandeh p.3): none, the view is
occupancy only (E1). Handover is the contraction half only, no atomic
push/pull (D6).

Orientation: each particle labels its ports clockwise with a fixed offset
(Derakhshandeh p.3): `CommonChirality`, offsets re-chosen every round (E2).

Randomness: the leader election is randomised (Derakhshandeh p.16; Daymude
sect. 4.3, Thm 2 "w.h.p."): the engine is deterministic,
`algorithm = randomized` is a label only (D8).

Scheduler and time: sequential activations, "only one particle is active at a
time", fair (Derakhshandeh p.4): `StrongScheduler`; asynchronous rounds =
`MatterEpochs` (E5, a match). Work = number of movements (p.4): the model
counts rounds; the moves measure is `Model.onMoves` (task 113).

Goal: "reaches a stable legal configuration", legal = all contracted and
min_{v ∉ P ∪ O} d(v,O) ≥ max_{v ∈ P} d(v,O) (Derakhshandeh p.5; Daymude p.4):
the model reads `Specs.Coats` (some round, no stability, no contraction; E6);
the paper's reading is `Survey.CoatingAmoebots.GoalUniversalStable`, which
implies `Specs.Coats` (`goalUniversalStable_coats`).

Consequence: every result, lower bound and optimality row of this variant is
NOT STATED (`RESULT_NOT_STATED`, hub task 132); over this model the upper rows
were false (empty object) and the lower rows vacuous (scratch `T132.*`,
ownscratch/t132/Refute.lean, not kept in the library). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_universal familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_universal : Model :=
  Assemble.Matter.Amoebot.assembleT axes_universal familyGoal parts_universal

/-- The team belongs to the instance. -/
theorem model_universal_teamAt (u : model_universal.Algo) (w : model_universal.World) :
    model_universal.teamAt u w = model_universal.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.CoatingAmoebots.Models
