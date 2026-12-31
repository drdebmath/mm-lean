module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `universal` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Universal shapes, sequential, randomized" of
the family `shape-formation-amoebots`, as the survey records them:
`algorithm = randomized`, `memory = constant`, `orientation = chirality`,
`scheduler = sequential`, `shape = simply-connected`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_universal : MatterAxes where
  orientation := .chirality
  scheduler := .sequential
  memory := .constant
  algorithm := .randomized
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Universal shapes,
sequential, randomized" of the family `shape-formation-amoebots`: one value
file per assumption its assembler reads (the split of the engine by
assumption, `scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_universal : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Sequential.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.meaning

/-- The **model** of the variant "Universal shapes, sequential, randomized" of
the family `shape-formation-amoebots`: the particles form a translate of the
instance's target node set and keep it (the family goal,
`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots.lean`; the variant's
source is [Derakhshandeh2016Universal], whose goal differs, see below), scored
by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Derakhshandeh2016Universal] and their Lean reading**
(hub task 317, Step-1 contract of 24 Nov 2026, approved with conditions by the
coordinator, 25 Nov 2026; SPAA 2016, pp. 289-298).

Space and body: the geometric amoebot model on G_eqt, anonymous particles that
expand and contract (p. 290): `amoebaSystem` on the triangular lattice; the
labels `space := .threeD`, `mechanism := .rotation` are unread by this family.

Scheduler and time: "only one particle is active at a time", fair; a round
ends once every particle has been activated at least once (p. 290):
`IsSequential` and rounds = `MatterEpochs`, worst case over admitted runs
(faithful). The activation part `Activation.Adversarial` is the scattering
family's default and adds nothing to the scheduler.

Communication (U1, engine finding E1): "a constant-size shared local memory
that can be read and written to by any neighboring particle" (p. 290); the
engine's view is occupancy only, neighbours' memory reads as `none`, so the
paper's token-passing algorithm is not expressible. Memory: a finite state
set, as "constant-size" (faithful apart from the sharing).

Orientation (U4, E2): common chirality with fixed port offsets (p. 290);
`CommonChirality` with offsets re-chosen every round, stronger than the paper
(the algorithm stores ports, p. 293).

Start (U2, E3): "initially all particles are contracted and they are arranged
in a triangle", the last row possibly incomplete, with a unique leader at a
vertex that stores S (p. 291); the model admits any simply connected start,
expanded ones included, with every particle in the program's one initial
state, so there is no leader. The survey's "well-initialised configuration"
and `shape = simply-connected` are not the paper's triangle start.

Goal (U3): a representation of S, a constant-size connected set of faces, up
to translation, rotation by a multiple of 60 degrees (no reflection) and
isotropic scaling, expanded particles allowed at the end (pp. 290-291); the
model asks for a translate of an arbitrary connected n-node node set (the
family goal), read on the occupied set (termination is not read).

Target (U5, TB1, target blindness): the paper's leader holds S; the engine's
program has no target field and its admitted runs depend only on the start, so
no program solves two admitted instances with one start and non-translate
targets (scratch `T317.target_blind`, ownscratch/lane2/t317/Sanity.lean). The
O-constant of a ClaimT is uniform over targets, while the paper's depends on
the constant-size S (U6).

Randomness: the algorithm is deterministic given the leader; the randomised
leader election is a remark (p. 291). `algorithm = randomized` is a label only
(read by no part).

Consequence: the result (Thm 2), the lower bound (Thm 3) and the time
optimality are NOT STATED (`RESULT_NOT_STATED` of `scripts/formalize.py`, hub
task 317): over this model the ClaimT is false and the lower bound vacuous
(TB1). The moves optimality is unknown (no declaration).

NOT FORMALISED (follow-up of hub task 317, a per-variant goal): the leader
holding S (per-particle initial states, or S fixed per claim class), the face
reading of S and its minimality, communication (E1), persistent ports (E2),
feasibility for small n (a scale with n ≤ |V(λS)| ≤ 2n is needed, so the
restated rows carry a threshold n₀), and termination read on occupancy. -/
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

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
