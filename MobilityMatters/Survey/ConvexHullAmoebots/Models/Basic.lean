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
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ConvexHullAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ConvexHullAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `basic` of the family `convex-hull-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ConvexHullAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "No orientation" of the family
`convex-hull-amoebots`, as the survey records them: `memory = constant`,
`scheduler = strong`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_basic : MatterAxes where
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

/-- The **meanings of the assumptions** of the variant "No orientation" of the
family `convex-hull-amoebots`: one value file per assumption its assembler
reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_basic : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ConvexHullAmoebots.meaning

/-- The **model** of the variant "No orientation" of the family
`convex-hull-amoebots`: the particles form the convex hull of the object
([Daymude2020Hull]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Daymude2020Hull] and their Lean reading** (hub task 190,
20 Nov 2026).

Space: the triangular lattice G∆, particles expand and contract (p.2):
`amoebaSystem` on the triangular lattice; the labels `space := .threeD`,
`mechanism := .rotation` are unread (engine finding F1).

Object: "a finite, static, simply connected set of nodes", particles
"differentiate between object nodes and nodes occupied by other particles"
(p.4): `MatterInstance.object` is any set, read only by the goal; particles do
not see it and may enter it (E7).

Start: "a finite, connected system of initially contracted particles", "a
unique leader particle ℓ initially adjacent to O", "|P| > log2(|H(O)|)" (p.5):
`ConnectedShape`; expanded starts are admitted (E3); one initial state for
every particle, no leader (C2); the size condition is absent.

Communication: a memory "it and its neighbors can directly read from and write
to" (p.3): none, the view is occupancy only (E1).

Orientation: fixed port offsets per particle (p.3, Fig. 1c): `NoOrientation`,
re-chosen every round, reflections admitted (E2).

Scheduler and time: asynchronous, serialisable to one active particle at a
time, fair (p.3-4); "an asynchronous round is complete once every particle has
been activated at least once" (p.4): `StrongScheduler` (sequential, fair),
time on `MatterEpochs` (E5, a match).

Memory, faults: constant memory, all particles non-faulty (p.3):
`ConstantMemoryRule`, no faults.

Goal: "every node of H(O) is occupied by a contracted particle" (p.5): the
model reads `FormsConvexHull` (occupied nodes = H(O), stable), stronger when
|P| ≠ |H(O)| and weaker on contraction; the paper's reading is
`Survey.ConvexHullAmoebots.CoversHullContracted` (equivalent when all
particles are contracted and |P| = |H(O)|,
`coversHullContracted_iff_formsConvexHull` ).

Consequence: Thm 33 is NOT STATED for this variant (`RESULT_NOT_STATED`); its
ClaimT was false over this model by object blindness (E7; scratch proof
`T190.row_false`, checked in the coordinator ruling of 20 Nov 2026, not kept
in the library). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_basic familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_basic : Model :=
  Assemble.Matter.Amoebot.assembleT axes_basic familyGoal parts_basic

/-- The team belongs to the instance. -/
theorem model_basic_teamAt (u : model_basic.Algo) (w : model_basic.World) :
    model_basic.teamAt u w = model_basic.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.ConvexHullAmoebots.Models
