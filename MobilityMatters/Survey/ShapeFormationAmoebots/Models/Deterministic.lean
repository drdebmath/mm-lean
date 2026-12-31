module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `deterministic` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Deterministic, simply connected start, no
chirality" of the family `shape-formation-amoebots`, as the survey records
them: `memory = constant`, `scheduler = strong`, `shape = simply-connected`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_deterministic : MatterAxes where
  orientation := .none
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Deterministic, simply
connected start, no chirality" of the family `shape-formation-amoebots`: one
value file per assumption its assembler reads (the split of the engine by
assumption, `scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_deterministic : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic.meaning

/-- The **model** of the variant "Deterministic, simply connected start, no
chirality" of the family `shape-formation-amoebots`: the particles form a
shape equivalent to the instance's base shape, up to a lattice isometry and an
integer scaling, and keep it, from a contracted start ([DiLuna2020Shape] pp.
8-10; the variant's own goal `ExecGoalEquiv`, hub task 1391), scored by the
number of **rounds**; the lower bound of this variant reads the number of
**moves** (`onMoves`).

The model is assembled from the axes of the variant and from the variant's own
goal; it is the model the survey's claims of the variant are stated over.

**The goal of [DiLuna2020Shape] and its Lean reading** (hub task 1391, from
the acceptance of audit task 316, contract-316.md D2 amended, indep-316.md
findings 9-10).

D2: "form a shape equivalent to SF", two shapes being equivalent when they
differ by a translation, a rotation, an isotropic scaling by a positive factor
and an optional reflection (pp. 8-10, l. 331-409). The variant's own goal
`ExecGoalEquiv`
(`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/Deterministic.lean`,
`Survey/ShapeFormationAmoebots/Goal.lean` ): the occupied nodes are lattice
congruent to `scaledComplex s F`, `s >= 1`, from some round on. The target `F`
is the minimal base shape (`BaseShape`: finite, connected, with an edge,
`MinimalTarget` ), an input condition; the final particles may be expanded
("the particles do not have to be contracted to form a shape", p. 13), and the
number of particles is not tied to the size of `F`. The start is contracted
(p. 8), an input condition (engine finding E3).

D9 (caveat): termination is read on the occupied set ("the occupied nodes stay
equal from the formation on"), not as "no particle contracts or expands
afterwards" (p. 13).

Not formalised: the constant base size `m` and `n >= Theta(m^3)` (Thm 9), the
symmetry condition of Thm 1, and the faces of `F` (`scaledComplex` reads `F`
as its induced closed complex). Engine finding E1: the particles pass no
message, so the paper's algorithm is not expressible (the upper rows stay NOT
STATED); the lower bound (Thm 2, row 3) is restated on
`LineWorkLower.compactEdge`, CONDITIONAL on E1 and not booked. Sanity:
`Deterministic.minimalTarget_edge`, `Deterministic.goal_met`,
`Deterministic.not_every_program` (the stationary program meets the goal on
the contracted edge start and not on one particle). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it reads the variant's own goal
-- `Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic.meaning`
-- (hub task 1391), so it is the old engine's parts with that goal
-- (`Assemble/Matter/SplitCheckVariants.lean`) and not the old engine's model.
noncomputable def model_deterministic : Model :=
  Assemble.Matter.Amoebot.assembleT axes_deterministic familyGoal parts_deterministic

/-- The team belongs to the instance. -/
theorem model_deterministic_teamAt (u : model_deterministic.Algo) (w : model_deterministic.World) :
    model_deterministic.teamAt u w = model_deterministic.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
