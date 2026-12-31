module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.HybridShapeFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.HybridShapeFormation.Models.Common

@[expose] public section

/-!
# The model of the variant `space` of the family `hybrid-shape-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.HybridShapeFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Three-dimensional" of the family
`hybrid-shape-formation`, as the survey records them: `space = 3d`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_space : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Three-dimensional" of
the family `hybrid-shape-formation`: one value file per assumption its
assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_space : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.HybridShapeFormation.meaning Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD.meaning

/-- The **model** of the variant "Three-dimensional" of the family
`hybrid-shape-formation`: the tiles form the target shape ([Gmyr2020Tile]),
scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Hinnenthal2024Shape3D] and their Lean reading** (hub
task 133, 17 Nov 2026).

NOT FAITHFUL (hub task 133): the hybrid model of the sources is one active
agent on passive tiles; this model is the amoebot engine, so every row of the
variant is withdrawn (reviewed table `RESULT_NOT_STATED` of
`scripts/formalize.py` ) until a hybrid engine exists (follow-up of task 133).

D1 agents: one active agent on n passive tiles ([Gmyr2020Tile] §1.1 p.376;
[Friemel2026Tile] §2 p.3; [Hinnenthal2024Shape3D] §1.3 p.4) -> every tile is
an amoebot particle running the program, team = n. D2 memory: a deterministic
finite automaton -> `Memory/Oblivious`. D3 time: one action of the agent per
round or step -> the weak asynchronous scheduler, time in epochs.

D4 actions: lift, place, move to a neighbour, terminate, carrying at most one
tile ([Friemel2026Tile], [Hinnenthal2024Shape3D]: the agent may enter tiled
nodes while carrying; [Hinnenthal2024Shape3D] p.5: it starts carrying a tile)
-> amoebot expansion and contraction. D5 connectivity: the tiles T, or T
together with the agent's node while it carries, are connected ->
`StaysConnected` of the particles' nodes.

D6 orientation: the agent keeps its initial orientation ([Gmyr2020Tile] p.377;
[Friemel2026Tile] p.3 a compass; [Hinnenthal2024Shape3D] p.5 arbitrary but
consistent rotation and chirality) -> `Orientation/None`, any labelling per
round. D7 start: n tiles, connected, the agent on a tile -> a connected start
of particles, no agent.

D8 goal: a line north to south, a block, a tree or a triangle up to
translation ([Gmyr2020Tile] Thms 3-6); an exact input target T with |I| = |T|
= n, T simply connected, I ∩ T non-empty and connected, sensed by the agent
([Friemel2026Tile] §2.1 pp.4-5); some icicle ([Hinnenthal2024Shape3D] §1.4
p.5) -> the instance's target up to translation with no cardinality or
shape-class condition: the empty target is admitted and no algorithm solves it
(scratch `planar_claimT_false` ). The sources' goals that need no agent are in
`Survey/HybridShapeFormation/Goal.lean`: `FormsShapeIn`, `IsNSLine`,
`FormsExact`, `ReconfInstance` and `ReconfInstance.supply`.

D9 termination: the agent terminates (Gmyr Thm 3; Hinnenthal §1.4) -> the
tiles are frozen from some round on. D10 measures: m = |I \ T|
([Friemel2026Tile] p.4) -> `M.edges` (= 0); the initial diameter D
([Gmyr2020Tile]) is not a measure of the model.

D11 space: the face-centred cubic lattice, twelve neighbours, rhombic
dodecahedral tiles ([Hinnenthal2024Shape3D] §1.3 p.4) -> the planar
triangular-lattice engine, whose goal input for this variant is
`Space.ThreeD.meaning.planar := False`: the model admits no instance (scratch
`space_claimT_false` ). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_space familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_space : Model :=
  Assemble.Matter.Amoebot.assembleT axes_space familyGoal parts_space

/-- The team belongs to the instance. -/
theorem model_space_teamAt (u : model_space.Algo) (w : model_space.World) :
    model_space.teamAt u w = model_space.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.HybridShapeFormation.Models
