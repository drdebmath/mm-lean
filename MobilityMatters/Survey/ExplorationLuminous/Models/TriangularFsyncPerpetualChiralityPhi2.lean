module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRound
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `triangular_fsync_perpetual_chirality_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Triangular grids, FSYNC, perpetual,
chirality, $\\varphi = 2$" of the family `exploration-luminous`, as the survey
records them: `chirality = common`, `direction = undirected`,
`dynamics = static`, `faults = none`, `goal = perpetual`, `memory = lights`,
`network = triangular`, `scheduler = fsync`, `visibility = phi-2`. The axes
the variant does not record are the defaults of the family. The **crash
budget** of the variant is `f = 0`: the number of robots that may crash is a
parameter of the variant and not of the instance. The **start policy** is
`designated` (S5). -/
def axes_triangular_fsync_perpetual_chirality_phi2 : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi2
  planeVisibility := .unlimited
  chirality := .common
  frames := .none
  goal := .perpetual
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  topology := .triangular
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Triangular grids, FSYNC, perpetual,
chirality, $\\varphi = 2$" of the family `exploration-luminous`: the robots
explore the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_triangular_fsync_perpetual_chirality_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Triangular grids,
FSYNC, perpetual, chirality, $\\varphi = 2$" of the family
`exploration-luminous`: one value file per assumption its topology reads (the
split of the engine by assumption, `scripts/graphrobot_assumption_files.json`,
13 Nov 2026). -/
def parts_triangular_fsync_perpetual_chirality_phi2 : Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.Common.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  frameConsistency := Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRound.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning

/-- The **model** of the variant "Triangular grids, FSYNC, perpetual,
chirality, $\\varphi = 2$" of the family `exploration-luminous`: the robots
explore the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2025Triangular] and their Lean reading** (hub task
252, ruling of 22 Nov 2026; printed pages 249-253). The model is the split
engine's `Topology/Triangular` assembly
(`Assemble/GraphRobots/Assumptions/Model/Topology/Triangular.lean`).

Grid size (declared deviation): the source considers "the RETGs with at least
four columns and each column with at least four nodes" (§2 p. 251); the Lean
instances have a, b ≥ 3 (`Triangular/Base.lean` l. 33, 35) and every instance
is admitted (`Designated.ok`), so the upper rows are required on grids the
source excludes: stronger than the source, already proved there.

Grid shape (declared deviation): a RETG is every rectangle with two sides on
lattice lines (pp. 250-251, Fig. 1), whose columns have equal lengths or
alternate b, b - 1; `triGraph a b` has a columns of b nodes each
(`Graphs/TriangularGrid.lean` l. 12-16), the equal-column RETGs only. The
upper rows are weaker than the source on the alternating shapes; the lower row
is unaffected (its adversary picks an 11 × 11 grid).

Collisions (declared deviation, pending hub task 154): the source's goal is to
"visit each node of the RETG infinitely many times without any collision" (§2
p. 251); the model has towers (`Engine/Exclusivity/Towers.lean` l. 20) and the
perpetual goal has no exclusivity conjunct, so the result row does not certify
collision-freedom (engine finding GR-excl: no exclusive filter on runs).

Knowledge: the program reads the sides a, b (engine finding GR3); lights force
one internal state (`Memory/Lights`). Upper rows are unaffected; the one-robot
lower bound holds against per-grid programs.

Chirality: common chirality, "the robots have common chirality" (§2 p. 251),
frames oriented per robot and round (`Topology/Triangular.lean` l. 73),
self-inconsistent as in the sketches. View: φ = 2 hops, strong multiplicity,
transparent (the source says nothing of opacity). FSYNC: `FSync.meaning`. No
faults; perpetual.

Start (declared deviation, convention S5): Def. 5.1 p. 253 starts from every
configuration of two robots on one column or diagonal line within two hops,
coloured L and F; the model uses the program's designated start, so the result
row is implied by the source's claim and weaker than it.

Rows: the result (2 robots, 2 colours, AV222RL) is given by the source as an
idea only (§5 p. 253, no rule table, no theorem); proved for a reconstruction,
without the no-collision conjunct. The agents lower bound (Thm 3.1 p. 251,
sketch only) and the agents optimality (conclusion p. 253) are FAITHFUL. The
colours optimality stays unknown and is not stated (Thm 3.2 p. 251 is argued
for robots without chirality).

Sanity (library): the reconstruction meets the goal on every grid
(`TriangularLights.lean`); every one-robot program fails on the 11 × 11 grid
(`TriangularOneRobot.lean`). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `assemble axes_triangular_fsync_perpetual_chirality_phi2 goal_triangular_fsync_perpetual_chirality_phi2`
-- of the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_triangular_fsync_perpetual_chirality_phi2 : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.assemble
    axes_triangular_fsync_perpetual_chirality_phi2 goal_triangular_fsync_perpetual_chirality_phi2 parts_triangular_fsync_perpetual_chirality_phi2

end MobilityMatters.Survey.ExplorationLuminous.Models
