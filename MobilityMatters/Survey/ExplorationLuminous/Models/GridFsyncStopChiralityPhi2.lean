module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_fsync_stop_chirality_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`, as the survey records
them: `chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = terminating`, `memory = lights`, `network = grid`,
`scheduler = fsync`, `visibility = phi-2`. The axes the variant does not
record are the defaults of the family. The **crash budget** of the variant is
`f = 0`: the number of robots that may crash is a parameter of the variant and
not of the instance. The **start policy** is `designated` (S5). -/
def axes_grid_fsync_stop_chirality_phi2 : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi2
  planeVisibility := .unlimited
  chirality := .common
  frames := .none
  goal := .terminating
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
  topology := .grid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_fsync_stop_chirality_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, FSYNC,
terminating, chirality, $\\varphi = 2$" of the family `exploration-luminous`:
one value file per assumption its topology reads (the split of the engine by
assumption, `scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_grid_fsync_stop_chirality_phi2 : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.Common.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating.meaning

/-- The **model** of the variant "Grids, FSYNC, terminating, chirality,
$\\varphi = 2$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Nagahama2022Grid] and [Bramas2023Chirality] and their
Lean reading** (hub task 246, ruling of 22 Nov 2026; PDF pages): Nagahama
Table 1 p. 3, §2 pp. 4-6, §4.2.1 p. 9 (Algorithm 1, 2 robots, colours G, W),
§4.2.3 p. 12 (3 robots, 1 colour); Bramas Thm 1 p. 16, Thm 2 p. 18, "all these
bounds hold even if exclusiveness is not required" p. 8.

Source model (p. 4-6): anonymous identical robots, lights the only persistent
memory, "Robots do not know m or n" (p. 4), configurations map nodes to
multisets of colours (p. 5): towers and strong multiplicity FAITHFUL
(`exclusivity := .towers`); view = every node within φ = 2 hops
(`Visibility/Phi2.lean`, range 2) FAITHFUL; common chirality = the four
rotations FAITHFUL; FSYNC = every robot every round FAITHFUL; "A solves P if
there exists an initial configuration C0" (p. 6) = designated start
(`NAGAHAMA_START`, per-robot lights) FAITHFUL; no faults.

Goal (G1): `Survey.ObliviousExploration.TerminatingGoal`
(`Assumptions/Family/Goal/ExplorationLuminous/Terminating.lean` l. 19) =
exploration ∧ eventually constant configuration; with lights only and FSYNC
this is Nagahama's Definition 1 (p. 6; every action changes colour or
position): FAITHFUL in effect.

Memory axis: `memory := .both` is the light-access value;
`Memory/Lights.meaning` has trivial internal state (s = 1): no memory besides
the light.

Grid sides (GR3): `EgoProgram.compute` reads a, b, but the programs of the
proofs ignore them (`GridNagahamaRun.lean` l. 217, `GridNagahamaThree.lean` l.
77: `compute _ _ st v` ): the upper rows are PROVED with uniform programs, so
GR3 is harmless; the lower rows are proved against per-grid programs (stronger
than the source). Instances (GR4): every a, b ≥ 1 is admitted while
§4.2.1/§4.2.3 assume m ≥ 2, n ≥ 3: the upper rows are PROVED on every grid
(stronger than the source); no instance condition is needed (task 375).

Own light (engine finding GR-self, hub task 242): the GridEgo view gives no
separate own colour. Harmless here: Algorithm 1 forms a {G, W} tower only as
its final configuration, where no rule is enabled for either own colour
(`GridNagahama.lean` l. 248-249, `sit_towerG`, `sit_towerW`; `stepA_tower` l.
682); the Lean robot of colour W reads G there and shows G
(`GridNagahamaRun.lean` l. 455 `tower_round`, one light change), after which
the configuration is constant. The §4.2.3 row has one colour, so the own
colour is determined.

Rows: §4.2.1 (2 robots, 2 colours) PROVED (`GridNagahamaRun.lean` l. 543);
§4.2.3 (3 robots, 1 colour) PROVED (`GridNagahamaThree.lean` l. 369); the
source's correctness of §4.2.3 is one informal paragraph ("by representing the
robot of color W in Algorithm 1 with two robots of color G", p. 12), the Lean
proof makes it formal. Bramas Thm 1 (agents ≥ 2) PROVED (`GridOneRobot.lean`
l. 60); Bramas Thm 2 (two robots need two colours) is perpetual in the source
with Nagahama's one-sentence transfer (p. 3); here the terminating version is
PROVED with its own adversary (`GridTwoOneColourRun.lean` l. 437, half-turn
frames on a 20 × 20 grid). Optimality: agents 2 (`GridOneRobot.lean` l. 73),
colours 2 for two robots (`GridTwoOneColourRun.lean` l. 452), both PROVED.

Sanity: S1 (some algorithm meets the goal on an admitted instance) is
machine-checked by the PROVED §4.2.1 row. S2 (not every algorithm does) is
argued, not machine-checked: one robot that stays on the 1 × 2 grid never
visits (0,1); a robot that always moves on 1 × 2 explores but never
terminates. -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Nagahama2022Grid: "each
-- algorithm lists its 'Initial configuration', e.g. Algorithm 1: {(v0,0, {G}),
-- (v0,1, {W})}").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `Assemble.GridEgo.assemble axes_grid_fsync_stop_chirality_phi2 goal_grid_fsync_stop_chirality_phi2 true`
-- of the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_grid_fsync_stop_chirality_phi2 : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_fsync_stop_chirality_phi2 goal_grid_fsync_stop_chirality_phi2 true parts_grid_fsync_stop_chirality_phi2

end MobilityMatters.Survey.ExplorationLuminous.Models
