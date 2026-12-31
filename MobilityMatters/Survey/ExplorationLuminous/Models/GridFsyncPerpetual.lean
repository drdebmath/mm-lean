module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_fsync_perpetual` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, FSYNC, perpetual, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = grid`, `scheduler = fsync`.
The axes the variant does not record are the defaults of the family. The
**crash budget** of the variant is `f = 0`: the number of robots that may
crash is a parameter of the variant and not of the instance. The **start
policy** is `designated` (S5). -/
def axes_grid_fsync_perpetual : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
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
  topology := .grid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, FSYNC, perpetual, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_fsync_perpetual : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, FSYNC,
perpetual, no chirality, $\\varphi = 1$" of the family `exploration-luminous`:
one value file per assumption its topology reads (the split of the engine by
assumption, `scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_grid_fsync_perpetual : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual.meaning
  fits := fun k w => k ≤ w.a ∧ k ≤ w.b

/-- The **model** of the variant "Grids, FSYNC, perpetual, no chirality,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Rauch2021Chirality] and their Lean reading** (hub task
243, ruling of 22 Nov 2026; hub task 154 P1/P3, 9 Dec 2026; PDF pages): Table
1 p. 3, §2 pp. 3-6, Vone33 and Thm 2 p. 13.

Faithful readings: FSYNC rounds (p. 3); no common North, no chirality
(abstract; the eight symmetries); self-inconsistent frames per robot and round
(p. 5); lights the only memory, T : Views → {Idle, Up, Left, Down, Right} × Cl
(p. 5); visibility 1, transparent (with φ = 1 nothing can be hidden); goal
every node occupied infinitely often without towers
(`Goal/ExplorationLuminous/ExclusivePerpetual.lean`; PFGE p. 5). Init is
locally defined in the source (every translate of LLF aligned, p. 6, p. 10),
stronger than the designated start: the upper row asks less (FAITHFUL in
direction).

Towers (GR-excl, #121, #154): the environment keeps `exclusivity := .towers`
(no run filter), and node exclusion is now a conjunct of the goal
(`Goal/ExplorationLuminous/ExclusivePerpetual.lean`:
`Perpetual.meaning.run f e ∧ runExclusive e` ), so a tower is a failure of the
goal rather than a filtered-out run. This matches [Rauch2021Chirality] p. 3
("We forbid any two robots to occupy the same node simultaneously"; edge
exclusivity is required of algorithms, not of impossibility results, p. 4, and
is not modelled). The Vone33 upper row
(`Survey.ExplorationLuminous.GridRauch.Rauch2021Chirality_grid_fsync_perpetual_0`),
the Theorem 1 lower bound
(`Survey.ExplorationLuminous.GridRauchLower.lb_Rauch2021Chirality_grid_fsync_perpetual_0`)
and the agents optimality
(`Survey.ExplorationLuminous.GridRauchLower.optimal_agents_grid_fsync_perpetual`)
are PROVED over this model.

Grid sides (GR3): compute reads a, b (GridEgo/Base.lean l. 186) while "robots
cannot access" coordinates (p. 3); since hub task #1513, `GridRauch.alg` runs
uniform `voneRules` on every grid without reading a, b. Instances (GR4, hub
task 375, #154 Q1): the model asks at least k lines and k columns for k robots
(p. 99; `fits := fun k w => k ≤ w.a ∧ k ≤ w.b`, identical to `3 ≤ a ∧ 3 ≤ b`
for three robots).

Thm 2 has a simulation-tool sketch for n, m ∈ {3, 4} and an informal induction
(p. 13).

Memory axis: `memory := .both` in the axes is the light-access value (the
robot reads and sets its light); the parts read `Memory/Lights.meaning`, whose
internal state is trivial (s = 1), so the robots have no memory besides the
light.

Sanity (argued, not machine-checked): on the 1 × 1 grid one robot that stays
occupies the only node at every t; on the 1 × 2 grid it never occupies (0,1).

Optimality: agents 3 = Vone33 with Thm 1 (PROVED, FAITHFUL modulo
GR3/locally-defined start); no colour lower bound for three robots (no
declaration). -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Rauch2021Chirality:
-- "Configurations in a locally-defined set of initial configurations are defined
-- by one and the same pattern which fixes the colors and relative positions of
-- the robots.").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ), with the variant's exclusive goal (hub task #154 P1;
-- `Assemble/GraphRobots/SplitCheckVariants.lean` ).
noncomputable def model_grid_fsync_perpetual : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_fsync_perpetual goal_grid_fsync_perpetual true parts_grid_fsync_perpetual

end MobilityMatters.Survey.ExplorationLuminous.Models
