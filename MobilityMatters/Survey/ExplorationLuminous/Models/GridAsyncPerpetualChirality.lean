module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_async_perpetual_chirality` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi
= 1$ (exclusive)" of the family `exploration-luminous`, as the survey records
them: `chirality = common`, `direction = undirected`, `dynamics = static`,
`faults = none`, `goal = perpetual`, `memory = lights`, `network = grid`,
`scheduler = async`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_grid_async_perpetual_chirality : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi1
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
  topology := .grid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, ASYNC, perpetual, chirality, $\\varphi
= 1$ (exclusive)" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_async_perpetual_chirality : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, ASYNC,
perpetual, chirality, $\\varphi = 1$ (exclusive)" of the family
`exploration-luminous`: one value file per assumption its topology reads (the
split of the engine by assumption, `scripts/graphrobot_assumption_files.json`,
13 Nov 2026). -/
def parts_grid_async_perpetual_chirality : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.Common.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual.meaning
  fits := fun k w => k ≤ w.a ∧ k ≤ w.b

/-- The **model** of the variant "Grids, ASYNC, perpetual, chirality,
$\\varphi = 1$ (exclusive)" of the family `exploration-luminous`: the robots
explore the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bramas2026AsyncGrid] and their Lean reading** (hub task
240, ruling of 19 Nov 2026; hub tasks 154 P1 and 764, 9 Dec 2026; PDF pages
and TCS 1082 (2026) 116072 §3.1 p. 7): abstract p. 2, Table 1 p. 3, §2 pp.
3-6, Thm 2 p. 8.

Visibility 1 (`visibility := .phi1`), common chirality, lights, designated
start.

Scheduler (GR-async, settled in hub task #764): `scheduler = async` admits
exactly the fair round (SSYNC) runs (`Assumptions/Family/Scheduler/Async.lean`
l. 19, 27), with no stale views and no pending moves. In the journal proof of
[Bramas2026AsyncGrid] Thm 2 (TCS 1082 (2026) 116072, §3.1 p. 7, Lemmas 1-2 and
Thm 2), the adversary cycles through the robots in round-robin order, each
completing Look, Compute and Move before the next looks (one fair SSYNC round
per singleton activation). Lemma 2 also uses a singleton activation for
collision, and rotational symmetry at the last isolated robot is unaffected by
supplying fixed grid sides. Thus the Thm 2 counter-execution is a fair SSYNC
execution and transfers directly under the present scheduler.

Towers (GR-excl, #121, #154): the environment keeps `exclusivity := .towers`
(no run filter), and node exclusion is now a conjunct of the goal
(`Goal/ExplorationLuminous/ExclusivePerpetual.lean`:
`Perpetual.meaning.run f e ∧ runExclusive e` ), so a tower is a failure of the
goal rather than a filtered-out run. This matches [Bramas2026AsyncGrid] pp.
2-3 ("they can neither occupy the same node simultaneously"; an algorithm with
a tower "is considered as not well-defined"; §2 explicitly drops edge-swap
restrictions for lower bounds). Edge exclusivity (no swaps) is not modelled.

Grid sides (GR3): the program's compute reads the sides a, b
(GridEgo/Base.lean l. 186), while in the source "robots cannot access" grid
coordinates (§2 p. 3). An upper row proved with a program that reads a, b (the
per-grid certificates of hub task 442: `GridAsyncPhi2/Certificate.lean`
`stitch`, `compute := fun a b _ v => … rule a b …` ) is proved for per-grid
programs, which is weaker than the source's uniform algorithms; a source
impossibility transfers only if its adversary defeats a per-grid program. The
designated start Init(G) may read a, b (pp. 4-5), as `initPos` does. Removing
a, b from compute is held as a separate decision (hub task 375, contract
review of 25 Nov 2026).

Instances (GR4, hub task 375): the sources quantify over grids with at least n
lines and n columns for n robots (§2 p. 3, p. 6); the model asks the same
(`fits := fun k w => k ≤ w.a ∧ k ≤ w.b` in the parts,
`admits = fits ∧ start.ok`, `GridEgo.lean` ), so the thin grids the source
excludes are not admitted.

Faithful readings: self-inconsistent frames per robot and activation (p. 4);
common chirality = the four rotations (GFrame.Oriented, GridEgo/Base.lean l.
49); lights are the only memory (Memory/Lights.lean l. 21); the goal is every
node occupied infinitely often without towers
(`Goal/ExplorationLuminous/ExclusivePerpetual.lean`; PGE, p. 6).

Rows (#764 2b): R1
(`obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0`), R2
(`obligation_optimal_agents_grid_async_perpetual_chirality`) and R3
(`obligation_optimal_colours_grid_async_perpetual_chirality`) state
[Bramas2026AsyncGrid] Thm 2 (impossibility for any finite team and palette of
node-exclusive robots under the present fair SSYNC scheduler; STATED ONLY,
Lean proof pending in #764). The separate towers-allowed open question is
withdrawn via `OPEN_NOT_STATED` (NOT STATED on this node-exclusive model). -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Bramas2026AsyncGrid:
-- "Configurations in a locally-defined set of initial configurations are defined
-- by colors and relative positions of the robots only.").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ), with the variant's exclusive goal (hub task #154 P1;
-- `Assemble/GraphRobots/SplitCheckVariants.lean` ).
noncomputable def model_grid_async_perpetual_chirality : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_async_perpetual_chirality goal_grid_async_perpetual_chirality true parts_grid_async_perpetual_chirality

end MobilityMatters.Survey.ExplorationLuminous.Models
