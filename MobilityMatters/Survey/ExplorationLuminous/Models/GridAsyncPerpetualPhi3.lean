module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi3
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid_async_perpetual_phi3` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Grids, ASYNC, perpetual, no chirality,
$\\varphi = 3$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = perpetual`, `memory = lights`, `network = grid`, `scheduler = async`,
`visibility = phi-3`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_grid_async_perpetual_phi3 : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi3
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

/-- The **goal** of the variant "Grids, ASYNC, perpetual, no chirality,
$\\varphi = 3$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_grid_async_perpetual_phi3 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Grids, ASYNC,
perpetual, no chirality, $\\varphi = 3$" of the family `exploration-luminous`:
one value file per assumption its topology reads (the split of the engine by
assumption, `scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_grid_async_perpetual_phi3 : Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Lights.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi3.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.Designated.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning
  fits := fun k w => k ≤ w.a ∧ k ≤ w.b

/-- The **model** of the variant "Grids, ASYNC, perpetual, no chirality,
$\\varphi = 3$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bramas2026AsyncGrid] and [Rauch2021Chirality] and their
Lean reading** (hub task 241, ruling of 22 Nov 2026; PDF pages):
[Bramas2026AsyncGrid] Table 1 p. 3, §2 pp. 3-6, §4.3 and Thm 6 pp. 13-14
(algorithm A3); [Rauch2021Chirality] contribution p. 97, Thm 1 p. 103.

Visibility 3 (`visibility := .phi3`, Manhattan), no chirality (the eight
symmetries of the square, self-inconsistent), lights (one colour = oblivious),
designated start (A3 starts from a snake-shaped configuration, p. 13),
transparent.

Scheduler (GR-async): `scheduler = async` admits exactly the fair round
(SSYNC) runs: with no faults every robot follows the round step and one
adversary choice per round serves Look and Move
(`Assumptions/Family/Scheduler/Async.lean` l. 19, 27). No stale views, no
pending moves. [Bramas2026AsyncGrid] §2 p. 5 is true ASYNC (instantaneous Look
and Move, atomic Compute, stale views). An engine-proved upper row certifies
fair SSYNC only; a source ASYNC impossibility transfers only if its adversary
uses atomic executions (Thms 2-3 of [Bramas2026AsyncGrid] are ASYNC-specific
and their proofs are not in the PDF, p. 8: declared deviation, transfer
unverified).

Towers (GR-excl, #121): the model allows towers (`exclusivity := .towers`);
the sources are exclusive ("they can neither occupy the same node
simultaneously", [Bramas2026AsyncGrid] p. 2; an algorithm with a tower "is
considered as not well-defined", p. 3). Switching to `exclusive` waits for
task 154, because `exclusive` is today a filter on runs (GridEgo.lean l.
79-90), under which a designated start with a tower has no admitted run and
solves vacuously. Edge exclusivity (no swaps) is not modelled.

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
node occupied infinitely often (Goal/ExplorationLuminous/Perpetual.lean l.
19-21; PGE, p. 6).

Rows: A3 (3 oblivious robots, Thm 6) is FAITHFUL in statement; STATED ONLY;
since hub task 375 the model asks at least n lines and n columns (GR4), so the
thin-grid obstruction (for visibility 2 no three-oblivious program explores
the 1 × 149 line, tasks 604/613) no longer bears on it. The agents lower bound
3: STATED ONLY, the sources state it for every finite visibility and prove it
for visibility 1 only (Thm 1, p. 103). The FSYNC two-robot open question is
NOT STATED (OPEN_NOT_STATED, hub task 241).

Sanity (hub task 241; argued, not machine-checked): one robot that stays
solves the 1 × 1 grid (its only node is occupied at every time; the designated
start admits it); one robot that stays fails on the 1 × 2 grid (node (0, 1) is
never occupied; a fair run exists, `AsyncRun.of_fair` ), so not every
algorithm solves. -/
-- The egocentric grid (`Assemble/GridEgo.lean`, defect queue item 33): the view
-- in local names through a frame of the square chosen by the adversary. The
-- designated start gives each robot its initial light (Bramas2026AsyncGrid:
-- "Configurations in a locally-defined set of initial configurations are defined
-- by colors and relative positions of the robots only.").
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `Assemble.GridEgo.assemble axes_grid_async_perpetual_phi3 goal_grid_async_perpetual_phi3 true`
-- of the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_grid_async_perpetual_phi3 : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.assemble
    axes_grid_async_perpetual_phi3 goal_grid_async_perpetual_phi3 true parts_grid_async_perpetual_phi3

end MobilityMatters.Survey.ExplorationLuminous.Models
