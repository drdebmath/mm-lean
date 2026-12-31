module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `grid` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-! ### The classes of the sources' results (`SOURCE_CLASSES` of `scripts/generate_models.py`)

[Devismes2012Grid] (abstract p.1, §4 p.9): three oblivious robots explore every grid of at
least three nodes except the (2,2)-grid (four needed, Theorem 2) and the (3,3)-grid (five
needed, Theorems 3-4); hub task 296. -/

/-- **The class of the three-robot rows of `grid`**: every grid but the (2,2)- and (3,3)-grids. -/
def threeRobotGrid_grid (w : MobilityMatters.Assemble.GraphRobots.GridRobotInstance) : Prop :=
  ¬ (w.a = 2 ∧ w.b = 2) ∧ ¬ (w.a = 3 ∧ w.b = 3)

/-- The **axes** of the variant "Grids, ASYNC, terminating" of the family
`oblivious-exploration`, as the survey records them:
`algorithm = deterministic`, `direction = undirected`, `dynamics = static`,
`goal = terminating`, `scheduler = async`, `topology = grid`. The axes the
variant does not record are the defaults of the family. The **crash budget**
of the variant is `f = 0`: the number of robots that may crash is a parameter
of the variant and not of the instance. The **start policy** is `towerFree`
(S5). -/
def axes_grid : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .terminating
  topology := .grid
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
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The **goal** of the variant "Grids, ASYNC, terminating" of the family
`oblivious-exploration`: the oblivious robots visit every node of the grid and
then stop for good: from some round on the configuration never changes
(`TerminatingGoal`; [Devismes2012Grid] §1 p.1 and §2 p.5). -/
def goal_grid : GraphRobotGoal where
  family := .obliviousExploration
  goal := .terminating
  measure := .robotsAndMoves

/-- The **meanings of the assumptions** of the variant "Grids, ASYNC,
terminating" of the family `oblivious-exploration`: one value file per
assumption its topology reads (the split of the engine by assumption,
`scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_grid : Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating.meaning

/-- The **model** of the variant "Grids, ASYNC, terminating" of the family
`oblivious-exploration`: the oblivious robots visit every node of the grid and
then stop for good: from some round on the configuration never changes
(`TerminatingGoal`; [Devismes2012Grid] §1 p.1 and §2 p.5).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Devismes2012Grid] and their Lean reading** (hub task
296, ruling of 19 Nov 2026): §2 pp.3-5, §3 pp.5-9, §4 p.9.

Graph: an (i,j)-grid, i, j ≥ 1, anonymous and unoriented (§2 p.3):
`GridRobotInstance` with `a, b ≥ 1`, `chirality := .none`. Robots: anonymous,
uniform, oblivious (§2 p.3): `memory := .none` (one colour, one state). The
programs read the grid sides (engine finding GR3; the view is typed by
`Fin a × Fin b`, Grid/Base.lean l. 76); every impossibility used fixes one
grid, so it defeats a per-grid program; the upper rows proved with
`GridFull.chainRule a b` are proved for per-grid programs, which is weaker
than the source's uniform robots (hub task 375, contract review).

View: the whole grid with multiplicities (§2 p.4): the whole view of range
`a + b` in a frame the adversary chooses among the grid symmetries. The
paper's algorithms use weak and its lower bounds strong multiplicity detection
(p.4); the model's strong detection reads both directions.

Scheduler: algorithms in CORDA, lower bounds in ATOM with sequential or
synchronous executions (pp.4-8); `scheduler := .async` is fair SSYNC (engine
finding GR-async), so both transfer. Start: towerless, chosen by the adversary
(§2 p.5): `start := .towerFree`; `k > n` has no admitted start ("not defined
for k > n", p.5). Exclusivity towers, no faults.

Goal: every node visited and every robot idle forever (p.1, p.5):
`TerminatingGoal` (`Survey/ObliviousExploration/Goal.lean`). Time: not
measured by the paper. Instance class of the upper rows: three robots fail on
the (2,2)- and (3,3)-grids (Thms 2-3), so the result and agent-optimality rows
take the class `threeRobotGrid_grid` (every grid but those two) as the
parameter `instances`. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model `Assemble.ObliviousGridFull.assemble axes_grid goal_grid`
-- of the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_grid : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.assemble
    axes_grid goal_grid parts_grid

end MobilityMatters.Survey.ObliviousExploration.Models
