module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_oblivious_async_stop` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, oblivious, ASYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = none`,
`goal = terminating`, `memory = oblivious`, `network = ring`,
`scheduler = async`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 0`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `towerFree` (S5). -/
def axes_ring_oblivious_async_stop : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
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
  topology := .ring
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, oblivious, ASYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_ring_oblivious_async_stop : GraphRobotGoal where
  family := .explorationLuminous
  goal := .terminating
  measure := .robotsAndColours

/-- The **meanings of the assumptions** of the variant "Rings, oblivious,
ASYNC, terminating, $\\varphi = 1$" of the family `exploration-luminous`: one
value file per assumption its topology reads (the split of the engine by
assumption, `scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_ring_oblivious_async_stop : Assemble.GraphRobots.Assumptions.Model.Topology.Ring.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  memory := Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious.meaning
  visibility := Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating.meaning

/-- The **model** of the variant "Rings, oblivious, ASYNC, terminating,
$\\varphi = 1$" of the family `exploration-luminous`: the robots explore the
graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `assemble axes_ring_oblivious_async_stop goal_ring_oblivious_async_stop` of
-- the old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_ring_oblivious_async_stop : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.Ring.assemble
    axes_ring_oblivious_async_stop goal_ring_oblivious_async_stop parts_ring_oblivious_async_stop

end MobilityMatters.Survey.ExplorationLuminous.Models
