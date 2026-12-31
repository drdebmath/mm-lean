module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Exclusive
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_exclusive_perpetual` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, exclusive perpetual" of the
family `oblivious-exploration`, as the survey records them:
`algorithm = deterministic`, `direction = undirected`, `dynamics = static`,
`goal = exclusive-perpetual`, `scheduler = async`, `topology = ring`. The axes
the variant does not record are the defaults of the family. The **crash
budget** of the variant is `f = 0`: the number of robots that may crash is a
parameter of the variant and not of the instance. The **start policy** is
`towerFree` (S5). -/
def axes_ring_exclusive_perpetual : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .exclusivePerpetual
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .exclusive
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, ASYNC, exclusive perpetual" of the
family `oblivious-exploration`: the oblivious robots explore the graph, and
either stop for good or keep exploring it for ever ([Flocchini2013Ring]). -/
def goal_ring_exclusive_perpetual : GraphRobotGoal where
  family := .obliviousExploration
  goal := .exclusivePerpetual
  measure := .robotsAndMoves

/-- The **meanings of the assumptions** of the variant "Rings, ASYNC,
exclusive perpetual" of the family `oblivious-exploration`: one value file per
assumption its topology reads (the split of the engine by assumption,
`scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_ring_exclusive_perpetual : Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Exclusive.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree.meaning
  multiplicity := Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual.meaning

/-- The **model** of the variant "Rings, ASYNC, exclusive perpetual" of the
family `oblivious-exploration`: the oblivious robots explore the graph, and
either stop for good or keep exploring it for ever ([Flocchini2013Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
-/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model
-- `assemble axes_ring_exclusive_perpetual goal_ring_exclusive_perpetual` of the
-- old engine (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_ring_exclusive_perpetual : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.assemble
    axes_ring_exclusive_perpetual goal_ring_exclusive_perpetual parts_ring_exclusive_perpetual

end MobilityMatters.Survey.ObliviousExploration.Models
