module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the parts of the reveal chain (hub task 4834)

`parts_reveal` is a copy of the generated `CollaborativeExploration.Models.parts_tree_n_agents`
(equal to it by `rfl`, `TreeNAgentsParentTree.parts_tree_n_agents_eq`).  It carries the family goal of
collaborative exploration, so it lives here, above the technique layer: the reveal chain in
`Techniques/ParentTreeAdversary/` runs from `revealInitialConf`, which is `parts_reveal.initialConf` by
`rfl` (`parts_reveal_initialConf`).  Moved verbatim (same name and namespace) from
`Techniques/ParentTreeAdversary/ParentTree.lean`.

| source | Lean name | status |
|---|---|---|
| generated parts of `tree_n_agents` (copy) | `parts_reveal` | DEFINED |
| the reveal chain's initial configuration is the parts' | `parts_reveal_initialConf` | PROVED (`rfl`) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

open MobilityMatters.Assemble.GraphAgents

/-- The parts of the engine model the reveal chain runs in: a copy of the generated
`CollaborativeExploration.Models.parts_tree_n_agents` (the family's model of `tree_n_agents`), so that
the chain needs no generated file.  The two are equal by `rfl`
(`TreeNAgentsParentTree.parts_tree_n_agents_eq`, in the family). -/
noncomputable def parts_reveal : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The initial configuration of `parts_reveal` is the reveal chain's `revealInitialConf`. -/
theorem parts_reveal_initialConf : parts_reveal.initialConf = revealInitialConf := rfl

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
