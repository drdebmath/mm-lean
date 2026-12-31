module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The node-ids axis of the graph-agent families

The **meaning** of the identifiers of the nodes: whether an agent reads the label of its node (the old `NodeIdsOk`).

The value files are `NodeIds/{Anonymous,Labelled}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the instances the value allows -/
  ok : GraphAgentInstance → Prop

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds
