module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The topology axis of the graph-agent families

The **meaning** of a topology: the shape of the underlying graph (the old `TopologyOk`), whether the value says that the graph is connected (the old `Topology.connected`), and whether the subgraphs counted are butterflies (the family `subgraph-counting-agents` reads it).

The value files are `Topology/{Arbitrary,Ring,Tree,Grid,Complete,Hypercube,Bipartite}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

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
  /-- the shape of the underlying graph of an instance -/
  ok : GraphAgentInstance → Prop
  /-- the value says that the graph is connected -/
  connected : Prop
  /-- the value is `bipartite` -/
  bipartite : Bool
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decConnected : Decidable connected]

attribute [instance] Meaning.decConnected
end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology
