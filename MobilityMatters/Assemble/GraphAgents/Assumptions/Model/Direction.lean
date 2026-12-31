module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The direction axis of the graph-agent families

The **meaning** of the direction of the edges: the guard of the undirected graphs, in the old form `Direction.<v> = .undirected` (plain reading `isUndirected_iff`).

The value files are `Direction/{Directed,Undirected}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction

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
  /-- the guard of the undirected graphs (old form) -/
  isUndirected : Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsUndirected : Decidable isUndirected]

attribute [instance] Meaning.decIsUndirected
end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction
