module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The node-memory axis of the graph-agent families

The **meaning** of the memory of the nodes: the guard of the empty whiteboards, in the old form `NodeMemory.<v> = .none` (plain reading `isNone_iff`).

The value files are `NodeMemory/{None,Whiteboard}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory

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
  /-- the guard of the empty whiteboards (old form) -/
  isNone : Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsNone : Decidable isNone]

attribute [instance] Meaning.decIsNone
end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory
