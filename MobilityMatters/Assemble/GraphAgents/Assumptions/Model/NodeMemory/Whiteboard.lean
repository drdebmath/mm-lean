module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory

@[expose] public section

/-!
# NodeMemory `whiteboard`

Every node has a whiteboard.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--node-memory--whiteboard.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **NodeMemory `whiteboard`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Assemble.GraphAgents.NodeMemory.whiteboard = .none)

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard
