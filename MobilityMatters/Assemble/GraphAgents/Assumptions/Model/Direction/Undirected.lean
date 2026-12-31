module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction

@[expose] public section

/-!
# Direction `undirected`

Undirected edges.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--direction--undirected.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Direction `undirected`**. -/
def meaning : Meaning where
  isUndirected := (MobilityMatters.Assemble.GraphAgents.Direction.undirected = .undirected)

/-- The plain reading of the guard. -/
theorem isUndirected_iff : meaning.isUndirected ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
