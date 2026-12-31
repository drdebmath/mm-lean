module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

@[expose] public section

/-!
# Topology `tree`

A tree.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--topology--tree.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Topology `tree`**. -/
def meaning : Meaning where
  ok := fun w => letI := w.hAdj; Graphs.IsTreeTopology w.H
  connected := True
  bipartite := false

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
