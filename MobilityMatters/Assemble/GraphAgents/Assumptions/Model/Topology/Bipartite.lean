module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

@[expose] public section

/-!
# Topology `bipartite`

A connected bipartite graph.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--topology--bipartite.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Bipartite

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Topology `bipartite`**. -/
def meaning : Meaning where
  ok := fun w => letI := w.hAdj; Graphs.IsBipartiteTopology w.H ∧ w.H.Connected
  connected := False
  bipartite := true

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Bipartite
