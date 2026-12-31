module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds

@[expose] public section

/-!
# NodeIds `labelled`

Labelled nodes: an agent reads the label of its node.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--node-ids--labelled.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **NodeIds `labelled`**. -/
def meaning : Meaning where
  ok := fun w => w.labelsVisible = true

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
