module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds

@[expose] public section

/-!
# NodeIds `anonymous`

Anonymous nodes: the agents read no node label.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--node-ids--anonymous.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **NodeIds `anonymous`**. -/
def meaning : Meaning where
  ok := fun w => w.labelsVisible = false

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
