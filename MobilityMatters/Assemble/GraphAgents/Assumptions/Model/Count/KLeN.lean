module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count

@[expose] public section

/-!
# Count `k-le-n`

At most as many agents as nodes.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--count--k-le-n.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Count `k-le-n`**. -/
def meaning : Meaning where
  ok := fun k n => Graphs.AtMostNodes k n

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
