module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial

@[expose] public section

/-!
# Initial `dispersed`

The agents start on distinct nodes.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--initial--dispersed.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Initial `dispersed`**. -/
def meaning : Meaning where
  ok := fun start => Graphs.Dispersed start

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
