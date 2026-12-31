module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial

@[expose] public section

/-!
# Initial `arbitrary`

Any start (the adversary's).

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--initial--arbitrary.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Initial `arbitrary`**. -/
def meaning : Meaning where
  ok := fun start => Graphs.ArbitraryStart start

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
