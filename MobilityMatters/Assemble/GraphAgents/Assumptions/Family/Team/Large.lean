module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team

@[expose] public section

/-!
# Team `large`

At least as many agents as nodes.

The survey's assumption: `site/assumptions/a/collaborative-exploration--team--large.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Large

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Team `large`**. -/
def meaning : Meaning where
  ok := fun k n => n ≤ k

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Large
