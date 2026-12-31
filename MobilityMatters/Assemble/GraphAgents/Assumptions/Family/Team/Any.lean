module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team

@[expose] public section

/-!
# Team `any`

Any team.

The survey's assumption: `site/assumptions/a/collaborative-exploration--team--any.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Team `any`**. -/
def meaning : Meaning where
  ok := fun k _ => 1 ≤ k

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
