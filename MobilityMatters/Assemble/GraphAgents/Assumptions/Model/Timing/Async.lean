module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing

@[expose] public section

/-!
# Timing `async`

Asynchronous: the round schedule is fair (every agent acts in infinitely many rounds).

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--timing--async.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Timing `async`**. -/
def meaning : Meaning where
  predicate := fun σ => σ.Fair

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
