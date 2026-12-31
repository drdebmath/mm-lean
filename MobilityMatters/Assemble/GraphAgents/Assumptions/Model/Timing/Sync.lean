module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing

@[expose] public section

/-!
# Timing `sync`

Synchronous rounds: every agent acts in every round (`IsFSync`).

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--timing--sync.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Timing `sync`**. -/
def meaning : Meaning where
  predicate := fun σ => IsFSync σ

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
