module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize

@[expose] public section

/-!
# GraphSize `locally-finite`

A locally finite graph.

The survey's assumption: `site/assumptions/a/rendezvous--graph-size--locally-finite.html`, `site/assumptions/a/treasure-hunt--graph-size--locally-finite.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **GraphSize `locally-finite`**. -/
def meaning : Meaning where
  ok := fun w => Problems.LocallyFiniteGraph w.H

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite
