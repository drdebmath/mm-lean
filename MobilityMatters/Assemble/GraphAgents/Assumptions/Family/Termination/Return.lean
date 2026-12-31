module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination

@[expose] public section

/-!
# Termination `return`

Exploration with return to the start.

The survey's assumption: `site/assumptions/a/exploration--termination--return.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Termination `return`**. -/
def meaning : Meaning where
  sel := fun a _ _ => a
  goal := fun w => ExploreReturn w
  isPerpetual := (Problems.Termination.return_ = .perpetual)

/-- The plain reading of the guard. -/
theorem isPerpetual_iff : meaning.isPerpetual ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
