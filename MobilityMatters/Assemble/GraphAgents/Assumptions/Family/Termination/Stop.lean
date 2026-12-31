module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination

@[expose] public section

/-!
# Termination `stop`

Exploration with stop.

The survey's assumption: `site/assumptions/a/exploration--termination--stop.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Termination `stop`**. -/
def meaning : Meaning where
  sel := fun _ b _ => b
  goal := fun w => ExploreStop w
  isPerpetual := (Problems.Termination.stop = .perpetual)

/-- The plain reading of the guard. -/
theorem isPerpetual_iff : meaning.isPerpetual ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
