module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination

@[expose] public section

/-!
# Termination `perpetual`

Perpetual exploration.

The survey's assumption: `site/assumptions/a/exploration--termination--perpetual.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Termination `perpetual`**. -/
def meaning : Meaning where
  sel := fun _ _ c => c
  goal := fun w => ExplorePerpetual w
  isPerpetual := (Problems.Termination.perpetual = .perpetual)

/-- The plain reading of the guard. -/
theorem isPerpetual_iff : meaning.isPerpetual ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual
