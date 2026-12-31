module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The initial axis of the graph-agent families

The **meaning** of an initial configuration: the starts the instance may have (the old `InitialOk`).

The value files are `Initial/{Arbitrary,Rooted,Dispersed}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the starts the value allows -/
  ok : ∀ {k : ℕ} {V : Type}, (Fin k → V) → Prop

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial
