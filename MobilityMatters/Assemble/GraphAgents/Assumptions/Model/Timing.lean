module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The timing axis of the graph-agent families

The **meaning** of a timing: the round schedules it allows (the old `Timing.predicate`).

The value files are `Timing/{Sync,Async}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing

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
  /-- the round schedules the timing allows -/
  predicate : ∀ {ι : Type}, RoundSchedule ι → Prop

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing
