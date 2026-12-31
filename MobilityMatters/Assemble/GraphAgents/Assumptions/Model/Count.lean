module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The count axis of the graph-agent families

The **meaning** of the number of agents: the teams the value allows on a graph (the old `CountOk`).

The value files are `Count/{Any,KLeN}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count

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
  /-- the teams of `k` agents on `n` nodes the value allows -/
  ok : ℕ → ℕ → Prop

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count
