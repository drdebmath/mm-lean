module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The team axis of the graph-agent families

The **meaning** of the size of the team: the teams the value allows on a graph (the old `TeamOk`).

The value files are `Team/{Any,KEqN,Large}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team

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

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team
