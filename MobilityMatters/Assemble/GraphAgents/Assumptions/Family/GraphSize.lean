module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The graph-size axis of the graph-agent families

The **meaning** of the size of the graph: the instances the value allows (the old `graphSizeOk`; every instance of the model is finite, so every value holds of it).

The value files are `GraphSize/{Countable,LocallyFinite,Finite}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize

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
  /-- the instances the value allows -/
  ok : GraphAgentInstance → Prop

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize
