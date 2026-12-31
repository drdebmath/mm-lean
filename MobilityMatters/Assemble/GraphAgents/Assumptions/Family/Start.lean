module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The start axis of the graph-agent families

The **meaning** of the start of the agents: the guard of the simultaneous start, in the old form `Start.<v> = .simultaneous` (plain reading `isSimultaneous_iff`).

The value files are `Start/{Delay,Simultaneous}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start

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
  /-- the guard of the simultaneous start (old form) -/
  isSimultaneous : Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsSimultaneous : Decidable isSimultaneous]

attribute [instance] Meaning.decIsSimultaneous
end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start
