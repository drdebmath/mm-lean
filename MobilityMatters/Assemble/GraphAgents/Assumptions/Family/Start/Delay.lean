module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start

@[expose] public section

/-!
# Start `delay`

The adversary wakes the agents at times of its choice.

The survey's assumption: `site/assumptions/a/rendezvous--start--delay.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Start `delay`**. -/
def meaning : Meaning where
  isSimultaneous := (MobilityMatters.Assemble.GraphAgents.Start.delay = .simultaneous)

/-- The plain reading of the guard. -/
theorem isSimultaneous_iff : meaning.isSimultaneous ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
