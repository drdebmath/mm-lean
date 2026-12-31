module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start

@[expose] public section

/-!
# Start `simultaneous`

Every agent starts in the first round.

The survey's assumption: `site/assumptions/a/rendezvous--start--simultaneous.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Start `simultaneous`**. -/
def meaning : Meaning where
  isSimultaneous := (MobilityMatters.Assemble.GraphAgents.Start.simultaneous = .simultaneous)

/-- The plain reading of the guard. -/
theorem isSimultaneous_iff : meaning.isSimultaneous ↔ True := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous
