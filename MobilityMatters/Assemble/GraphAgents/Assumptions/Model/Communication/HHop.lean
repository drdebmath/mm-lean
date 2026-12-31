module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `h-hop`

`h`-hop communication: the main graph-agent engine reads it as local.
The directed engine reads `hHop := true` as 1-hop visibility on outgoing ports.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--communication--h-hop.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine
(`Assemble/GraphAgents.lean`) reads only the silent guard, which equals this meaning's `isNone`
(`communicationOf_isNone`, `Assemble/GraphAgents/SplitCheck.lean`); the `hHop` field is read only by
the directed engine, whose agreement with `DirectedAgents.assemble` is the per-variant equality.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Communication `h-hop`**. -/
def meaning : Meaning where
  hHop := true
  isNone := (MobilityMatters.Assemble.GraphAgents.Communication.hHop = .none)

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop
