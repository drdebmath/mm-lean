module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `global`

Global communication ([Kshemkalyani2022GlobalJ] §2 p.4): every agent reads the memory of every
other agent, wherever it is.  `glob := true`: the static engine's runs follow the step of the
global view (`graphAgentSystemG true`, `Compose.Parts.execOk`, `Parts.usedRegs`), whose `others`
holds every other agent (`graphAgentSystemG_look_others_global`; hub task 362).  The dynamic engine
`composeDyn` is not routed (no global variant uses it); `composeCap` carries its own `global`
capability.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--communication--global.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Communication `global`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Assemble.GraphAgents.Communication.global = .none)
  glob := true

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
