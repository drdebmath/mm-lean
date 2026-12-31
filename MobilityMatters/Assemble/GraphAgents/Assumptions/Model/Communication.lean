module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The communication axis of the graph-agent families

The meaning has three fields: `isNone` guards silent programs in the main engine,
`hHop` selects 1-hop visibility on outgoing ports in the directed engine, and `glob` selects the
view of the static engine (hub task 362, GA-global): `true` only for `global`, whose runs follow the
step of the global view (`graphAgentSystemG true`: every agent reads the memory of every other
agent, wherever it is, [Kshemkalyani2022GlobalJ] §2 p.4); `none`, `local` and `h-hop` keep the
co-located view of `graphAgentSystem`.  `Compose.Parts.execOk` and `Parts.usedRegs` read `glob`.
Local, h-hop and global have the same silent guard in the main engine.
The per-assumption value files are maintained by hand; the historical scratch writer
is not authoritative and does not reproduce the hHop field or Dynamics readings.

The value files are `Communication/{None,Local,HHop,Global}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication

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
  /-- the guard of the silent model (old form `Communication.<v> = .none`) -/
  isNone : Prop
  /-- The directed engine exposes the neighbours on outgoing ports exactly for h-hop. -/
  hHop : Bool := false
  /-- The static engine's runs follow the step of the global view (hub task 362): `true` only for
  `global`. -/
  glob : Bool := false
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsNone : Decidable isNone]

attribute [instance] Meaning.decIsNone
end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication
