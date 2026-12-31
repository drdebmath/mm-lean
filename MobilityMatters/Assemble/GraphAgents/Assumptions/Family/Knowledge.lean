module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The knowledge axis of the graph-agent families

The **meaning** of the knowledge of the agents: the bits of the control (a bound-`n` program is scored by its own bits, the others by the memory contents they take on the instance; the old `instanceBits`) and the guard of the monotone decontamination, in the old form `Knowledge.<v> = .unknown`.

The value files are `Knowledge/{None,BoundN,Map,Sod,NDelta,Unknown,Known}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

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
  /-- the bits of the control, from the program's bits and the number of memory contents used -/
  control : ℕ → ℕ → ℕ
  /-- the guard of the monotone decontamination (old form) -/
  isUnknown : Prop
  /-- the agents are told a bound on the size: the algorithm is a family `N ↦ A_N` (`assembleT`) -/
  knowsBound : Bool
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsUnknown : Decidable isUnknown]

attribute [instance] Meaning.decIsUnknown
end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge
