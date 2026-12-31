module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The termination axis of the graph-agent families

The **meaning** of a termination requirement: which of a family's three readings (with return, with stop, perpetual) the value selects (`sel`; read by exploration, gathering in graphs and dynamic exploration), the exploration goal of the shared layer (`Problems.Termination.goal`), and the guard of the memory measured until coverage, in the old form `Termination.<v> = .perpetual`.

The value files are `Termination/{Return,Stop,Perpetual}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination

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
  /-- the reading the value selects: with return, with stop, perpetual -/
  sel : Prop → Prop → Prop → Prop
  /-- the exploration goal on a walk -/
  goal : ∀ {V : Type}, (ℕ → V) → Prop
  /-- the guard of the memory until coverage (old form) -/
  isPerpetual : Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsPerpetual : Decidable isPerpetual]

attribute [instance] Meaning.decIsPerpetual
end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination
