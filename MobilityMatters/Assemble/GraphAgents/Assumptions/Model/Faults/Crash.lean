module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `crash`

Crash faults: at most the budget of agents crash, never a good one.

The survey's assumption: `site/assumptions/a/mobile-agents-on-graphs--faults--crash.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Faults `crash`**. -/
def meaning : Meaning where
  isNone := (MobilityMatters.Common.Faults.crash = .none)
  execOk := fun c _ {w} {p} _ e => ∃ d : MobilityMatters.Common.CrashData e,
        MobilityMatters.Common.AtMostFaulty c d.crashed ∧
          (∀ i ∈ d.crashed, i ∉ goodTeamOf (p := p) (w := w))
  execOkG := fun b c _ {w} {p} _ e => ∃ d : MobilityMatters.Common.CrashData (e.viewAs b),
        MobilityMatters.Common.AtMostFaulty c d.crashed ∧
          (∀ i ∈ d.crashed, i ∉ goodTeamOf (p := p) (w := w))

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := by
  simp [meaning]

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash
