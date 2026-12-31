module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The faults axis of the graph-agent families

The **meaning** of a fault model: the guard of the good count (old form `Faults.<v> = .none`; plain reading `isNone_iff`) and the constraint on a run (the old arm of `ExecOk`; `execOkG` reads it in a chosen view, hub task 362), with the variant's budget and the labels the agents carry (the ids meaning: a weakly Byzantine agent reports its true label).

The value files are `Faults/{None,Crash,WeakByzantine,StrongByzantine}.lean`.  Part of the split of the
graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults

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
  /-- the fault-free guard of the good count (old form `Faults.<v> = .none`) -/
  isNone : Prop
  /-- the constraint on a run, with the budget and the labels the agents carry -/
  execOk : ℕ → ((w : GraphAgentInstance) → Fin w.team → Option ℕ) → ∀ {w : GraphAgentInstance} {p : GraphAgentProgram}, p.agents = w.team →
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) → Prop
  /-- the same constraint with the agents' step read in the view `glob` (hub task 362): every
  `FollowsStep` of `execOk` is the step of `graphAgentSystemG glob` (`e.viewAs glob`); the labels and
  positions are read off the same run.  `Compose.Parts.execOk` uses it for global communication. -/
  execOkG : Bool → ℕ → ((w : GraphAgentInstance) → Fin w.team → Option ℕ) →
    ∀ {w : GraphAgentInstance} {p : GraphAgentProgram}, p.agents = w.team →
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) → Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsNone : Decidable isNone]

attribute [instance] Meaning.decIsNone
end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults
