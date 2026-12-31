module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology

@[expose] public section

/-!
# The goal of a graph-agent family

The **meaning** of the goal of a family: whether the family reads its runs on the *live* schedule
(the black hole: the task `bhTask`, the time `bhInstanceTime`), the three family guards in their old
form (`GraphAgentFamily.<f> = .blackHoleSearch`, `.exploration`, `.rendezvous`; read by `ExecOk`, the
team of one explorer, the team of two for rendezvous and the memory until coverage), the goal in a
round (`holdsAt`, the old `GraphAgentGoal.holdsAt`) and the goal on a run (`read`, what the task
reads).  The goal takes the meanings it is read with as arguments: the termination requirement
(exploration, gathering in graphs, dynamic exploration), the knowledge (decontamination) and the
topology (subgraph counting).

One file per family: `Family/<Family>/Goal.lean`.  Part of the split of the graph-agent engine by
assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The **meaning** of the goal of a family. -/
structure Meaning where
  /-- the runs are read on the live schedule (the black hole) -/
  live : Bool
  /-- the guard of the black hole (old form `GraphAgentFamily.<f> = .blackHoleSearch`) -/
  isBlackHole : Prop
  /-- the guard of the lone explorer (old form `GraphAgentFamily.<f> = .exploration`) -/
  isExploration : Prop
  /-- the guard of the two agents of rendezvous (old form `GraphAgentFamily.<f> = .rendezvous`) -/
  isRendezvous : Prop
  /-- the goal in a round -/
  holdsAt : Family.Termination.Meaning → Family.Knowledge.Meaning → Model.Topology.Meaning →
    ∀ {a : GraphAgentAlgorithm} {w : GraphAgentInstance}, GraphAgentExecution a w → ℕ → Prop
  /-- the goal on a run (what the task reads) -/
  read : Family.Termination.Meaning → Family.Knowledge.Meaning → Model.Topology.Meaning →
    ∀ (a : GraphAgentAlgorithm) (w : GraphAgentInstance), GraphAgentExecution a w → Prop
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsBlackHole : Decidable isBlackHole]
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsExploration : Decidable isExploration]
  /-- The guard is decidable (Stage C1, 13 Nov 2026: `decide` on a guard of a composed model). -/
  [decIsRendezvous : Decidable isRendezvous]

attribute [instance] Meaning.decIsBlackHole
attribute [instance] Meaning.decIsExploration
attribute [instance] Meaning.decIsRendezvous
end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
