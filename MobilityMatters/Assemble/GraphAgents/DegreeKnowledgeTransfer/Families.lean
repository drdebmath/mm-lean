module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Start
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): Families

Piece of hub task #2985 (side conditions of item 3).  See the parent file
`DegreeKnowledgeTransfer.lean`.  No paper statement is formalised here: these are the side
conditions `FaultFree`, `GoalObservational` and the instance guards for the exploration and
gathering-graphs meanings.

| Item | Lean name | Status |
|---|---|---|
| faults `none` admits exactly the fault-free runs | `faultFree_of_none` | PROVED |
| faults `strong-byzantine` at budget 0 likewise | `faultFree_of_strongByzantine_zero` | PROVED |
| the exploration goal is observational | `goalObservational_exploration` | PROVED |
| the gathering-graphs goal is observational | `goalObservational_gatheringGraphs` | PROVED |
| arbitrary topology, countable size, anonymous nodes kept by `shrink` | `instanceGuards_shrink_iff_of_arbitrary` | PROVED |

Standard axioms only.
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## The side conditions for the exploration and gathering-graphs meanings -/

/-- The faults meaning `none` admits exactly the fault-free runs. -/
theorem faultFree_of_none (X : Parts) (axes : GraphAgentAxes)
    (hfa : X.faults = Assumptions.Model.Faults.None.meaning) : FaultFree X axes := by
  intro v p h e
  rw [hfa]
  exact Iff.rfl

/-- The faults meaning `strong-byzantine` at the budget `0` admits exactly the fault-free runs. -/
theorem faultFree_of_strongByzantine_zero (X : Parts) (axes : GraphAgentAxes)
    (hfa : X.faults = Assumptions.Model.Faults.StrongByzantine.meaning) (hc : axes.crashes = 0) :
    FaultFree X axes := by
  intro v p h e
  rw [hfa, hc]
  constructor
  · rintro ⟨F, hF, hfol, -, -⟩
    have hF0 : F = ∅ := (Set.ncard_eq_zero hF.1).1 (Nat.le_zero.1 hF.2)
    intro t i
    exact hfol t i (by rw [hF0]; exact Set.notMem_empty i)
  · intro hfol
    exact Assumptions.Model.Faults.StrongByzantine.execOk_of_follows 0 X.ids.visible h e hfol

/-- The exploration goal is observational (for every termination, knowledge and topology). -/
theorem goalObservational_exploration (X : Parts) (w : GraphAgentInstance)
    (hgoal : X.goal = Assumptions.Family.Exploration.Goal.meaning) : GoalObservational X w := by
  refine ⟨fun a o _ _ _ =>
      X.termination.goal (fun t =>
        (o t ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents⟩).1),
    fun a o _ _ _ t =>
      let walk : ℕ → Fin w.n := fun s =>
        (o s ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents⟩).1
      X.termination.sel (Problems.CoversBy walk t ∧ Problems.HaltsAt walk t ∧ walk t = walk 0)
        (Problems.CoversBy walk t ∧ Problems.HaltsAt walk t) (Problems.CoversBy walk t),
    ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [Parts.read, Parts.holdsAt, hgoal] <;> exact Iff.rfl

/-- The gathering-graphs goal is observational (for every termination, knowledge and topology). -/
theorem goalObservational_gatheringGraphs (X : Parts) (w : GraphAgentInstance)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning) : GoalObservational X w := by
  refine ⟨fun a o out _ _ =>
      let good := goodTeamOf (p := a.program) (w := w)
      let pos : ℕ → Fin a.program.agents → Fin w.n := fun t i => (o t i).1
      X.termination.sel (Survey.GatheringGraphs.Gathers good pos)
        (Survey.GatheringGraphs.TerminatingGathersWithDetection good pos
          (fun t i => flagOf (out t i)))
        (Survey.GatheringGraphs.GathersWithDetection good pos (fun t i => flagOf (out t i))),
    fun a o out _ _ t =>
      let good := goodTeamOf (p := a.program) (w := w)
      let pos : ℕ → Fin a.program.agents → Fin w.n := fun t i => (o t i).1
      X.termination.sel (Survey.GatheringGraphs.GatheredIn good (pos t))
        (∃ v, (∀ t' ≥ t, ∀ i ∈ good, (pos t') i = v) ∧ (∀ i ∈ good, flagOf (out t i)))
        (∃ v, (∀ i ∈ good, (pos t) i = v) ∧ (∀ i ∈ good, flagOf (out t i))),
    ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [Parts.read, Parts.holdsAt, hgoal] <;> exact Iff.rfl

/-- The guards of arbitrary topology, countable size and anonymous nodes are preserved. -/
theorem instanceGuards_shrink_iff_of_arbitrary (X : Parts) (w : GraphAgentInstance)
    (ht : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hs : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hn : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning) :
    InstanceGuards X (shrink w) ↔ InstanceGuards X w := by
  unfold InstanceGuards
  rw [ht, hs, hn]
  exact Iff.rfl

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
