module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Rendezvous: equal views on the two-node path (shared helper, hub task #4937)

NOT GENERATED.  One lemma shared by three proofs that no deterministic anonymous algorithm meets
on the symmetric two-node path `ComposeFacts.twoPathInstance` under the fully synchronous
schedule: `AsyncNodeOnly.lean` (task 309, finding D1), `Rows/AnonymousRemaining.lean` (task #908)
and `Rows/AnonymousTreesSimultaneousRemaining.lean` (task #909).  Each of them keeps its own
invariant `Inv` and environment `env0` and derives its `look_eq` from this lemma.

| source | Lean | status |
|---|---|---|
| helper (no survey row): agents with equal lights on pairwise distinct nodes, empty whiteboards, see the same view after `forgetOthers` | `look_eq_of_lights_nodes` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.LookEq

open MobilityMatters.Assemble.GraphAgents

/-- **Equal views on the two-node path.**  In a configuration where all agents carry equal lights
and stand on pairwise distinct nodes, under the environment with empty whiteboards, any two agents
`i`, `j` see the same view once the other agents are forgotten: the same own light entry and the
same count (one) of agents at their own node. -/
theorem look_eq_of_lights_nodes (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType)
    (hl : ∀ i j, (c i).1.2 = (c j).1.2)
    (hne : ∀ i j, i ≠ j → (c i).1.1 ≠ (c j).1.1) (i j : Fin p.agents) :
    forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look ⟨fun _ => 0, ()⟩
        (fun a => (c a).1) i) =
      forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look ⟨fun _ => 0, ()⟩
        (fun a => (c a).1) j) := by
  classical
  have hcard : ∀ k : Fin p.agents,
      (Finset.univ.filter fun a => (c a).1.1 = (c k).1.1).card = 1 := by
    intro k
    rw [Finset.card_eq_one]
    refine ⟨k, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hak
      exact hne a k hak ha
    · rintro rfl
      rfl
  have hlij := hl i j
  simp only [forgetOthers]
  congr 1
  · exact congrArg (fun l => l.mem.entry) hlij
  · convert (hcard i).trans (hcard j).symm using 1 <;>
      simp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem] <;>
      congr

end MobilityMatters.Survey.Rendezvous.Shared.LookEq
