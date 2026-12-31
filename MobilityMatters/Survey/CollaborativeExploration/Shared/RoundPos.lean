module

public import MobilityMatters.Assemble.GraphAgents.Execution

@[expose] public section

/-!
# Collaborative exploration: locality of one engine round

Shared lemma file (hub task 5122).  One copy of the 8-line locality lemma that
`LargeTeamHardTree.round_pos'` (`LargeTeam/HardTreeAdversary.lean`) and
`LargeTeamPathDepth.path_round_pos` (`LargeTeam/PathDepth.lean`) both proved; it imports only the engine's
`Execution` file.

| source | Lean name | status |
|---|---|---|
| engine locality (same as `round_pos` of `Assemble/GraphAgentsFacts.lean`) | `graphAgentRound_pos` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents

/-- **Locality**: in a round of the engine an agent stays or moves through a port of its node. -/
theorem graphAgentRound_pos (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    (graphAgentRound w p c i).1.1 = (c i).1.1 ∨
      ∃ r, (graphAgentRound w p c i).1.1 = w.G.nbr (c i).1.1 r := by
  unfold graphAgentRound Common.step
  simp only [Set.mem_univ, ite_true]
  generalize ((p.toAlgorithm w).compute _ _).2.2 = act
  change AgentAct (Fin w.D) at act
  cases act with
  | stay => left; rfl
  | leave r =>
    by_cases hr : r.val < w.G.degree (c i).1.1
    · right; exact ⟨r, if_pos hr⟩
    · left; exact if_neg hr
  | terminate => left; rfl

end MobilityMatters.Survey.CollaborativeExploration.Shared
