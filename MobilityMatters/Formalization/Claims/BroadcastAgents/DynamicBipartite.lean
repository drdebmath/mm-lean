module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_bipartite` of the family `broadcast-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BroadcastAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace broadcast_agents
-- The survey's problem `broadcast-agents`: Broadcast by agents in dynamic graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_bipartite
-- Variant "Dynamic bipartite graphs".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = bipartite. -/
def assumptions_dynamic_bipartite : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "bipartite")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic bipartite graphs", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = bipartite: n-3 agents, memory -, time -.  Conditions the survey records for this result: both sides have at least three nodes; with a side of at most two nodes, two agents suffice on the complete bipartite graph (Theorem 6.2).  Lemma 6.2 for complete bipartite graphs; every connected bipartite graph with these sides is a connected spanning subgraph of one, so the bound carries over (Observation 3.3). Introductory and current best. -/
def obligation_Das2026Broadcast_dynamic_bipartite_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_bipartite) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least n-3.  Bottleneck: adversarial edge changes.  Lemma 6.3 and Theorem 6.3 (their $n - 4$ ignorant agents). -/
-- The precondition: the complete bipartite graph with both sides of at least three nodes.
-- The precondition: with fewer agents at least four nodes are empty.
-- Reviewed (6 Nov 2026, `BROADCAST_WORST_CASE` of `scripts/formalize.py`): the
-- bound is the **worst case over the graphs with `n` nodes**, the adversary
-- choosing the graph and the start (Lemma 6.3 and Theorem 6.3: `K_{a,b}`, `a, b ≥ 3`, with a hole beside the source agent's node on its side and two holes on the other side).
-- Read on every instance it was false: the generated per-instance statement
-- dropped the graph and start classes of the source's argument.  Stated
-- team by team (`NeedsAgentsWorst`): at sizes as large as one likes, every
-- team below the bound has an admitted instance that defeats every program.
def obligation_lb_Das2026Broadcast_dynamic_bipartite_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_bipartite) : Prop :=
  NeedsAgentsWorst M (fun w => (M.size w - 3))

-- **Survey optimality**: the measure `agents` of the variant "Dynamic bipartite graphs" is tight.  Exactly $n - 3$ in the worst case (complete bipartite graphs).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic bipartite graphs" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dynamic_bipartite

end broadcast_agents

end Claims
