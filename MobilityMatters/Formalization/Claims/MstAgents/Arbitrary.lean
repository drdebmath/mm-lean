module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `arbitrary` of the family `mst-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MstAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mst_agents
-- The survey's problem `mst-agents`: Minimum spanning tree by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section arbitrary
-- Variant "Arbitrary start".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = arbitrary, timing = sync. -/
def assumptions_arbitrary : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "arbitrary"), ("timing", "sync")]

-- **Survey result [Kshemkalyani2024AgentLE]** (role "introductory"), on the variant "Arbitrary start", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = arbitrary, timing = sync: - agents, memory O(n\\log n), time O(m+n\\log n).  Theorem 3: elect a leader in $O(m)$ rounds (Theorem 2), which also disperses the agents, then merge components along minimum outgoing edges; no knowledge of graph parameters.
-- Not stated (reviewed result, hub task 126, coordinator ruling APPROVAL #126 of 18 Nov 2026): false in
-- the current model, for a reason the source does not have.  The goal `mstAgentsRead`
-- (`Assemble/GraphAgents/Assumptions/Family/MstAgents/Goal.lean`) reads an agent's output
-- `MSTOutput.edges` as pairs of node INDICES, but the nodes are anonymous (`nodeIds := .anonymous`,
-- labels not visible), so no view shows an index (D1); and the view `graphAgentSystem` (`Core.lean`)
-- does not show the edge weights (D2), which the source's agents see: [Kshemkalyani2024AgentLE] sect.
-- 1.2 p.3 "at any node v, it is aware of the weight w(e) (if G is weighted) of the edge e_vu";
-- [Chand2025Trees] sect. 2 p.4 "An agent at a node v can see the weights of the edges adjacent to v".
-- Counterexamples (audit #126): the paths 0-1-2 and 1-0-2 with the same port numbering, labels and
-- starts relabelled by (0 1) give equal views, so equal outputs, and the edge {1,2} of the first is
-- recognised by no agent (D1); a triangle under two weight assignments gives identical runs and
-- different MSTs (D2).  So no algorithm meets the goal on every admitted instance with team = size >= 3.
-- Source: [Kshemkalyani2024AgentLE] Theorem 3 (MST, p.5): O(m + n log n) rounds and O(n log n) bits
-- per agent "if rooted or general initial configuration", k = n, "without agents knowing any graph
-- parameter a priori".
-- Restated by planned hub task 142 (weights in the view, output by ports, round-indexed goal,
-- weight domain).

-- **Survey result [Kshemkalyani2025NearLinear]** (role "best"), on the variant "Arbitrary start", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = arbitrary, timing = sync: - agents, memory O(\\Delta\\log n), time O(m+n\\log^2 n).  Theorem 4.4: elect a leader in $O(n\\log^2 n)$ rounds with $O(\\log n)$ bits (Theorem 1.1), then run the MST technique of [Kshemkalyani2024AgentLE]; no knowledge of graph parameters. Best in memory; it pays a $\\log n$ factor on the $n\\log n$ term of the time.
-- Not stated (reviewed result, hub task 126, coordinator ruling APPROVAL #126 of 18 Nov 2026): false in
-- the current model, for a reason the source does not have.  The goal `mstAgentsRead`
-- (`Assemble/GraphAgents/Assumptions/Family/MstAgents/Goal.lean`) reads an agent's output
-- `MSTOutput.edges` as pairs of node INDICES, but the nodes are anonymous (`nodeIds := .anonymous`,
-- labels not visible), so no view shows an index (D1); and the view `graphAgentSystem` (`Core.lean`)
-- does not show the edge weights (D2), which the source's agents see: [Kshemkalyani2024AgentLE] sect.
-- 1.2 p.3 "at any node v, it is aware of the weight w(e) (if G is weighted) of the edge e_vu";
-- [Chand2025Trees] sect. 2 p.4 "An agent at a node v can see the weights of the edges adjacent to v".
-- Counterexamples (audit #126): the paths 0-1-2 and 1-0-2 with the same port numbering, labels and
-- starts relabelled by (0 1) give equal views, so equal outputs, and the edge {1,2} of the first is
-- recognised by no agent (D1); a triangle under two weight assignments gives identical runs and
-- different MSTs (D2).  So no algorithm meets the goal on every admitted instance with team = size >= 3.
-- Source: [Kshemkalyani2025NearLinear] Theorem 4.4: "a deterministic algorithm that finds an MST of G
-- in O(m + n log^2 n) rounds with O(Delta log n) bits at each agent" (leader election of Theorem 1.1,
-- then the MST technique of [Kshemkalyani2024AgentLE]), k = n, no knowledge of graph parameters.
-- Restated by planned hub task 142 (weights in the view, output by ports, round-indexed goal,
-- weight domain).

-- **Survey optimality**: the measure `memory` of the variant "Arbitrary start" is unknown.  [Kshemkalyani2026Leader] call $O(\\Delta\\log n)$ bits memory optimal for MST (Remark 2), but from a dispersed start $O(\\log n)$ bits suffice when the largest identifier is known [Chand2025Trees]; no lower bound is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Arbitrary start" is unknown.  No lower bound stated; the two algorithms trade a $\\log n$ factor in time against memory.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: An MST from an arbitrary start in $O(m + n\\log n)$ rounds, or fewer, with $O(\\log n)$ bits per agent and no knowledge of graph parameters.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end arbitrary

end mst_agents

end Claims
