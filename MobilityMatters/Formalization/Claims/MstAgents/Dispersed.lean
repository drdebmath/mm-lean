module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dispersed` of the family `mst-agents`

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

section dispersed
-- Variant "Dispersed start".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync. -/
def assumptions_dispersed : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync")]

-- **Survey result [Kshemkalyani2024AgentLE]** (role "introductory"), on the variant "Dispersed start", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync: - agents, memory O(\\log n\\cdot\\min\\{\\Delta,\\log n\\}), time O(m+n\\log n).  Theorem 3 of [Kshemkalyani2024AgentLE]: from a dispersed start the memory is $O(\\log n\\cdot\\min\\{\\Delta, \\log n\\})$ bits; $O(n\\log n)$ bits from rooted or arbitrary starts.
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
-- Source: [Kshemkalyani2024AgentLE] Theorem 3 (MST, p.5): O(m + n log n) rounds and
-- O(log n * min{Delta, log n}) bits per agent "if dispersed initial configuration".  D8: the proof
-- (p.21) charges the highest-degree agent O(Delta log n) bits for Algorithm 7 and O(log^2 n) bits for
-- leader election, so it supports O(Delta log n + log^2 n); the restatement keeps the theorem's
-- bound (no weakening) and the tracker records the gap (not claimed as a paper error).
-- Restated by planned hub task 142 (weights in the view, output by ports, round-indexed goal,
-- weight domain).

-- **Survey result [Chand2025Trees]** (role "best"), on the variant "Dispersed start", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync: - agents, memory O(\\log n), time O(n\\log n+\\Delta\\log^2 n).  Conditions the survey records for this result: agents know $L$, the largest identifier.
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
-- Source: [Chand2025Trees] Theorem 4.6 (MST, p.2 and sect. 4.2 p.11): O(Delta log^2 n + n log n)
-- rounds, O(log n) bits per agent, dispersed, k = n.  Two more assumptions the model lacks: D3 the
-- weighted case needs "a weighted graph with distinct edge weights" (sect. 4.3, p.11; weights
-- "positive numbers bounded by O(n^c)", p.4), and D4 each agent "knows only lambda, the maximum
-- among all agent identifiers" (p.2; the survey's `assumes`), while the model's knowledge is `none`.
-- The restatement adds both as hypotheses the source states (follow-up of lambda knowledge shared
-- with hub task 127).
-- Restated by planned hub task 142 (weights in the view, output by ports, round-indexed goal,
-- weight domain).

-- **Survey optimality**: the measure `memory` of the variant "Dispersed start" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Dispersed start" is unknown.  No lower bound stated.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dispersed

end mst_agents

end Claims
