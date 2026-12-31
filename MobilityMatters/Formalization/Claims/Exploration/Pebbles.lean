module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `pebbles` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section pebbles
-- Variant "Exploration with return and pebbles".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, markers = pebbles. -/
def assumptions_pebbles : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("markers", "pebbles")]

-- **Survey result [Disser2019Pebbles]** (role "best"), on the variant "Exploration with return and pebbles", under the assumptions direction = undirected, dynamics = static, markers = pebbles: - agents, memory O(1)\\ \\text{bits},\\ O(\\log\\log n)\\ \\text{pebbles}, time n^{O(1)}.  Conditions the survey records for this result: distinguishable pebbles; $n$ unknown.  Introductory and current best (SODA 2016 for bounded degree, JACM 2019 in general). Since $p+1$ agents can simulate one agent with $p$ pebbles, the same bounds hold for teams: $\\Theta(\\log\\log n)$ constant-memory agents.
-- Not stated (hub task 236, ruling of 20 Nov 2026; engine finding GA-no-pebble): the variant has no
-- model.  The graph-agent engine has no pebble: the view has no slot for a marker, so the agent could
-- not mark a node (scripts/generate_models.py l. 201-204, UNIMPLEMENTED_VALUES ("markers",
-- "one-pebble") and ("markers", "pebbles")); the Markers axis is only an atlas label
-- (Assemble/GraphAgents/Core.lean l. 385-411), and `Model` has no pebble-count measure
-- (Survey/Exploration/Goal.lean l. 82).  Restated after the undirected pebble slot of planned hub
-- task 396.
-- [Disser2019Pebbles] (arXiv 1805.03476v1) Cor 9 p. 21: "Any connected undirected graph on at most n
-- vertices can be explored by an agent in a polynomial number of steps using O(log log n) pebbles and
-- constant memory. The agent does not require n as input and terminates at the starting vertex with
-- all pebbles after exploring the graph".  The withdrawn obligation kept only the time (∃ p, time
-- O((n + 1)^p)) and dropped the O(1) bits and the pebble count.  When restated, the O(1)-bit row also
-- needs the entry port as a free input: the transition function δ reads it (§2.2.2 p. 7; engine
-- finding E6, F-a of hub task 180).

-- **Survey lower bound [Disser2019Pebbles]** on the measure `memory`: at least \\Omega(\\log\\log n)\\ \\text{pebbles}.  Bottleneck: trap graphs.  
-- Not stated (hub task 236, ruling of 20 Nov 2026; engine finding GA-no-pebble): the variant has no
-- model.  The graph-agent engine has no pebble: the view has no slot for a marker, so the agent could
-- not mark a node (scripts/generate_models.py l. 201-204, UNIMPLEMENTED_VALUES ("markers",
-- "one-pebble") and ("markers", "pebbles")); the Markers axis is only an atlas label
-- (Assemble/GraphAgents/Core.lean l. 385-411), and `Model` has no pebble-count measure
-- (Survey/Exploration/Goal.lean l. 82).  Restated after the undirected pebble slot of planned hub
-- task 396.
-- [Disser2019Pebbles] Cor 25 p. 33: "An agent with O((log n)^{1−ε}) bits of memory for an arbitrary
-- constant ε > 0 needs Ω(log log n) pebbles to explore every graph with at most n vertices".
-- Measure error: the withdrawn row bounded the BITS, `NeedsOmega M (fun alg w => M.bits alg w)
-- (fun w => Nat.log2 (Nat.log2 (M.size w)))`, while the source bounds the PEBBLES, and it dropped the
-- precondition of O((log n)^{1−ε}) bits; by Cor 9 p. 21, O(1) bits suffice with O(log log n) pebbles.
-- Faithful restatement (needs the pebble-count measure): for every ε > 0 and C, every algorithm with
-- at most C·(log n)^{1−ε} bits uses at least c·log log n pebbles on some admitted n-node instance.

-- **Survey optimality**: the measure `memory` of the variant "Exploration with return and pebbles" is tight.  $\\Theta(\\log\\log n)$ pebbles with $O(1)$ bits.
-- Not stated (hub task 236, ruling of 20 Nov 2026; engine finding GA-no-pebble): the variant has no
-- model.  The graph-agent engine has no pebble: the view has no slot for a marker, so the agent could
-- not mark a node (scripts/generate_models.py l. 201-204, UNIMPLEMENTED_VALUES ("markers",
-- "one-pebble") and ("markers", "pebbles")); the Markers axis is only an atlas label
-- (Assemble/GraphAgents/Core.lean l. 385-411), and `Model` has no pebble-count measure
-- (Survey/Exploration/Goal.lean l. 82).  Restated after the undirected pebble slot of planned hub
-- task 396.
-- Source: [Disser2019Pebbles] abstract p. 1, "for a single agent with constant memory Θ(log log n)
-- pebbles are necessary and sufficient" (Cor 9 p. 21 and Cor 25 p. 33).  Measure error: the withdrawn
-- row stated Θ(log log n) BITS (`ThetaBoundT ... (fun alg w => M.bits alg w) (fun w => Nat.log2
-- (Nat.log2 (M.size w)))`); by Cor 9 the bits are O(1) (Thm 8 p. 20 uses O(log log n) bits and
-- O(log log n) pebbles; Cor 9 reduces the bits to O(1), so Θ(log log n) bits is not tight).  Faithful
-- restatement: over the algorithms with O(1) bits the pebble count is Θ(log log n) (upper half Cor 9,
-- lower half Cor 25).

-- **Survey optimality**: the measure `time` of the variant "Exploration with return and pebbles" is unknown.  Polynomial; the exponent is not tracked.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How much memory is needed to encode the agent's transition function? The naive table needs $(\\log n)^{O(1)}$ bits (Remark 1 of [Disser2019Pebbles]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end pebbles

end exploration

end Claims
