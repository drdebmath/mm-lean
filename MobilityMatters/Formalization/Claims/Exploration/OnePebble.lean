module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `one_pebble` of the family `exploration`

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

section one_pebble
-- Variant "Exploration with stop and one pebble".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, markers = one-pebble, termination = stop. -/
def assumptions_one_pebble : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("markers", "one-pebble"), ("termination", "stop")]

-- **Survey result [Fraigniaud2005Space]** (role "best"), on the variant "Exploration with stop and one pebble", under the assumptions direction = undirected, dynamics = static, markers = one-pebble, termination = stop: - agents, memory O(D\\log\\Delta), time -.  Introductory and current best (Theorem 3, DFS-with-stop): the pebble marks the start; depth-first phases of depth $1, 2, \\dots$ detect new nodes, and the agent stops after phase $D+1$. No knowledge of $D$ or $\\Delta$. Time is not analysed.
-- Not stated (hub task 236, ruling of 20 Nov 2026; engine finding GA-no-pebble): the variant has no
-- model.  The graph-agent engine has no pebble: the view has no slot for a marker, so the agent could
-- not mark a node (scripts/generate_models.py l. 201-204, UNIMPLEMENTED_VALUES ("markers",
-- "one-pebble") and ("markers", "pebbles")); the Markers axis is only an atlas label
-- (Assemble/GraphAgents/Core.lean l. 385-411), and `Model` has no pebble-count measure
-- (Survey/Exploration/Goal.lean l. 82).  Restated after the undirected pebble slot of planned hub
-- task 396.
-- [Fraigniaud2005Space] Thm 3 p. 153: "There exists an exploration with stop algorithm which requires
-- O(D log ∆) bits of memory when performed in the family of graphs with diameter at most D and degree
-- at most ∆" (DFS-with-stop: the pebble is dropped at the start, the robot stops after phase D+1,
-- p. 154).  The source explores the EDGES (§4 p. 151); the Lean goal covers the nodes, so the upper
-- row transfers.  When restated, the row must read the maximum degree Δ, not the adversary's bound
-- (engine finding D-vs-Delta: `M.degree w = w.D`).

-- **Survey lower bound [Fraigniaud2006Reduced]** on the measure `memory`: at least \\Omega(\\log n).  Bottleneck: reduced automata.  
-- Not stated (hub task 236, ruling of 20 Nov 2026; engine finding GA-no-pebble): the variant has no
-- model.  The graph-agent engine has no pebble: the view has no slot for a marker, so the agent could
-- not mark a node (scripts/generate_models.py l. 201-204, UNIMPLEMENTED_VALUES ("markers",
-- "one-pebble") and ("markers", "pebbles")); the Markers axis is only an atlas label
-- (Assemble/GraphAgents/Core.lean l. 385-411), and `Model` has no pebble-count measure
-- (Survey/Exploration/Goal.lean l. 82).  Restated after the undirected pebble slot of planned hub
-- task 396.
-- [Fraigniaud2006Reduced] Thm 5 p. 123: "For any K-state p-robot there exists a trap of size O(K^3)";
-- Cor 5 p. 124: "A robot that performs terminating exploration of all graphs of size n requires at
-- least Ω(log n) memory bits" (preliminary version: [Fraigniaud2005Space] Thm 2 p. 151).  The shape of
-- the withdrawn row was faithful (one pebble on the start node, n unknown):
-- `NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))`.  Caveat for the
-- restatement: the trap defeats EDGE exploration; its transfer to the node goal (the robot cannot
-- cross the meta-edges, copies of G1, without the pebble, so whole copies stay unvisited;
-- [Fraigniaud2005Space] pp. 152-153) is argued, not checked.

-- **Survey optimality**: the measure `memory` of the variant "Exploration with stop and one pebble" is gap.  $O(D\\log\\Delta)$ versus $\\Omega(\\log n)$: polynomial when $D$ is large.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Exploration with stop and one pebble" is unknown.  Time not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $\\Omega(D\\log\\Delta)$ memory needed for exploration with stop by an agent with one pebble [Fraigniaud2005Space]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end one_pebble

end exploration

end Claims
