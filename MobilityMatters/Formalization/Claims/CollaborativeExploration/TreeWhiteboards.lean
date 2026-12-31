module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_whiteboards` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree_whiteboards
-- Variant "Trees, communication by whiteboards only".

/-- The variant's assumptions, as the survey records them: connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, node-memory = whiteboard, timing = sync, topology = tree. -/
def assumptions_tree_whiteboards : Assumptions :=
  [("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("node-memory", "whiteboard"), ("timing", "sync"), ("topology", "tree")]

-- **Survey result [Fraigniaud2006Collective]** (role "best"), on the variant "Trees, communication by whiteboards only", under the assumptions connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, node-memory = whiteboard, timing = sync, topology = tree: - agents, memory -, time O(D + n/\\log k).  Introductory and current best in this model.
-- Not stated (hub task 184, coordinator ruling of 19 Nov 2026, item (8)): the variant has no
-- model.  `node-memory = whiteboard` is not assembled: the graph-agent board is written by
-- the adversary and read-only for the agents (engine finding GA-wb; `Compose.lean`,
-- `AgentsRound.lean`), no more than `none`.  [Fraigniaud2006Collective] Thm 4.1 (p.175):
-- "Algorithm Write-Read works in time O(D + n/log k) for all n-node trees of diameter D"
-- (Cor 4.1: overhead O(k/log k)); its robots write the whiteboard of their node (sect. 1.1,
-- p.167: "moves to an adjacent node, writes some information in it, and then reads all
-- information available at this node").  The shape (depth + n/log2 max 2 k rounds) is
-- faithful (depth and diameter within a factor 2); restate unchanged once agent-written
-- whiteboards are modelled (planned task 365).

-- **Survey optimality**: the measure `memory` of the variant "Trees, communication by whiteboards only" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees, communication by whiteboards only" is gap.  $O(k/\\log k)$ versus the inherited $\\Omega(\\log k/\\log\\log k)$ competitive ratio.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a separation between write-read and complete communication? [Cosson2025Asynchronous] conjecture that centralised communication helps.
-- Not stated (hub task 184, coordinator ruling of 19 Nov 2026, item (8)): the variant has no
-- model (agent-written whiteboards not assembled, engine finding GA-wb; planned task 365).
-- Source of the conjecture: [Cosson2025Asynchronous] conclusion (PDF p.18): "we conjecture
-- that randomization cannot help improve the competitive ratio of collective tree exploration,
-- but that centralized communications can"; the two models are [Fraigniaud2006Collective]'s
-- (sect. 1.1, p.167; Cosson PDF p.3).  Also [Fraigniaud2006Collective] sect. 6 (p.176), open
-- problem 2.  It was the placeholder `True`.

end tree_whiteboards

end collaborative_exploration

end Claims
