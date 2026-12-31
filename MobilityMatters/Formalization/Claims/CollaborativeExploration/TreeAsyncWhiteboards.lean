module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_async_whiteboards` of the family `collaborative-exploration`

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

section tree_async_whiteboards
-- Variant "Trees, asynchronous, whiteboards only".

/-- The variant's assumptions, as the survey records them: connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, node-memory = whiteboard, topology = tree. -/
def assumptions_tree_async_whiteboards : Assumptions :=
  [("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("node-memory", "whiteboard"), ("topology", "tree")]

-- **Survey result [Cosson2025Asynchronous]** (role "best"), on the variant "Trees, asynchronous, whiteboards only", under the assumptions connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, node-memory = whiteboard, topology = tree: - agents, memory -, time 2n+O(k 2^k D).  Introductory and current best (Theorem 3.1 of arXiv v2, improving $2n+O(k^2 2^k D)$ of v1 by using an $O(2^w)$-competitive width-$w$ tree traversal subroutine); a variant is $O(k/\\log k)$-competitive. Previous distributed algorithms, including that of [Fraigniaud2006Collective], fail here.
-- Not stated (hub task 182, coordinator ruling of 19 Nov 2026, item 7): the variant has no
-- model.  `node-memory = whiteboard` is not assembled: the graph-agent board is written by
-- the adversary and read-only for the agents (engine finding GA-wb; `Compose.lean`,
-- `AgentsRound.lean`), no more than `none`.  [Cosson2025Asynchronous] Thm 3.1 (p.7): "There
-- exists a DACTE algorithm exploring any tree with n nodes and depth D in at most
-- 2n + O(k^2 2^k D) moves"; DACTE robots write the whiteboard of their node (step S3, sect.
-- 3.1, p.7; registers of App. A, p.18).  The shape (overhead k^2 2^k D over 2n moves) is
-- faithful; restate unchanged once agent-written whiteboards are modelled (planned task 365).
-- Survey version 2026-12-03 records the bound of arXiv v2, 2n + O(k 2^k D) (overhead k 2^k D);
-- the quotation above is v1's.  Check the v2 statement when the row is restated.

-- **Survey optimality**: the measure `memory` of the variant "Trees, asynchronous, whiteboards only" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Trees, asynchronous, whiteboards only" is gap.  $O(k/\\log k)$ versus the inherited $\\Omega(\\log^2 k)$ competitive ratio.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a distributed asynchronous algorithm with polylogarithmic competitive ratio?
-- Not stated (hub task 182, coordinator ruling of 19 Nov 2026, item 7): the variant has no
-- model (agent-written whiteboards not assembled, engine finding GA-wb; planned task 365), and
-- the question is the survey's own.  Background: [Cosson2025Asynchronous] Table 1 (p.3):
-- distributed O(k/log k) against Omega(log^2 k); sect. 6 (pp.15-16) conjectures that
-- centralized communications can help; [Cosson2026Polylog] closes only the case of unrestricted
-- communication.  It was the placeholder `True`.

end tree_async_whiteboards

end collaborative_exploration

end Claims
