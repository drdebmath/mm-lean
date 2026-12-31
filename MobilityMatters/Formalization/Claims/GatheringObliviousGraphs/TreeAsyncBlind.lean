module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_async_blind` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree_async_blind
-- Variant "Trees, ASYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = tree, scheduler = async. -/
def assumptions_tree_async_blind : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "none"), ("network", "tree"), ("scheduler", "async")]

-- **Survey result [DAngelo2016Gathering]** (role "best"), on the variant "Trees, ASYNC, no multiplicity detection", under the assumptions direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = none, network = tree, scheduler = async: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: the start is not one of the unsolvable ones.  Introductory and current best (Section 4): if the tree has one centre, every robot moves to it. With two centres, removing the edge between them splits the tree into two subtrees; the robots of the subtree with fewer occupied nodes move to the other centre, and once their subtree is empty all robots move there. When both subtrees hold as many occupied nodes, a string encoding of the subtrees with their robots picks the side whose robots move first, which breaks the tie. Time is not analysed.
-- Not stated (reviewed result, hub task 269, coordinator ruling of 23 Nov 2026): no model.
-- [DAngelo2016Gathering] §4 p.166: "any configuration not satisfying the hypothesis of
-- Theorem 6 is gatherable by means of the above strategy" (an undirected tree, each node
-- occupied by at most one robot at the start, ASYNC, no multiplicity detection).
-- The family's engine has no tree network and no async scheduler (engine finding E1:
-- generated models exist only for ring, complete, hypercube, infinite-grid and
-- non-vertex-transitive, `VARIANT_MODELS` of `scripts/generate_models.py`), so the variant has no
-- model.
-- The row over every admitted start would also be false in a faithful model (the starts
-- of Theorem 6 are admitted): a later statement needs the class "not Theorem 6" as the
-- parameter `instances` (follow-up: an async tree engine).

-- **Survey lower bound [DAngelo2016Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- Not stated (reviewed lower bound, hub task 269, coordinator ruling of 23 Nov 2026): no
-- model.  [DAngelo2016Gathering] Theorem 6 p.166: "Given an input tree admitting two
-- centers, if the two subtrees rooted at the centers obtained by removing the edge
-- connecting the centers are isomorphic, then the gathering is impossible".
-- The family's engine has no tree network and no async scheduler (engine finding E1:
-- generated models exist only for ring, complete, hypercube, infinite-grid and
-- non-vertex-transitive, `VARIANT_MODELS` of `scripts/generate_models.py`), so the variant has no
-- model.
-- The theorem is per start: a later statement is
-- `∀ alg w, M.admits alg w → edgeSymmetricTwoCentre w → ¬ M.Solves alg w`, not the
-- weaker `QuestionT` (one failing start) generated before the audit.

-- **Survey optimality**: the measure `time` of the variant "Trees, ASYNC, no multiplicity detection" is unknown.  Finite time only; no bound on epochs is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end tree_async_blind

end gathering_oblivious_graphs

end Claims
