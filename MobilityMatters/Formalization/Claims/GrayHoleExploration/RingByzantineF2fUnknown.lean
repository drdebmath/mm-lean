module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_byzantine_f2f_unknown` of the family `gray-hole-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GrayHoleExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gray_hole_exploration
-- The survey's problem `gray-hole-exploration`: Perpetual exploration with a gray hole
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_byzantine_f2f_unknown
-- Variant "Ring, Byzantine agents, face-to-face, $n$ unknown".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = weak-byzantine, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, timing = sync, topology = ring. -/
def assumptions_ring_byzantine_f2f_unknown : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, Byzantine agents, face-to-face, $n$ unknown", under the assumptions direction = undirected, dynamics = static, faults = weak-byzantine, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, timing = sync, topology = ring: 5f+5 agents, memory -, time -.  Conditions the survey records for this result: agents know $f$, the team size and all identifiers; unbounded memory.  Introductory and current best (Corollary 5; preprint): $f+1$ independent groups of five running the algorithm of Theorem 7.
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the bound 5f+5 ([Bhattacharya2026GrayHole] Corollary 5) is a
-- function of the number f of Byzantine agents, which no model of the variant exposes; the
-- generated claim dropped it.  It becomes statable over a model with the field f
-- (`Model.WithNat "f"`, engine `Assemble.GrayHole`).

-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least \\max\\{5, 3f+4\\}.  Bottleneck: indistinguishable ring sizes.  
-- The precondition: Theorem 8: $3f+3$ agents fail; Theorem 6: four honest agents fail.
-- The precondition: holds even if the agents know a lower bound $n_0$ on $n$.
-- The bound \\max\\{5, 3f+4\\} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Ring, Byzantine agents, face-to-face, $n$ unknown" is tight.  $\\Theta(f)$: $\\max\\{5, 3f+4\\}$ against $5f+5$, a factor $5/3$ in the leading term; tight for $f = 0$ (five agents) (preprint).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, Byzantine agents, face-to-face, $n$ unknown" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $\\max\\{5, 3f+4\\}$ and $5f+5$ agents face-to-face on rings of unknown size with $f \\ge 1$ Byzantine agents.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_byzantine_f2f_unknown

end gray_hole_exploration

end Claims
