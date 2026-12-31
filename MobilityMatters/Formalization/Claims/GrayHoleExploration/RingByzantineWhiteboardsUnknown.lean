module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_byzantine_whiteboards_unknown` of the family `gray-hole-exploration`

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

section ring_byzantine_whiteboards_unknown
-- Variant "Ring, Byzantine agents, append-only whiteboards, $n$ unknown".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = weak-byzantine, hole = gray-erasing, initial = rooted, knowledge = unknown, marking = whiteboards, timing = sync, topology = ring. -/
def assumptions_ring_byzantine_whiteboards_unknown : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, Byzantine agents, append-only whiteboards, $n$ unknown", under the assumptions direction = undirected, dynamics = static, faults = weak-byzantine, hole = gray-erasing, initial = rooted, knowledge = unknown, marking = whiteboards, timing = sync, topology = ring: 3f+5 agents, memory -, time -.  Conditions the survey records for this result: append-only unbounded whiteboards with authenticated records; agents cannot sense each other; agents know $f$, the team size and all identifiers; unbounded memory.  Introductory and current best (Corollary 1, Algorithm 3; preprint): the known-size algorithm is run once in each direction. Independent groups of five honest agents would give $5f+5$.
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the bound 3f+5 ([Bhattacharya2026GrayHole] Corollary 1) is a
-- function of the number f of Byzantine agents, which no model of the variant exposes; the
-- generated claim dropped it.  It becomes statable over a model with the field f
-- (`Model.WithNat "f"`, engine `Assemble.GrayHole`).

-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 3f+4.  Bottleneck: indistinguishable ring sizes.  
-- The precondition: Theorem 2: $3f+3$ agents fail.
-- The precondition: holds even if the agents know a lower bound $n_0$ on $n$.
-- The bound 3f+4 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Ring, Byzantine agents, append-only whiteboards, $n$ unknown" is tight.  $3f+4$ against $3f+5$: one agent apart (preprint).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, Byzantine agents, append-only whiteboards, $n$ unknown" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Are $3f+4$ agents enough when $n$ is unknown, with whiteboards and $f$ Byzantine agents?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_byzantine_whiteboards_unknown

end gray_hole_exploration

end Claims
