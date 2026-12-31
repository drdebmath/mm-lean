module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_byzantine_whiteboards` of the family `gray-hole-exploration`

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

section ring_byzantine_whiteboards
-- Variant "Ring, Byzantine agents, append-only whiteboards, known $n$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = weak-byzantine, hole = gray-erasing, initial = rooted, knowledge = n, marking = whiteboards, timing = sync, topology = ring. -/
def assumptions_ring_byzantine_whiteboards : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "gray-erasing"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "whiteboards"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, Byzantine agents, append-only whiteboards, known $n$", under the assumptions direction = undirected, dynamics = static, faults = weak-byzantine, hole = gray-erasing, initial = rooted, knowledge = n, marking = whiteboards, timing = sync, topology = ring: 2f+3 agents, memory -, time -.  Conditions the survey records for this result: append-only unbounded whiteboards with authenticated records; agents cannot sense each other; agents know $f$, the team size and all identifiers; unbounded memory.  Introductory and current best (Theorem 3, Algorithm 2; preprint): agents leave the home one at a time on trips of growing length; missed returns count only when $f+1$ distinct agents miss the same trip, and an honest agent that finds one of its own records missing has found the gray hole. The gray hole destroys at most $f+2$ honest agents.
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the bound 2f+3 ([Bhattacharya2026GrayHole] Theorem 3) is a
-- function of the number f of Byzantine agents, which no model of the variant exposes; the
-- generated claim dropped it.  It becomes statable over a model with the field f
-- (`Model.WithNat "f"`, engine `Assemble.GrayHole`).

-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 2f+3.  Bottleneck: Byzantine agents imitate destroyed ones.  
-- The precondition: Theorem 1: $2f+2$ agents fail.
-- The precondition: $n \\ge 4$, $n$ known.
-- The precondition: two executions with the gray hole on neighbouring nodes; an agent that is destroyed in one execution is a Byzantine agent that stops acting in the other.
-- The bound 2f+3 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Ring, Byzantine agents, append-only whiteboards, known $n$" is tight.  $2f+3$ for $n \\ge 4$; $2f+2$ for $n = 3$ (Proposition 1) (preprint).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, Byzantine agents, append-only whiteboards, known $n$" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Does the bound $2f+3$ hold with whiteboards of bounded size? The append-only records are used in the proof (Remark 1 of [Bhattacharya2026GrayHole]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ring_byzantine_whiteboards

end gray_hole_exploration

end Claims
