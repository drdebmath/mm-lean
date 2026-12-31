module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_byzantine_f2f` of the family `gray-hole-exploration`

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

section ring_byzantine_f2f
-- Variant "Ring, Byzantine agents, face-to-face, known $n$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = weak-byzantine, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring. -/
def assumptions_ring_byzantine_f2f : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "none"), ("timing", "sync"), ("topology", "ring")]

-- **Survey result [Bhattacharya2026GrayHole]** (role "best"), on the variant "Ring, Byzantine agents, face-to-face, known $n$", under the assumptions direction = undirected, dynamics = static, faults = weak-byzantine, hole = byzantine, initial = rooted, knowledge = n, marking = none, timing = sync, topology = ring: 3f+3 agents, memory -, time -.  Conditions the survey records for this result: agents know $f$, the team size and all identifiers; unbounded memory.  Introductory and current best (Corollary 2; preprint): $f+1$ independent groups of three, each running the three-agent algorithm of Theorem 5. On rings with $n \\in \\{4, 5\\}$, $\\lceil 5(f+1)/2 \\rceil$ agents suffice, and five agents are necessary and sufficient for $f = 1$ (Corollary 3).
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the bound 3f+3 ([Bhattacharya2026GrayHole] Corollary 2) is a
-- function of the number f of Byzantine agents, which no model of the variant exposes; the
-- generated claim dropped it.  It becomes statable over a model with the field f
-- (`Model.WithNat "f"`, engine `Assemble.GrayHole`).

-- **Survey lower bound [Bhattacharya2026GrayHole]** on the measure `agents`: at least 2f+3.  Bottleneck: Byzantine agents imitate destroyed ones.  
-- The precondition: Theorem 4: $2f+2$ agents fail.
-- The precondition: $n \\ge 4$, $n$ known.
-- The precondition: the whiteboard construction, refined so that agents outside the two candidate nodes see the same agents and hear the same messages.
-- The bound 2f+3 mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Ring, Byzantine agents, face-to-face, known $n$" is tight.  $\\Theta(f)$: $2f+3$ against $3f+3$, a factor $3/2$ in the leading term; tight for $f = 0$ (three agents), for $f = 1$ when $n \\in \\{4,5\\}$, and for $n = 3$ ($2f+2$, Proposition 2) (preprint).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Ring, Byzantine agents, face-to-face, known $n$" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many agents are needed face-to-face on a ring of known size $n \\ge 6$ with $f \\ge 1$ Byzantine agents: closer to $2f+3$, which suffices with whiteboards, or to $3f+3$?
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the answer is a function of the number f of
-- Byzantine agents, and no constant number of agents exists when f is not bounded.

end ring_byzantine_f2f

end gray_hole_exploration

end Claims
