module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dancing_sequential` of the family `pattern-sequences`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternSequences.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_sequences
-- The survey's problem `pattern-sequences`: Pattern sequences
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dancing_sequential
-- Variant "Luminous robots, sequential scheduler (universal dancing)".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, multiplicity = strong, opacity = transparent, scheduler = sequential, visibility = unlimited. -/
def assumptions_dancing_sequential : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("multiplicity", "strong"), ("opacity", "transparent"), ("scheduler", "sequential"), ("visibility", "unlimited")]

/-- **Survey result [Feletti2026Dancing]** (role "best"), on the variant "Luminous robots, sequential scheduler (universal dancing)", under the assumptions body = point, faults = none, memory = lights, multiplicity = strong, opacity = transparent, scheduler = sequential, visibility = unlimited: - agents, c \\ge 4 colours, memory -, time \\text{finite}.  Introductory and current best: with $c \\ge 4$ colours every sequence of length up to $\\tbinom{n+c-7}{c-4}$ is formed; non-rigid moves, disoriented robots. -/
-- The bound(s) colours c \ge 4 could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Feletti2026Dancing_dancing_sequential_0 (M : Model) (hassumptions : M.assumptions = assumptions_dancing_sequential) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Feletti2026Dancing]** on the measure `colours`: at least \\text{with } c \\text{ colours, length} \\le \\tbinom{n+c-1}{c-1}.  Bottleneck: memory.  
-- The precondition: longer sequences cannot be formed with $c$ colours.
-- The bound \\text{with } c \\text{ colours, length} \\le \\tbinom{n+c-1}{c-1} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.
-- Not stated (reviewed lower bound, hub task 64): the record overclaims the source.
-- [Feletti2026Dancing] Theorem 1, p. 8, is qualitative: without a length bound the
-- problem cannot be solved under LUMI-SEQ, even with rigid moves and a global coordinate
-- system.  Its proof (pp. 8-9) takes k > 1 colours and z = C(n+k-1, k-1) and exhibits
-- one choreography (P_1, Pi_1, ..., P_{z+1}, Pi_{z+1}) of length 2(z+1), gathering to a
-- point before each pattern, that defeats every algorithm.  It does not show that every
-- sequence longer than C(n+c-1, c-1) cannot be formed (p. 7: the counter bound is tight
-- only "according to our algorithm").  A statement of Theorem 1 would also need the
-- family's variant model.  A survey-data correction of the record is a coordinator
-- follow-up (review of hub task 64).

-- **Survey optimality**: the measure `colours` of the variant "Luminous robots, sequential scheduler (universal dancing)" is near.  Upper and lower bounds on the sequence length differ by a shift in $n$ and $c$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Luminous robots, sequential scheduler (universal dancing)" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dancing_sequential

end pattern_sequences

end Claims
