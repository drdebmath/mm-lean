module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `exact` of the family `black-hole-search-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearchAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search_amoebots
-- The survey's problem `black-hole-search-amoebots`: Black hole search by particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section exact
-- Variant "Exact location".

/-- The variant's assumptions, as the survey records them: goal = exact, lights = external, memory = oblivious, orientation = chirality, scheduler = weak. -/
def assumptions_exact : Assumptions :=
  [("goal", "exact"), ("lights", "external"), ("memory", "oblivious"), ("orientation", "chirality"), ("scheduler", "weak")]

-- **Survey lower bound [DiLuna2026Proximity]** on the measure `particles`: at least 3.  Bottleneck: oblivious survivor.  
-- The precondition: Theorem 1: two particles fail with any number of colours.
-- The precondition: holds even when the particles agree on all six directions.
-- The precondition: the lone survivor keeps no state, cannot see its own colour and sees no other particle.
-- The precondition: the proof is a sketch.
-- The measure `particles` is not one of the model's measures, so no proposition
-- is stated for it; the survey's own bound is in the text above.

/-- **Survey lower bound [DiLuna2026Proximity]** on the measure `colours`: at least 3.  Bottleneck: exploration in a fixed formation.   -/
-- The precondition: Theorems 3 and 4: three particles with one colour, and three particles with two colours, fail.
-- The precondition: three particles with chirality; nothing is proved for four or more particles.
-- The precondition: Theorem 4 uses a triangular area so wide that the particles mostly see no boundary.
-- The precondition: the proofs are sketches.
-- [DiLuna2026Proximity] Theorems 3 and 4 (p. 6): three particles with one or two colours
-- cannot locate the black hole.  Read uniformly: no algorithm with at most two colours
-- solves every admitted instance
-- (`Survey/BlackHoleSearchAmoebots/Lower.lean`, `uniform_exact_iff`).  An algorithm fitted to one
-- instance needs one colour only, so the per-instance shape `Needs` is false.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6801).
def obligation_lb_DiLuna2026Proximity_exact_1 (M : Model) (hassumptions : M.assumptions = assumptions_exact) : Prop :=
  QuestionOn M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Exact location" is unknown.  At least three colours for three particles (Theorems 3 and 4). No algorithm is known for any number of colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `particles` of the variant "Exact location" is unknown.  At least three (Theorem 1). No algorithm is known for any number of particles.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Exact location" is unknown.  No algorithm.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Which numbers of particles and colours, which visibility range or how much memory allow exact location of the black hole? [DiLuna2026Proximity] leave this open and ask for the gap between unavoidable ambiguity and exact location.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end exact

end black_hole_search_amoebots

end Claims
