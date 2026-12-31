module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `basic` of the family `flocking`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Flocking.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace flocking
-- The survey's problem `flocking`: Flocking
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section basic
-- Variant "Oblivious robots following a leader".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_basic : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Gervasi2004Flocking]** (role "best"), on the variant "Oblivious robots following a leader", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory; the exact assumptions and guarantees were not read in the paper.
-- Not stated (hub task 253, ruling of 18 Nov 2026, Q1): [Gervasi2004Flocking] has no theorem.
-- Sect. 4.2 p.334: the basic algorithm "statistically solves" the approximate undirected and
-- directed flocking problems for lb-symmetric patterns; sect. 5 p.337: "The algorithm given above
-- does not guarantee convergence, although simulations show that it provides statistical
-- convergence in most cases".  The exact variants "cannot be solved in our model" (p.329), and the
-- family goal `Survey.Flocking.Goal` (= Specs.Flocks) is exact fixed-slot flocking.  The variant has
-- no model (E1).  Survey-data correction: role "best" with time "finite" overstates the source.

-- **Survey optimality**: the measure `colours` of the variant "Oblivious robots following a leader" is tight.  No colours.
-- Not stated (hub task 253, ruling of 18 Nov 2026, Q1): 0 colours is the OBLOT assumption of the
-- variant (`Survey.Flocking.colours_oblivious`), not an optimality result; the upper half of
-- ColourComplexityIs M 0 needs an algorithm that solves the goal, which [Gervasi2004Flocking]
-- does not prove (sect. 5 p.337, "does not guarantee convergence").  The variant has no model (E1).

-- **Survey optimality**: the measure `time` of the variant "Oblivious robots following a leader" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end basic

end flocking

end Claims
