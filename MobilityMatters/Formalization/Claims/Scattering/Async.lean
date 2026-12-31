module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `scattering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Scattering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace scattering
-- The survey's problem `scattering`: Scattering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async
-- Variant "Randomized, ASYNC".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_async : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey optimality**: the measure `colours` of the variant "Randomized, ASYNC" is unknown.  Open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Randomized, ASYNC" is unknown.  Open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Solve scattering in ASYNC without multiplicity detection: Bramas and Tixeuil call ASYNC scattering \"the open problem of ASYNC scattering\" [Bramas2016Probabilistic] [Bramas2017RandomBit]; Léchine and Tixeuil solve it with detection of multiplicity at the robot's own point and leave the plane without detection open [Lechine2019Asynchronous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async

end scattering

end Claims
