module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fat
-- Variant "Fat robots, chirality, any number".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, frames = chirality, team = three-plus, visibility = unlimited. -/
def assumptions_fat : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("frames", "chirality"), ("team", "three-plus"), ("visibility", "unlimited")]

-- **Survey result [Agathangelou2013Fat]** (role "best"), on the variant "Fat robots, chirality, any number", under the assumptions body = fat, faults = none, frames = chirality, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n$ known; the radius is the common unit of distance; robots that become tangent stop.  Introductory for any $n$ and current best (Theorem 26).
-- Not stated (hub task 256, ruling of 22 Nov 2026, (2)): no model.  The variant has no model
-- (PLANE_SKIP of `scripts/generate_models.py`: the fat gathering goal is not assembled; plane
-- engine finding PL-fat).  [Agathangelou2013Fat] Thm 26 (PDF p.38) gathers any number n of
-- asynchronous oblivious fat robots (closed unit discs, opaque, chirality, n known, the radius
-- as the common unit, minimum step delta p.6) from every start in which no two discs share
-- more than a point, into a connected, fully visible configuration in which every robot has
-- terminated.  Restate, once fat discs and this goal exist, for every n over every such start.

-- **Survey optimality**: the measure `colours` of the variant "Fat robots, chirality, any number" is tight.  No colours.
-- Not stated (hub task 256, ruling of 22 Nov 2026, (2); as hub tasks 277 R7 and 257): 0 colours
-- is the oblivious assumption of [Agathangelou2013Fat], not an optimality result; no model
-- (PLANE_SKIP: the fat gathering goal is not assembled).

-- **Survey optimality**: the measure `time` of the variant "Fat robots, chirality, any number" is unknown.  Time is not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Remove the chirality assumption [Agathangelou2013Fat].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fat

end gathering

end Claims
