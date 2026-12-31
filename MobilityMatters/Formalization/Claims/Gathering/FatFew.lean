module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_few` of the family `gathering`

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

section fat_few
-- Variant "Fat robots, few robots, no common orientation".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, team = three-plus, visibility = unlimited. -/
def assumptions_fat_few : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("team", "three-plus"), ("visibility", "unlimited")]

-- **Survey result [Czyzowicz2009Fat]** (role "best"), on the variant "Fat robots, few robots, no common orientation", under the assumptions body = fat, faults = none, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\le 4$; robots know $n$.  Introductory and current best for few robots: Theorem 3.1 ($n=3$) and the four-robot algorithm of Section 4.
-- Not stated (hub task 256, ruling of 22 Nov 2026, (2)): no model.  The variant has no model
-- (PLANE_SKIP of `scripts/generate_models.py`: the fat gathering goal is not assembled; plane
-- engine finding PL-fat).  [Czyzowicz2009Fat] Thm 3.1 p.484 (three robots) and Thm 4.1 p.498
-- (four robots): fat unit discs, n known, no common orientation, non-rigid moves with an
-- unknown minimum step; gathering from every start in which no two robots share an internal
-- point (p.483) into a connected configuration with full visibility (p.482).  Restate, once fat
-- discs and this goal exist, with team in {3, 4} over every such start.

-- **Survey optimality**: the measure `colours` of the variant "Fat robots, few robots, no common orientation" is tight.  No colours.
-- Not stated (hub task 256, ruling of 22 Nov 2026, (2); as hub tasks 277 R7 and 257): 0 colours
-- is the oblivious assumption of [Czyzowicz2009Fat], not an optimality result; no model
-- (PLANE_SKIP: the fat gathering goal is not assembled).

-- **Survey optimality**: the measure `time` of the variant "Fat robots, few robots, no common orientation" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering any number of fat robots without chirality [Agathangelou2013Fat].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fat_few

end gathering

end Claims
