module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two` of the family `chauffeuring`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Chauffeuring.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace chauffeuring
-- The survey's problem `chauffeuring`: Chauffeuring a crashed robot
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section two
-- Variant "Two exits".

/-- The variant's assumptions, as the survey records them: exits = two, speeds = distinct. -/
def assumptions_two : Assumptions :=
  [("exits", "two"), ("speeds", "distinct")]

-- **Survey result [Pattanayak2019Chauffeuring]** (role "best"), on the variant "Two exits", under the assumptions exits = two, speeds = distinct: - agents, memory -, time 6.6.
-- Not stated (reviewed result, hub task 130, coordinator ruling of 18 Nov 2026, D0): not in the cited text.
-- [Pattanayak2019Chauffeuring] (arXiv 1906.03024v1, papers/) has two robots, wireless communication,
-- a single hidden exit and one crash at time w (abstract p.1; sect. 2 pp.2-3); its bounds are absolute
-- evacuation times in (w, alpha) (Thms 1-3, pp.3-4), not competitive ratios. The constants 5, 6.6 and
-- 4 + 2 pi, the e-exit statement and the single active robot with a crashed robot at an unknown point
-- were supplied by the catalogue owner (chauffeuring.json, axis exits, origin) and are in no text in papers/.
-- The generated model also cannot state them: it scores the absolute time alg.T, not a ratio (F1, EF2),
-- and admits a crashed robot outside the domain, making the row false (F3, EF3).
-- Restated by planned hub task 148 once the source is in papers/.
-- This row: competitive ratio at most 6.6 with two exits (two exits come from
-- [Pattanayak2018TwoExits], not from the cited paper).

-- **Survey optimality**: the measure `time` of the variant "Two exits" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end two

end chauffeuring

end Claims
