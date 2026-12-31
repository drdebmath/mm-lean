module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_async_limited` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformCircleFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_circle_formation
-- The survey's problem `uniform-circle-formation`: Uniform circle formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fat_async_limited
-- Variant "Opaque fat robots, ASYNC, limited visibility, compass".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, frames = compass, movement = rigid. -/
def assumptions_fat_async_limited : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("frames", "compass"), ("movement", "rigid")]

-- **Survey result [Mondal2020Uniform]** (role "best"), on the variant "Opaque fat robots, ASYNC, limited visibility, compass", under the assumptions body = fat, faults = none, frames = compass, movement = rigid: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: common origin and axes; the circle's centre and radius are given.  Introductory and current best (Theorem 1). A preprint.
-- Not stated (source audit, hub task 321; ruling of 23 Nov 2026; engine finding PL-fat).
-- [Mondal2020Uniform] Thm 1 (p.29): opaque fat robots that "act as obstacle", limited visibility,
-- ASYNC, rigid, with "common origin, common x-y axis, a common sense of direction and common unit
-- distance" and the circle's centre (the origin) and radius given (sec. 4.1, p.16), form the circle
-- in finite time.  The generated model reads visibility = limited 1 while fat centres are at distance
-- >= 2, so the start is blind (D1); argued (not machine-checked): on a collinear start with spacing
-- 3, a common scale and simultaneous activation translate the configuration rigidly, so no program
-- forms a regular n-gon.  The common origin/unit, the given circle and the visibility range relative
-- to the radius are not expressible, and collision-freedom is missing.  Restatement plan: frames with
-- common origin and unit, the target circle as instance knowledge, V routed relative to the radius,
-- and a collision-free fat goal.

-- **Survey optimality**: the measure `colours` of the variant "Opaque fat robots, ASYNC, limited visibility, compass" is tight.  No colours.
-- Not stated (source audit, hub task 321; ruling of 23 Nov 2026; engine finding PL-fat).
-- [Mondal2020Uniform] Thm 1 (p.29): opaque fat robots that "act as obstacle", limited visibility,
-- ASYNC, rigid, with "common origin, common x-y axis, a common sense of direction and common unit
-- distance" and the circle's centre (the origin) and radius given (sec. 4.1, p.16), form the circle
-- in finite time.  The generated model reads visibility = limited 1 while fat centres are at distance
-- >= 2, so the start is blind (D1); argued (not machine-checked): on a collinear start with spacing
-- 3, a common scale and simultaneous activation translate the configuration rigidly, so no program
-- forms a regular n-gon.  The common origin/unit, the given circle and the visibility range relative
-- to the radius are not expressible, and collision-freedom is missing.  Restatement plan: frames with
-- common origin and unit, the target circle as instance knowledge, V routed relative to the radius,
-- and a collision-free fat goal.

-- **Survey optimality**: the measure `time` of the variant "Opaque fat robots, ASYNC, limited visibility, compass" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_async_limited

end uniform_circle_formation

end Claims
