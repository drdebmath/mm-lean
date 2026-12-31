module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_ssync` of the family `uniform-circle-formation`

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

section fat_ssync
-- Variant "Transparent fat robots, SSYNC".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, frames = one-axis, movement = rigid, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_fat_ssync : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("frames", "one-axis"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

-- **Survey result [Mondal2017Uniform]** (role "best"), on the variant "Transparent fat robots, SSYNC", under the assumptions body = fat, faults = none, frames = one-axis, movement = rigid, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n$ and the side length are known; only the direction of the $y$ axis is shared, without chirality.  Introductory and current best (Theorem 1). A preprint.
-- Not stated (source audit, hub task 321; ruling of 23 Nov 2026; engine finding PL-fat).
-- [Mondal2017Uniform] Thm 1 (p.11): n fat robots (transparent unit discs that "act as physical
-- obstructions", sec. 1.1 p.2) under SSYNC, rigid, one common axis, form a uniform circle "in finite
-- time without collision"; n and a length a > 3 are inputs and the radius is a unit common to all
-- robots (p.3).  The plane engine imposes FatConfig on the start only and the goal does not ask for
-- collision-freedom, so discs may overlap later and the row is provable by point-robot algorithms;
-- the common unit is absent (unit variable).  Restatement plan: a fat goal with collision-freedom
-- along move segments, and unit := known (radius = unit, PLANE_UNIT_ROUTING).

-- **Survey optimality**: the measure `colours` of the variant "Transparent fat robots, SSYNC" is tight.  No colours.
-- Not stated (source audit, hub task 321; ruling of 23 Nov 2026; engine finding PL-fat).
-- [Mondal2017Uniform] Thm 1 (p.11): n fat robots (transparent unit discs that "act as physical
-- obstructions", sec. 1.1 p.2) under SSYNC, rigid, one common axis, form a uniform circle "in finite
-- time without collision"; n and a length a > 3 are inputs and the radius is a unit common to all
-- robots (p.3).  The plane engine imposes FatConfig on the start only and the goal does not ask for
-- collision-freedom, so discs may overlap later and the row is provable by point-robot algorithms;
-- the common unit is absent (unit variable).  Restatement plan: a fat goal with collision-freedom
-- along move segments, and unit := known (radius = unit, PLANE_UNIT_ROUTING).

-- **Survey optimality**: the measure `time` of the variant "Transparent fat robots, SSYNC" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_ssync

end uniform_circle_formation

end Claims
