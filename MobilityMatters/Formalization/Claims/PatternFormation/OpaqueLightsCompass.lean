module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `opaque_lights_compass` of the family `pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_formation
-- The survey's problem `pattern-formation`: Pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section opaque_lights_compass
-- Variant "Opaque robots with lights, ASYNC, compass, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = compass, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_opaque_lights_compass : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "compass"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [Bose2021Opaque]** (role "best"), on the variant "Opaque robots with lights, ASYNC, compass, rigid", under the assumptions body = point, faults = none, frames = compass, memory = lights, movement = rigid, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Introductory and current best. -/
def obligation_Bose2021Opaque_opaque_lights_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_lights_compass) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `colours` of the variant "Opaque robots with lights, ASYNC, compass, rigid" is unknown.  The minimum is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Opaque robots with lights, ASYNC, compass, rigid" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end opaque_lights_compass

end pattern_formation

end Claims
