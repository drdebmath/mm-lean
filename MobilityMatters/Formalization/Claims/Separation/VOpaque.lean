module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `v_opaque` of the family `separation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Separation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace separation
-- The survey's problem `separation`: Separation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section v_opaque
-- Variant "Opaque robots, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, scheduler = ssync, visibility = unlimited. -/
def assumptions_v_opaque : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Pyati2026Separation]** (role "best"), on the variant "Opaque robots, SSYNC", under the assumptions body = point, faults = none, frames = one-axis, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time O(n).  Collision-free; robots do not know $n$. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Pyati2026Separation_v_opaque_0 (M : Model) (hassumptions : M.assumptions = assumptions_v_opaque) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => M.size w))

-- **Survey optimality**: the measure `colours` of the variant "Opaque robots, SSYNC" is tight.  —
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Opaque robots, SSYNC" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end v_opaque

end separation

end Claims
