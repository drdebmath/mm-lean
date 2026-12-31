module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_one_axis` of the family `near-gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/NearGathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace near_gathering
-- The survey's problem `near-gathering`: Near-gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async_one_axis
-- Variant "ASYNC, limited visibility, one common axis".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, opacity = transparent. -/
def assumptions_async_one_axis : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("opacity", "transparent")]

/-- **Survey result [Pagli2015Near]** (role "best"), on the variant "ASYNC, limited visibility, one common axis", under the assumptions body = point, faults = none, frames = one-axis, opacity = transparent: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best; collision-free with termination. -/
def obligation_Pagli2015Near_async_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_one_axis) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC, limited visibility, one common axis" is tight.  No colours. -/
def obligation_optimal_colours_async_one_axis (M : Model) (hassumptions : M.assumptions = assumptions_async_one_axis) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "ASYNC, limited visibility, one common axis" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Pagli, Prencipe and Viglietta conjecture that near-gathering is impossible without agreement on one axis.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async_one_axis

end near_gathering

end Claims
