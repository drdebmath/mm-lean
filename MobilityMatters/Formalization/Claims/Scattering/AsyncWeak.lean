module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_weak` of the family `scattering`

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

section async_weak
-- Variant "Randomized, ASYNC, weak multiplicity detection".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, multiplicity = weak, opacity = transparent, visibility = unlimited. -/
def assumptions_async_weak : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("multiplicity", "weak"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Lechine2019Asynchronous]** (role "best"), on the variant "Randomized, ASYNC, weak multiplicity detection", under the assumptions algorithm = randomized, body = point, faults = none, multiplicity = weak, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: each robot only needs to know whether another robot shares its point.  Introductory and current best (Algorithm 3, Theorem 4): a robot that shares its point moves in a random direction chosen from a sequence; the robots need not share a chirality or know $n$. The paper's non-rigid moves may stop anywhere on the way, a stronger adversary than here. -/
def obligation_Lechine2019Asynchronous_async_weak_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_weak) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Randomized, ASYNC, weak multiplicity detection" is tight.  No colours. -/
def obligation_optimal_colours_async_weak (M : Model) (hassumptions : M.assumptions = assumptions_async_weak) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Randomized, ASYNC, weak multiplicity detection" is unknown.  Only solvability is known for this algorithm.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Bound the expected time of ASYNC scattering with weak multiplicity detection.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async_weak

end scattering

end Claims
