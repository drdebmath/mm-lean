module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_rigid_blind` of the family `scattering`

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

section async_rigid_blind
-- Variant "Randomized, ASYNC, rigid, weak multiplicity detection, no vision needed".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, movement = rigid, multiplicity = weak, opacity = transparent. -/
def assumptions_async_rigid_blind : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("movement", "rigid"), ("multiplicity", "weak"), ("opacity", "transparent")]

/-- **Survey result [Lechine2019Asynchronous]** (role "best"), on the variant "Randomized, ASYNC, rigid, weak multiplicity detection, no vision needed", under the assumptions algorithm = randomized, body = point, faults = none, movement = rigid, multiplicity = weak, opacity = transparent: - agents, 0 colours, memory -, time O(2^{2n^2}).  Conditions the survey records for this result: blind robots: only whether another robot shares its point.  Introductory and current best (Algorithm 1, Theorems 2 and 5): a robot that shares its point moves to the $i$-th point of a fixed sequence on a circle, with probability $2^{-i}$; the bound is on the expected number of rounds. Since the robots ignore the others, the algorithm works under any visibility. -/
def obligation_Lechine2019Asynchronous_async_rigid_blind_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_rigid_blind) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => (2 ^ (2 * (M.size w ^ 2)))))

/-- **Survey optimality**: the measure `colours` of the variant "Randomized, ASYNC, rigid, weak multiplicity detection, no vision needed" is tight.  No colours. -/
def obligation_optimal_colours_async_rigid_blind (M : Model) (hassumptions : M.assumptions = assumptions_async_rigid_blind) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Randomized, ASYNC, rigid, weak multiplicity detection, no vision needed" is unknown.  No lower bound; the bound is exponential.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a polynomial bound on the expected time of blind rigid ASYNC scattering in the plane?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async_rigid_blind

end scattering

end Claims
