module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section crash
-- Variant "Lights, one crash, SSYNC, rigid, compass".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, frames = compass, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited. -/
def assumptions_crash : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("frames", "compass"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Aljohani2018Faults]** (role "best"), on the variant "Lights, one crash, SSYNC, rigid, compass", under the assumptions body = point, faults = crash, frames = compass, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Introductory and current best; one crash fault. -/
-- The source's team restriction is part of the covered team class.
def obligation_Aljohani2018Faults_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Lights, one crash, SSYNC, rigid, compass" is tight.  $\\Theta(1)$. -/
-- The survey records the constant order only.  Upper half: [Aljohani2018Faults], Theorem 1.1,
-- p. 33 (N ≥ 3 robots, one crash fault, SSYNC, 3 colours; no time bound).  The survey records
-- no colour lower bound for the variant; the lower half of a `Θ(1)` (at least one colour) is a
-- count, not an impossibility, and is not stated.  The exact minimum (at most 3) is open.
-- The statement is the conjunction of: `obligation_Aljohani2018Faults_crash_0`.
def obligation_optimal_colours_crash (M : Model) (hassumptions : M.assumptions = assumptions_crash) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Lights, one crash, SSYNC, rigid, compass" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Tolerating three or more crashes, and using 2 colours [Aljohani2018Faults].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end crash

end mutual_visibility

end Claims
