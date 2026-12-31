module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fsync` of the family `gathering`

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

section fsync
-- Variant "FSYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = fsync, visibility = unlimited. -/
def assumptions_fsync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "fsync"), ("visibility", "unlimited")]

/-- **Survey result [Balabonski2018Synchronous]** (role "best"), on the variant "FSYNC, no multiplicity detection", under the assumptions body = point, faults = none, opacity = transparent, scheduler = fsync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best: a variant of the centre-of-gravity algorithm of Cohen and Peleg, which needed multiplicity detection because non-rigid moves can make robots meet early; the proof follows theirs and is certified in the Coq proof assistant (Pactole library). The question was open before. -/
def obligation_Balabonski2018Synchronous_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "FSYNC, no multiplicity detection" is tight.  No colours. -/
def obligation_optimal_colours_fsync (M : Model) (hassumptions : M.assumptions = assumptions_fsync) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "FSYNC, no multiplicity detection" is unknown.  Only solvability is certified; time is not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fsync

end gathering

end Claims
