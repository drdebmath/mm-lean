module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync` of the family `uniform-circle-formation`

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

section ssync
-- Variant "SSYNC, oblivious".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Dieudonne2008Circle]** (role "introductory"), on the variant "SSYNC, oblivious", under the assumptions body = point, faults = none, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 5$.  Concentric circles; first deterministic solution. -/
-- Restated by design (hub task 323, coordinator ruling of 23 Nov 2026, CHANGED_BY_DESIGN): the
-- covered class is the team class of [Dieudonne2008Circle] Theorem 16 (p.10, arXiv cs/0607060v1):
-- n ≥ 3 and n ∉ {4, 6, 8}; the cases 4, 6, 8 are left open (§5 p.14).  The survey's "n ≥ 5"
-- admits 6 and 8, which the paper does not prove, and drops 3.  Every team n ≥ 3 stays covered
-- by `obligation_optimal_colours_ssync`: [Flocchini2017Uniform], which defers n = 4 to
-- [Mamino2016Square] (p.2); one program that dispatches on n covers every n ≥ 3.
def obligation_Dieudonne2008Circle_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync) : Prop :=
  ClaimTOn M (fun w => M.team w ≠ 4 ∧ M.team w ≠ 6 ∧ M.team w ≠ 8) (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "SSYNC, oblivious" is tight.  No colours. -/
def obligation_optimal_colours_ssync (M : Model) (hassumptions : M.assumptions = assumptions_ssync) : Prop :=
  ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))

-- **Survey optimality**: the measure `time` of the variant "SSYNC, oblivious" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ssync

end uniform_circle_formation

end Claims
