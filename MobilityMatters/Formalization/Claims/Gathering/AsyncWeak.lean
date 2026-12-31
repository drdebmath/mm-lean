module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_weak` of the family `gathering`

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

section async_weak
-- Variant "ASYNC with weak multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, multiplicity = weak, opacity = transparent, team = three-plus, visibility = unlimited. -/
def assumptions_async_weak : Assumptions :=
  [("body", "point"), ("faults", "none"), ("multiplicity", "weak"), ("opacity", "transparent"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Cieliebak2012Gathering]** (role "best"), on the variant "ASYNC with weak multiplicity detection", under the assumptions body = point, faults = none, multiplicity = weak, opacity = transparent, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best: solvable \"for any $n > 2$ and any initial configuration\", with non-rigid moves and weak multiplicity detection (a robot sees \"none, one, or more than one\" robot at a point). Theorem 5.36 covers $n \\ge 5$; for $n = 3, 4$ the paper relies on earlier work of Cieliebak and Prencipe (SIROCCO 2002). -/
def obligation_Cieliebak2012Gathering_async_weak_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_weak) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC with weak multiplicity detection" is tight.  No colours. -/
def obligation_optimal_colours_async_weak (M : Model) (hassumptions : M.assumptions = assumptions_async_weak) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "ASYNC with weak multiplicity detection" is unknown.  No epoch bound is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many epochs does oblivious ASYNC gathering with weak multiplicity detection need?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async_weak

end gathering

end Claims
