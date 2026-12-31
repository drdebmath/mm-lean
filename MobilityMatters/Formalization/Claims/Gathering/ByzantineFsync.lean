module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine_fsync` of the family `gathering`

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

section byzantine_fsync
-- Variant "Byzantine faults, FSYNC".

/-- The variant's assumptions, as the survey records them: body = point, opacity = transparent, scheduler = fsync, team = three-plus, visibility = unlimited. -/
def assumptions_byzantine_fsync : Assumptions :=
  [("body", "point"), ("opacity", "transparent"), ("scheduler", "fsync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Agmon2006Fault]** (role "best"), on the variant "Byzantine faults, FSYNC", under the assumptions body = point, opacity = transparent, scheduler = fsync, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 3f+1$; common chirality; a Look returns a multiset (multiplicities are seen).  Introductory and current best (Theorem 5.10, with $n \\ge 3f+1$); $n=3$ tolerates $f=1$ (Theorem 5.3). Checked against the full text. -/
def obligation_Agmon2006Fault_byzantine_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Byzantine faults, FSYNC" is tight.  No colours. -/
def obligation_optimal_colours_byzantine_fsync (M : Model) (hassumptions : M.assumptions = assumptions_byzantine_fsync) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Byzantine faults, FSYNC" is unknown.  Whether $3f+1$ is necessary is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end byzantine_fsync

end gathering

end Claims
