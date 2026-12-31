module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_ssync` of the family `convergence`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Convergence.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace convergence
-- The survey's problem `convergence`: Convergence
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section limited_ssync
-- Variant "Limited visibility, SSYNC, rigid moves".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, movement = rigid, opacity = transparent, scheduler = ssync. -/
def assumptions_limited_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "ssync")]

/-- **Survey result [Ando1999Convergence]** (role "best"), on the variant "Limited visibility, SSYNC, rigid moves", under the assumptions body = point, faults = none, movement = rigid, opacity = transparent, scheduler = ssync: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: each connected component of the initial visibility graph converges to its own point; each move reaches its computed destination, at most a small constant away; $V$ known (the algorithm keeps visible robots within distance $V$).  Introductory and current best (Theorem 1). -/
def obligation_Ando1999Convergence_limited_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_ssync) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility, SSYNC, rigid moves" is tight.  No colours. -/
def obligation_optimal_colours_limited_ssync (M : Model) (hassumptions : M.assumptions = assumptions_limited_ssync) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Limited visibility, SSYNC, rigid moves" is unknown.  Time not analysed here.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end limited_ssync

end convergence

end Claims
