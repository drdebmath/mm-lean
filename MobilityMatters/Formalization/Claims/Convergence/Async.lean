module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `convergence`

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

section async
-- Variant "ASYNC, unlimited visibility".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Cohen2005Gravitational]** (role "best"), on the variant "ASYNC, unlimited visibility", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best for ASYNC; also tolerates crash faults (the exact bound on $f$ was not checked). -/
def obligation_Cohen2005Gravitational_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC, unlimited visibility" is tight.  No colours. -/
def obligation_optimal_colours_async (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "ASYNC, unlimited visibility" is unknown.  See the notes for convergence-time results.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end async

end convergence

end Claims
