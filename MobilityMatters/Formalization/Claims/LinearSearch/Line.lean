module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line` of the family `linear-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LinearSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace linear_search
-- The survey's problem `linear-search`: Linear search (cow path)
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line
-- Variant "One robot on a line".

/-- The variant's assumptions, as the survey records them: domain = line, emergence = present, faults = none, goal = search, robots = one, speeds = equal. -/
def assumptions_line : Assumptions :=
  [("domain", "line"), ("emergence", "present"), ("faults", "none"), ("goal", "search"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [BaezaYates1993Searching]** (role "best"), on the variant "One robot on a line", under the assumptions domain = line, emergence = present, faults = none, goal = search, robots = one, speeds = equal: - agents, memory -, time 9.  Introductory (in the competitive formulation) and current best: linear spiral search (turning points $2^i$) walks at most $9d$ steps; there are algorithms with $9d - \\Theta((\\log d)^i)$ steps for any $i$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 9.
def obligation_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (9))

/-- **Survey lower bound [BaezaYates1993Searching]** on the measure `time`: at least 9.  Bottleneck: unknown distance.  Theorem 2.1 of [BaezaYates1993Searching]. Also due to [Beck1964Linear] in the original formulation. -/
-- The precondition: deterministic.
-- The precondition: target at an unknown integer distance $d$ on an unknown side.
-- The precondition: ratio up to lower-order terms in $d$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 9.
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, 9 - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RNeeds M (9)

/-- **Survey optimality**: the measure `time` of the variant "One robot on a line" is tight.  Exactly 9. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (9)) ∧ RNeeds M (9)

end line

end linear_search

end Claims
