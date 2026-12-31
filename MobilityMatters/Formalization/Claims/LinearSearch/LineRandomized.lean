module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_randomized` of the family `linear-search`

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

section line_randomized
-- Variant "One randomized robot on a line".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, domain = line, emergence = present, faults = none, goal = search, robots = one, speeds = equal. -/
def assumptions_line_randomized : Assumptions :=
  [("algorithm", "randomized"), ("domain", "line"), ("emergence", "present"), ("faults", "none"), ("goal", "search"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Kao1996Randomized]** (role "best"), on the variant "One randomized robot on a line", under the assumptions algorithm = randomized, domain = line, emergence = present, faults = none, goal = search, robots = one, speeds = equal: - agents, memory -, time \\approx 4.5911.  Introductory and current best (SmartCow): randomness only in a random permutation of the paths and a random initial distance; ratio $\\approx 4.5911$ on the line, and about $3.088\\,m + o(m)$ on $m$ rays. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((45912 : ℝ) / 10000).
-- The survey writes the bound as an approximation (`\\approx 4.5911`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Kao1996Randomized_line_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((45912 : ℝ) / 10000))

/-- **Survey lower bound [Kao1996Randomized]** on the measure `time`: at least \\approx 4.5911.  Bottleneck: unknown distance.  Theorem 4.1 of [Kao1996Randomized]. -/
-- The precondition: expected competitive ratio.
-- The precondition: any randomized algorithm.
-- The precondition: goal position fixed in advance (oblivious adversary).
-- The precondition: two paths (the line).
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((45910 : ℝ) / 10000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((45910 : ℝ) / 10000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 4.5911`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Kao1996Randomized_line_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  RNeeds M ((45910 : ℝ) / 10000)

/-- **Survey optimality**: the measure `time` of the variant "One randomized robot on a line" is tight.  Optimal among randomized algorithms. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_line_randomized (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((45912 : ℝ) / 10000)) ∧ RNeeds M ((45910 : ℝ) / 10000)

end line_randomized

end linear_search

end Claims
