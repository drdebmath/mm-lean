module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_centroid_two_wireless` of the family `evacuation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Evacuation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace evacuation
-- The survey's problem `evacuation`: Evacuation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section triangle_centroid_two_wireless
-- Variant "Triangle, two wireless robots at the centroid".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = triangle, faults = none, robots = two, speeds = equal. -/
def assumptions_triangle_centroid_two_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "triangle"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "best"), on the variant "Triangle, two wireless robots at the centroid", under the assumptions communication = wireless, domain = triangle, faults = none, robots = two, speeds = equal: - agents, memory -, time 3/2+\\sqrt3/6.  Introductory and current best (Theorem 2: from an interior point at distance $y$ from the nearest midpoint of a side, $3/2+y$ is tight). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((3 / 2) + (Real.sqrt (3) / 6)).
def obligation_Czyzowicz2015Wireless_triangle_centroid_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_centroid_two_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((3 / 2) + (Real.sqrt (3) / 6)))

/-- **Survey lower bound [Czyzowicz2015Wireless]** on the measure `time`: at least 3/2+\\sqrt3/6.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 2 with the start at the centroid, at distance $\\sqrt3/6$ from the midpoints of the sides.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((3 / 2) + (Real.sqrt (3) / 6)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((3 / 2) + (Real.sqrt (3) / 6)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2015Wireless_triangle_centroid_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_centroid_two_wireless) : Prop :=
  RNeeds M ((3 / 2) + (Real.sqrt (3) / 6))

/-- **Survey optimality**: the measure `time` of the variant "Triangle, two wireless robots at the centroid" is tight.  Exact. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_triangle_centroid_two_wireless (M : Model) (hassumptions : M.assumptions = assumptions_triangle_centroid_two_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact ((3 / 2) + (Real.sqrt (3) / 6))) ∧ RNeeds M ((3 / 2) + (Real.sqrt (3) / 6))

end triangle_centroid_two_wireless

end evacuation

end Claims
