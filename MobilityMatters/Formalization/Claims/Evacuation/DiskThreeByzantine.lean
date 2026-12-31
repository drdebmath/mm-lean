module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_three_byzantine` of the family `evacuation`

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

section disk_three_byzantine
-- Variant "Three wireless robots, one Byzantine".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, robots = three, speeds = equal. -/
def assumptions_disk_three_byzantine : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("robots", "three"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2017Faulty]** (role "best"), on the variant "Three wireless robots, one Byzantine", under the assumptions communication = wireless, domain = disk, robots = three, speeds = equal: - agents, memory -, time 1+4\\pi/3+\\sqrt3 \\approx 6.921.  Introductory and current best (Theorem 2). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((1 + ((4 * Real.pi) / 3)) + Real.sqrt (3)).
def obligation_Czyzowicz2017Faulty_disk_three_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_byzantine) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + ((4 * Real.pi) / 3)) + Real.sqrt (3)))

/-- **Survey lower bound [Czyzowicz2017Faulty]** on the measure `time`: at least \\approx 5.948.  Bottleneck: indistinguishable Byzantine agents.   -/
-- The precondition: Theorem 3(b).
-- The precondition: three robots, at most one Byzantine.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((5947 : ℝ) / 1000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((5947 : ℝ) / 1000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 5.948`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Czyzowicz2017Faulty_disk_three_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_byzantine) : Prop :=
  RNeeds M ((5947 : ℝ) / 1000)

-- **Survey optimality**: the measure `time` of the variant "Three wireless robots, one Byzantine" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end disk_three_byzantine

end evacuation

end Claims
