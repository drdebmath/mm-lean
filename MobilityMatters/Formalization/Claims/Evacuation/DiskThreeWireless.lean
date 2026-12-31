module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_three_wireless` of the family `evacuation`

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

section disk_three_wireless
-- Variant "Three wireless robots, disk".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, robots = three, speeds = equal. -/
def assumptions_disk_three_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("robots", "three"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2014Evacuating]** (role "best"), on the variant "Three wireless robots, disk", under the assumptions communication = wireless, domain = disk, faults = none, robots = three, speeds = equal: - agents, memory -, time < 4.22.  Introductory and current best. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((422 : ℝ) / 100).
def obligation_Czyzowicz2014Evacuating_disk_three_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((422 : ℝ) / 100))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least \\approx 4.159.  Bottleneck: unknown exit.   -/
-- The precondition: three robots, wireless.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((4158 : ℝ) / 1000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((4158 : ℝ) / 1000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 4.159`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_wireless) : Prop :=
  RNeeds M ((4158 : ℝ) / 1000)

-- **Survey optimality**: the measure `time` of the variant "Three wireless robots, disk" is gap.  A small constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Find the optimal evacuation time for three wireless robots.
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end disk_three_wireless

end evacuation

end Claims
