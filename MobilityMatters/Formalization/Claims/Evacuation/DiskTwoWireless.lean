module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_two_wireless` of the family `evacuation`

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

section disk_two_wireless
-- Variant "Two wireless robots, disk".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, robots = two, speeds = equal. -/
def assumptions_disk_two_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2014Evacuating]** (role "best"), on the variant "Two wireless robots, disk", under the assumptions communication = wireless, domain = disk, faults = none, robots = two, speeds = equal: - agents, memory -, time 1+2\\pi/3+\\sqrt{3}.  Introductory and current best. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
def obligation_Czyzowicz2014Evacuating_disk_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least 1+2\\pi/3+\\sqrt{3}.  Bottleneck: unknown exit.   -/
-- The precondition: deterministic.
-- The precondition: start at the centre.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  RNeeds M ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3))

/-- **Survey optimality**: the measure `time` of the variant "Two wireless robots, disk" is tight.  $\\approx 4.826$, exact. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
def obligation_optimal_time_disk_two_wireless (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3))) ∧ RNeeds M ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3))

end disk_two_wireless

end evacuation

end Claims
