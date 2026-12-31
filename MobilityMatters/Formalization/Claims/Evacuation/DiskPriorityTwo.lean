module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_priority_two` of the family `evacuation`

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

section disk_priority_two
-- Variant "Disk, priority evacuation, queen and two servants".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, goal = queen, robots = three. -/
def assumptions_disk_priority_two : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("goal", "queen"), ("robots", "three")]

/-- **Survey result [Czyzowicz2018GodSaveQueen]** (role "best"), on the variant "Disk, priority evacuation, queen and two servants", under the assumptions communication = wireless, domain = disk, faults = none, goal = queen, robots = three: - agents, memory -, time \\approx 3.8327.  Introductory and current best (Theorem 10). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((38328 : ℝ) / 10000).
-- The survey writes the bound as an approximation (`\\approx 3.8327`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Czyzowicz2018GodSaveQueen_disk_priority_two_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority_two) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((38328 : ℝ) / 10000))

/-- **Survey lower bound [Czyzowicz2018GodSaveQueen]** on the measure `time`: at least \\approx 3.6307.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 19.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((36306 : ℝ) / 10000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((36306 : ℝ) / 10000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 3.6307`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Czyzowicz2018GodSaveQueen_disk_priority_two_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority_two) : Prop :=
  RNeeds M ((36306 : ℝ) / 10000)

-- **Survey optimality**: the measure `time` of the variant "Disk, priority evacuation, queen and two servants" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end disk_priority_two

end evacuation

end Claims
