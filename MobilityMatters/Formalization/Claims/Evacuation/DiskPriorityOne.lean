module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_priority_one` of the family `evacuation`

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

section disk_priority_one
-- Variant "Disk, priority evacuation, queen and one servant".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, goal = queen, robots = two. -/
def assumptions_disk_priority_one : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("goal", "queen"), ("robots", "two")]

/-- **Survey result [Czyzowicz2018GodSaveQueen]** (role "introductory"), on the variant "Disk, priority evacuation, queen and one servant", under the assumptions communication = wireless, domain = disk, faults = none, goal = queen, robots = two: - agents, memory -, time \\approx 4.81854.  Theorem 8; also the first lower bound, about $4.3896$ (Theorem 17). -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((481855 : ℝ) / 100000).
-- The survey writes the bound as an approximation (`\\approx 4.81854`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority_one) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((481855 : ℝ) / 100000))

/-- **Survey result [Georgiou2025WeightedDisk]** (role "best"), on the variant "Disk, priority evacuation, queen and one servant", under the assumptions communication = wireless, domain = disk, faults = none, goal = queen, robots = two: - agents, memory -, time \\approx 4.81854.  Same algorithm, with the improved lower bound. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((481855 : ℝ) / 100000).
-- The survey writes the bound as an approximation (`\\approx 4.81854`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Georgiou2025WeightedDisk_disk_priority_one_1 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority_one) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((481855 : ℝ) / 100000))

/-- **Survey lower bound [Georgiou2025WeightedDisk]** on the measure `time`: at least \\approx 4.56798.  Bottleneck: unknown exit.   -/
-- The precondition: Theorem 1.
-- The precondition: a linear-programming relaxation over polygon instances.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((456797 : ℝ) / 100000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((456797 : ℝ) / 100000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 4.56798`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority_one) : Prop :=
  RNeeds M ((456797 : ℝ) / 100000)

-- **Survey optimality**: the measure `time` of the variant "Disk, priority evacuation, queen and one servant" is gap.  About $4.819$ against $4.568$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $4.568$ and $4.819$ [Georgiou2025WeightedDisk].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_priority_one

end evacuation

end Claims
