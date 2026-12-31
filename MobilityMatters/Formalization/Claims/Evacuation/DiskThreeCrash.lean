module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_three_crash` of the family `evacuation`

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

section disk_three_crash
-- Variant "Three wireless robots, one crash fault".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = crash, robots = three, speeds = equal. -/
def assumptions_disk_three_crash : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "crash"), ("robots", "three"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2017Faulty]** (role "best"), on the variant "Three wireless robots, one crash fault", under the assumptions communication = wireless, domain = disk, faults = crash, robots = three, speeds = equal: - agents, memory -, time \\approx 6.309.  Introductory and current best (Theorem 1; the best asymmetric-persistent algorithm, Lemma 3); time until the last non-faulty robot exits. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((6310 : ℝ) / 1000).
-- The survey writes the bound as an approximation (`\\approx 6.309`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Czyzowicz2017Faulty_disk_three_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_crash) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((6310 : ℝ) / 1000))

/-- **Survey lower bound [Czyzowicz2017Faulty]** on the measure `time`: at least 1+4\\pi/3 \\approx 5.188.  Bottleneck: faulty reports.   -/
-- The precondition: Theorem 3(a).
-- The precondition: three robots, at most one crash.
-- The precondition: every boundary point must be visited by two robots, so some robot explores an arc of length at least $4\\pi/3$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below (1 + ((4 * Real.pi) / 3)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, (1 + ((4 * Real.pi) / 3)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_three_crash) : Prop :=
  RNeeds M (1 + ((4 * Real.pi) / 3))

-- **Survey optimality**: the measure `time` of the variant "Three wireless robots, one crash fault" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Tight bounds for disk evacuation with one crash-faulty robot among three.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_three_crash

end evacuation

end Claims
