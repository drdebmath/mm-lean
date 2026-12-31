module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_three_emerging` of the family `linear-search`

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

section line_three_emerging
-- Variant "Three wireless robots on a line, target emerging at an unknown time".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, emergence = emerges, faults = none, goal = evacuation, robots = three, speeds = equal. -/
def assumptions_line_three_emerging : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("emergence", "emerges"), ("faults", "none"), ("goal", "evacuation"), ("robots", "three"), ("speeds", "equal")]

/-- **Survey result [Georgiou2026Emerging]** (role "best"), on the variant "Three wireless robots on a line, target emerging at an unknown time", under the assumptions communication = wireless, domain = line, emergence = emerges, faults = none, goal = evacuation, robots = three, speeds = equal: - agents, memory -, time 868089/200000 = 4.340445.  Introductory and current best (Theorems 7 and 9): one robot follows the zig-zag of the one-robot setting; each of the other two keeps to one half-line and, between consecutive distances $b^{2i}$ and $b^{2i+2}$, turns at three outer and two inner points (three peaks). Other parameters give emergence-aware ratio $4010599/1000000 = 4.010599$; the two bounds come from different choices. With one outer point per trip (Theorem 8) the ratios are only $\\approx 4.770597$ and $\\approx 4.475300$, above the two-robot lower bounds. -/
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `868089/200000 = 4.340445` is read as
-- `868089/200000`: [Georgiou2026Emerging] Theorem 9 (arXiv v1): the fully-informed ratio
-- is at most 868089/200000; the decimal 4.340445 is the same number.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most (868089 / 200000).
def obligation_Georgiou2026Emerging_line_three_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_three_emerging) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (868089 / 200000))

/-- **Survey lower bound [Georgiou2026Emerging]** on the measure `time`: at least \\approx 3.2823.  Bottleneck: unknown emergence time.   -/
-- The precondition: Theorem 10.
-- The precondition: any deterministic algorithm.
-- The precondition: the root in $(3,4)$ of $\\alpha^3-\\alpha^2+5\\alpha-41=0$, proved without computer: targets emerging at time $0$ force two robots far out on opposite sides, and two targets with the same late emergence time cannot both be visited in time by the third robot.
-- The precondition: fully-informed ratio; $\\approx 3.1014$, the root in $(3, 7/2)$ of $\\alpha^3-2\\alpha^2+4\\alpha-23=0$, for the emergence-aware ratio.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((32822 : ℝ) / 10000).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((32822 : ℝ) / 10000) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
-- The survey writes the bound as an approximation (`\\approx 3.2823`), so the value
-- is rounded **down** at the last digit -- the direction that keeps the
-- statement true of the paper's own value; the survey's value is in
-- the text above.
def obligation_lb_Georgiou2026Emerging_line_three_emerging_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_three_emerging) : Prop :=
  RNeeds M ((32822 : ℝ) / 10000)

-- **Survey optimality**: the measure `time` of the variant "Three wireless robots on a line, target emerging at an unknown time" is gap.  Constant gap: $4.340445$ against $\\approx 3.2823$ (fully-informed) and $4.010599$ against $\\approx 3.1014$ (emergence-aware).
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $\\approx 3.2823$ and $4.340445$ (fully-informed) and between $\\approx 3.1014$ and $4.010599$ (emergence-aware) [Georgiou2026Emerging].
-- Not stated (survey batch of 18 Nov 2026).  "Close the gap" asks for the optimal ratio, which
-- is not one proposition; the two recorded bounds are the result and lower-bound rows of the
-- variant.

-- **Open question of the survey**: Does every further robot lower the optimal ratio, for every $k \\ge 3$, and how does the ratio behave as $k$ grows? Georgiou, Jones and Krupsky conjecture a strict decrease [Georgiou2026Emerging].
-- Not stated (survey batch of 18 Nov 2026).  The question is about every team k >= 3, outside
-- this three-robot variant, and about the behaviour of the optimal ratio as k grows; the family
-- has no variant for general k with an emerging target.

end line_three_emerging

end linear_search

end Claims
