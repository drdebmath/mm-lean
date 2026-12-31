module

public import MobilityMatters.Formalization.Framework.RealPerValue

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_weighted_wireless` of the family `evacuation`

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

section line_weighted_wireless
-- Variant "Line, weighted evacuation of two wireless robots".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, faults = none, goal = weighted, robots = two, speeds = equal. -/
def assumptions_line_weighted_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("faults", "none"), ("goal", "weighted"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Georgiou2023WeightedLine]** (role "best"), on the variant "Line, weighted evacuation of two wireless robots", under the assumptions communication = wireless, domain = line, faults = none, goal = weighted, robots = two, speeds = equal: - agents, memory -, time 1+\\sqrt{2w/(1+w)}.  Introductory and current best (Theorems 3.1, 3.2). Without the identities, robots walking apart at unit speed achieve $1+2w/(1+w)$ (Theorem 5.1). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the weight `w` of the heavy robot (`M.realParam .weight w`).
-- The claim is read **one value of `W` at a time** (reviewed `per_value`):
-- for every value in the source's range, one algorithm meets the bound on the
-- admitted instances of that value; the algorithm may read the value, as the
-- source's does.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2023WeightedLine_line_weighted_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam .weight w) = W) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (M.realParam .weight w)) / ((1 : ℝ) + (M.realParam .weight w)))))

/-- **Survey lower bound [Georgiou2023WeightedLine]** on the measure `time`: at least 1+\\sqrt{2w/(1+w)}.  Bottleneck: unknown distance.   -/
-- The precondition: Theorem 3.6.
-- The precondition: identities and $w$ known.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the weight `w` of the heavy robot (`M.realParam .weight w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam .weight w)) (fun _ => True) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (M.realParam .weight w)) / ((1 : ℝ) + (M.realParam .weight w)))))

/-- **Survey lower bound [Georgiou2023WeightedLine]** on the measure `time`, one weight at a time: at least 1+\\sqrt{2w/(1+w)} for the algorithms that know `w`.  Bottleneck: unknown distance. -/
-- Reviewed verbatim row (hub task 93; the preview
-- `Formalization/Previews/Evacuation/LineWeightedPerWeight.lean`).  Source:
-- [Georgiou2023WeightedLine] Theorem 3.6, p.7 (with Theorem 3.1, p.5): every algorithm for
-- `GS_w^wireless` has competitive ratio at least `1 + √(2w/(1+w))`; `w ≥ 1` is a known
-- parameter of the problem, the robots have identities (robot `1` is the heavy one).
-- Reading: the bound for the algorithms that solve the slice `w = W` (`RNeedsOn`, a
-- supremum), for each `W ≥ 1`: the model's measure is the strategy's constant `alg.T`, and
-- under the `RNeedsAt` row above one algorithm solves every weight, which bounds only the
-- supremum over the weight.  The `RNeedsAt` row stays, unchanged.
def obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W →
    RNeedsOn M (fun w => M.realParam .weight w = W)
      (fun _ => 1 + Real.sqrt (2 * W / (1 + W)))

/-- **Survey optimality**: the measure `time` of the variant "Line, weighted evacuation of two wireless robots" is tight.  Exact for every $w \\ge 1$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_weighted_wireless (M : Model) (hassumptions : M.assumptions = assumptions_line_weighted_wireless) : Prop :=
  (∀ W : ℝ, 1 ≤ W → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam .weight w) = W) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (M.realParam .weight w)) / ((1 : ℝ) + (M.realParam .weight w)))))) ∧ RNeedsAt M (fun w => (M.realParam .weight w)) (fun _ => True) (fun w => (1 : ℝ) + Real.sqrt ((((2 : ℝ) * (M.realParam .weight w)) / ((1 : ℝ) + (M.realParam .weight w)))))

-- **Open question of the survey**: Weighted evacuation with more than two robots [Georgiou2023WeightedLine].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end line_weighted_wireless

end evacuation

end Claims
