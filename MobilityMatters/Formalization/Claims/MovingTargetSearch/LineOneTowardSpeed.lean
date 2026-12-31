module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_toward_speed` of the family `moving-target-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MovingTargetSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace moving_target_search
-- The survey's problem `moving-target-search`: Search for a moving target
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_one_toward_speed
-- Variant "One robot, line, target moving toward the origin, speed known".

/-- The variant's assumptions, as the survey records them: direction = toward, domain = line, faults = none, knowledge = speed, robots = one, speeds = equal. -/
def assumptions_line_one_toward_speed : Assumptions :=
  [("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "speed"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "best"), on the variant "One robot, line, target moving toward the origin, speed known", under the assumptions direction = toward, domain = line, faults = none, knowledge = speed, robots = one, speeds = equal: - agents, memory -, time 1+\\frac1u\\ (u \\ge \\tfrac13),\\ \\frac{(3-u)^2}{(1+u)^2}\\ (u < \\tfrac13).  Introductory and current best (Algorithm 4, Theorem 8): wait at the origin if $u \\ge 1/3$; otherwise zigzag, turning at distances $1, a, a^2, \\dots$ on alternate sides with $a = 2(1-u)/(1+u)$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2022Line_line_one_toward_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam .targetSpeed w) < ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) then (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)) else ((((3 : ℝ) - (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) + (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least 1+\\frac1u\\ (u \\ge \\tfrac13),\\ \\frac{(3-u)^2}{(1+u)^2}\\ (u < \\tfrac13).  Bottleneck: unknown distance.  Theorem 9; the paper writes $1 + 8\\frac{1-u}{(1+u)^2}$ for $u < 1/3$. -/
-- The precondition: any strategy: the adversary takes the limit $\\beta$ of the ratio of time to distance from the origin along the robot's trajectory and places the target on the side the robot is not on, just beyond what the robot can have reached (Theorem 9, with techniques of an unpublished manuscript of Killick).
-- The precondition: a contracting strategy, which never goes beyond some distance on one side, cannot beat $1 + 1/u$ (Theorem 7).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Coleman2022Line_line_one_toward_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_speed) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun w => ((M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam .targetSpeed w) < ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) then (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)) else ((((3 : ℝ) - (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) + (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving toward the origin, speed known" is tight.  Exact for every $u$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_one_toward_speed (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam .targetSpeed w) < ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) then (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)) else ((((3 : ℝ) - (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) + (M.realParam .targetSpeed w)) ^ 2))) ∧ RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun w => ((M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam .targetSpeed w) < ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)) then (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)) else ((((3 : ℝ) - (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) + (M.realParam .targetSpeed w)) ^ 2)))

end line_one_toward_speed

end moving_target_search

end Claims
