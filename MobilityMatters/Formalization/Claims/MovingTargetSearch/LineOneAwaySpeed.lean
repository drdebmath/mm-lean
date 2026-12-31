module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_away_speed` of the family `moving-target-search`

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

section line_one_away_speed
-- Variant "One robot, line, target moving away, speed known".

/-- The variant's assumptions, as the survey records them: direction = away, domain = line, faults = none, knowledge = speed, robots = one, speeds = equal. -/
def assumptions_line_one_away_speed : Assumptions :=
  [("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "speed"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Alpern2003Theory]** (role "best"), on the variant "One robot, line, target moving away, speed known", under the assumptions direction = away, domain = line, faults = none, knowledge = speed, robots = one, speeds = equal: - agents, memory -, time \\frac{(3+u)^2}{(1-u)^2}.  Introductory and current best, as reported by [Coleman2022Line] (Theorem 6, which writes it $1 + 8\\frac{1+u}{(1-u)^2}$) and [Jawhar2025Linear] (who cite p. 134, Equation 8.25): the zigzag of Algorithm 3 of [Coleman2022Line], which turns at distances $1, a, a^2, \\dots$ on alternate sides, with $a = 2(1+u)/(1-u)$. Not read. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Alpern2003Theory_line_one_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey lower bound [Alpern2003Theory]** on the measure `time`: at least \\frac{(3+u)^2}{(1-u)^2}.  Bottleneck: unknown distance.  At $u = 0$ it is the bound 9 of linear search. -/
-- The precondition: one robot.
-- The precondition: as reported by [Coleman2022Line] (Theorem 6) and [Jawhar2025Linear]; the book was not read.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Alpern2003Theory_line_one_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_speed) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving away, speed known" is tight.  As reported; the book of Alpern and Gal was not read. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_one_away_speed (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2))) ∧ RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2)))

-- **Open question of the survey**: Tight bounds when the robot does not know whether the target moves toward or away from the origin [Coleman2022Line].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_one_away_speed

end moving_target_search

end Claims
