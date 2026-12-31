module

public import MobilityMatters.Formalization.Framework.RealNotBigO

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_away_distance` of the family `moving-target-search`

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

section line_one_away_distance
-- Variant "One robot, line, target moving away, $d$ known".

/-- The variant's assumptions, as the survey records them: direction = away, domain = line, faults = none, knowledge = distance, robots = one, speeds = equal. -/
def assumptions_line_one_away_distance : Assumptions :=
  [("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "distance"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "introductory"), on the variant "One robot, line, target moving away, $d$ known", under the assumptions direction = away, domain = line, faults = none, knowledge = distance, robots = one, speeds = equal: - agents, memory -, time 5\\ (u \\le \\tfrac12),\\ 1+\\frac{16\\log^2\\frac{1}{1-u}}{(1-u)^4}\\ (u > \\tfrac12).  Introductory (Algorithm 5, Theorem 12, with Lemmas 10 and 11; logarithms to base 2): in round $i$ the robot guesses the speed $1 - 2^{-2^i}$, goes on alternate sides far enough to catch such a target, and returns to the origin. Better than [Coleman2024Linear] for $u \\le 1/2$ (5 against 9). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2022Line_line_one_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_distance) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≤ ((1 : ℝ) / (2 : ℝ)) ∨ (M.realParam .targetSpeed w) > ((1 : ℝ) / (2 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≤ ((1 : ℝ) / (2 : ℝ)) then (5 : ℝ) else (1 : ℝ) + (((16 : ℝ) * (Real.logb 2 (((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ 2)) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 4)))

/-- **Survey result [Coleman2024Linear]** (role "best"), on the variant "One robot, line, target moving away, $d$ known", under the assumptions direction = away, domain = line, faults = none, knowledge = distance, robots = one, speeds = equal: - agents, memory -, time 9\\ (u \\le \\tfrac34),\\ 56.18\\,(1-u)^{-4+(\\log_2\\log_2\\frac{1}{1-u})^{-2}}\\ (u > \\tfrac34).  Current best for $u > 1/2$ (Algorithm 1, Theorem 2): a zigzag strategy that guesses a larger speed on each trip, goes far enough to catch a target of that speed, and returns to the origin; the guesses grow faster than in [Coleman2022Line]. The paper writes $v$ for the speed and $u$ for the evasiveness $1/(1-v)$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2024Linear_line_one_away_distance_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_distance) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≤ ((3 : ℝ) / (4 : ℝ)) ∨ (M.realParam .targetSpeed w) > ((3 : ℝ) / (4 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≤ ((3 : ℝ) / (4 : ℝ)) then (9 : ℝ) else (((5618 : ℝ) / 100) * (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ (((-(4 : ℝ)) + (Real.logb 2 (Real.logb 2 (((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) ^ ((-(2 : ℝ)) : ℝ))) : ℝ))))

/-- **Survey lower bound [Coleman2024Linear]** on the measure `time`: at least \\text{not } O\\big((1-u)^{-4+\\varepsilon}\\big).  Bottleneck: unknown speed.   -/
-- The precondition: for every constant $\\varepsilon > 0$ (Theorem 1).
-- The precondition: every strategy; zigzag strategies that return to the origin after each trip are no worse.
-- The precondition: adapts the argument of Beck and Newman for linear search.
-- Reviewed verbatim row (hub task 65; preview `Previews/MovingTargetSearch/LineOneAwayNotBigO.lean`).
-- Source: [Coleman2024Linear] (arXiv 2404.14300v2) Theorem 1, p.5 (announced in Sec 1.3, p.4):
-- "In the case where initial distance d is known but speed v is unknown, no strategy A can
-- satisfy CR_A(u) in O(u^{4-ε}), for any constant ε > 0".
-- Reading (hub task 65, APPROVAL #65): the cost is the strategy's claimed ratio `T w`, which
-- every solving strategy makes at least its competitive ratio, so a lower bound on it is one on
-- `CR_A`.  The survey's `(1-u)^{-4+ε}` is the paper's `u^{4-ε}` with the paper's evasiveness
-- `u = 1/(1-v)`: `g X = X ^ (4 - ε)` (real power) at `x w = 1 / (1 - u)`.  The fixed parameter is
-- the initial distance `d`; the adversary chooses the side inside the `d`-fibre; the domain is
-- every instance; `ε` ranges over every positive real.  The solving hypothesis is satisfiable:
-- the upper row `obligation_Coleman2024Linear_line_one_away_distance_1` is proved by a strategy
-- that solves every instance (`Survey/MovingTargetSearch/ColemanAway.lean`).
def obligation_lb_Coleman2024Linear_line_one_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_distance) : Prop :=
  ∀ ε : ℝ, 0 < ε → RNotBigOAt M (fun w => M.realParam .targetDist w)
      (fun w => 1 / (1 - M.realParam .targetSpeed w)) (fun _ => True) (fun X => X ^ (4 - ε))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least \\frac{3-u}{1-u}.  Bottleneck: unknown side.   -/
-- The precondition: bound for a robot that knows $d$ and $u$ (Theorem 1), which holds a fortiori here (Remark 13).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Coleman2022Line_line_one_away_distance_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_distance) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving away, $d$ known" is near.  Both bounds have exponent 4: with $M = 1/(1-u)$, $O(M^{4-(\\log_2\\log_2 M)^{-2}})$ against no $O(M^{4-\\varepsilon})$. The remaining factor $M^{(\\log_2\\log_2 M)^{-2}}$ grows more slowly than any power of $M$ but faster than any power of $\\log M$; the authors call the result optimal up to lower-order terms in the exponent [Coleman2024Linear].
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Determine the lower-order terms in the exponent: the bounds differ by a factor $(1-u)^{-o(1)}$ [Coleman2024Linear].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_one_away_distance

end moving_target_search

end Claims
