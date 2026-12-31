module

public import MobilityMatters.Formalization.Framework.RealNotBigO

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_away_none` of the family `moving-target-search`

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

section line_one_away_none
-- Variant "One robot, line, target moving away, nothing known".

/-- The variant's assumptions, as the survey records them: direction = away, domain = line, faults = none, knowledge = none, robots = one, speeds = equal. -/
def assumptions_line_one_away_none : Assumptions :=
  [("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "none"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "introductory"), on the variant "One robot, line, target moving away, nothing known", under the assumptions direction = away, domain = line, faults = none, knowledge = none, robots = one, speeds = equal: - agents, memory -, time 1+\\frac{16}{d}\\,(\\log\\log M+3)\\,M^8\\log^2 M.  Introductory (Algorithm 7, Theorem 16, Lemma 15), with $M = \\max\\{d, 1/(1-u)\\}$ and logarithms to base 2: in round $i$ the robot guesses the speed $1 - 2^{-2^i}$ and the distance $2^{2^i}$. -/
-- Restated by review (hub task 7300, ruling of 26 Dec 2026): the ratio of [Coleman2022Line] Theorem 16
-- in the real parameters, with `M = max(d, 1/(1-u))` and logarithms to base 2, on the instances with
-- `M ≥ 5/4`.  The source gives no range, but the printed bound is false for small `M`: at `d = 1`,
-- `u = 0` it gives the ratio 1, below the lower bound 3 of the same variant (`coleman2022_fails_small`:
-- `M ≤ 8/7`).  OPEN: `8/7 < M < 5/4`.
def obligation_Coleman2022Line_line_one_away_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_none) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
      (fun w => (5 : ℝ) / 4 ≤ (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))))
      (fun w => (1 : ℝ) + (16 : ℝ) / (M.realParam .targetDist w) *
        (Real.logb 2 (Real.logb 2 (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) + 3) *
        (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ 8 *
        (Real.logb 2 (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) ^ 2)

/-- **Survey result [Coleman2024Linear]** (role "best"), on the variant "One robot, line, target moving away, nothing known", under the assumptions direction = away, domain = line, faults = none, knowledge = none, robots = one, speeds = equal: - agents, memory -, time 1+\\frac{8}{d}\\ (E \\le 4),\\ 1+\\frac{56.18\\,E^{4-(\\log_2\\log_2 E)^{-2}}-1}{d}\\ (E > 4).  Current best (Algorithm 2, Theorem 3), with $E = d/(1-u)$: the robot runs the algorithm for a known distance with $d = 1$; a target at distance $d$ is caught no later than one at distance 1 with evasiveness $E$ (Lemma 11). Since $E \\le M^2$, this improves on [Coleman2022Line]. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the target's initial distance `d` (`M.realParam .targetDist w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2024Linear_line_one_away_none_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_none) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (((M.realParam .targetDist w) / ((1 : ℝ) - (M.realParam .targetSpeed w))) ≤ (4 : ℝ) ∨ ((M.realParam .targetDist w) / ((1 : ℝ) - (M.realParam .targetSpeed w))) > (4 : ℝ))) (fun w => if ((M.realParam .targetDist w) / ((1 : ℝ) - (M.realParam .targetSpeed w))) ≤ (4 : ℝ) then (1 : ℝ) + ((8 : ℝ) / (M.realParam .targetDist w)) else (1 : ℝ) + (((((5618 : ℝ) / 100) * (((M.realParam .targetDist w) / ((1 : ℝ) - (M.realParam .targetSpeed w))) ^ (((4 : ℝ) - (Real.logb 2 (Real.logb 2 (((M.realParam .targetDist w) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) ^ ((-(2 : ℝ)) : ℝ))) : ℝ))) - (1 : ℝ)) / (M.realParam .targetDist w)))

/-- **Survey lower bound [Coleman2024Linear]** on the measure `time`: at least \\text{not } O\\big((1-u)^{-4+\\varepsilon}\\big).  Bottleneck: unknown speed.   -/
-- The precondition: for every constant $\\varepsilon > 0$.
-- The precondition: bound for a robot that knows $d$ (Theorem 1), which holds a fortiori here (end of Section 3).
-- Reviewed verbatim row (hub task 65; preview `Previews/MovingTargetSearch/LineOneAwayNotBigO.lean`).
-- Source: [Coleman2024Linear] (arXiv 2404.14300v2) Sec 1.3, p.4, and the end of Sec 3, p.18:
-- "the lower bound in the case where d is known extends trivially to the case where d is
-- unknown"; the bound itself is Theorem 1, p.5.  Stated per value of `d`, which the paper's
-- extension gives (a strategy that ignores `d` is a known-`d` strategy on the fibre `d = d₀`).
-- Reading (hub task 65, APPROVAL #65): the cost is the strategy's claimed ratio `T w`, which
-- every solving strategy makes at least its competitive ratio, so a lower bound on it is one on
-- `CR_A`.  The survey's `(1-u)^{-4+ε}` is the paper's `u^{4-ε}` with the paper's evasiveness
-- `u = 1/(1-v)`: `g X = X ^ (4 - ε)` (real power) at `x w = 1 / (1 - u)`.  The fixed parameter is
-- the initial distance `d`; the adversary chooses the side inside the `d`-fibre; the domain is
-- every instance; `ε` ranges over every positive real.  The solving hypothesis is satisfiable:
-- the upper row `obligation_Coleman2024Linear_line_one_away_none_1` is proved by a strategy
-- that solves every instance (`Survey/MovingTargetSearch/ColemanAway.lean`).
def obligation_lb_Coleman2024Linear_line_one_away_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_none) : Prop :=
  ∀ ε : ℝ, 0 < ε → RNotBigOAt M (fun w => M.realParam .targetDist w)
      (fun w => 1 / (1 - M.realParam .targetSpeed w)) (fun _ => True) (fun X => X ^ (4 - ε))

/-- **Survey lower bound [Alpern2003Theory]** on the measure `time`: at least \\frac{(3+u)^2}{(1-u)^2}.  Bottleneck: unknown distance.   -/
-- The precondition: bound for a robot that knows $u$ (Remark 17 of [Coleman2022Line]).
-- The precondition: as reported; the book was not read.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Alpern2003Theory_line_one_away_none_1 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_none) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least \\frac{3-u}{1-u}.  Bottleneck: unknown side.   -/
-- The precondition: bound for a robot that knows $d$ and $u$ (Theorem 1).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Coleman2022Line_line_one_away_none_2 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_none) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving away, nothing known" is gap.  The upper bound grows like $d^3(1-u)^{-4}$ up to lower-order terms in the exponent; the lower bounds do not depend on $d$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Tight bounds when neither $d$ nor $u$ is known [Coleman2024Linear]; the upper bound grows with $d$, the lower bounds do not.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_one_away_none

end moving_target_search

end Claims
