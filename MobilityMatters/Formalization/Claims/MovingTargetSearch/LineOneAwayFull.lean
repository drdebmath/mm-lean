module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_away_full` of the family `moving-target-search`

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

section line_one_away_full
-- Variant "One robot, line, target moving away, $d$ and $u$ known".

/-- The variant's assumptions, as the survey records them: direction = away, domain = line, faults = none, knowledge = full, robots = one, speeds = equal. -/
def assumptions_line_one_away_full : Assumptions :=
  [("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "full"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "best"), on the variant "One robot, line, target moving away, $d$ and $u$ known", under the assumptions direction = away, domain = line, faults = none, knowledge = full, robots = one, speeds = equal: - agents, memory -, time \\frac{3-u}{1-u}.  Introductory and current best (Algorithm 1, Theorem 1): go for time $d/(1-u)$ on one side; if the target is not there, turn and go until it is found. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2022Line_line_one_away_full_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_full) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least \\frac{3-u}{1-u}.  Bottleneck: unknown side.  Theorem 1, written $1 + 2/(1-u)$ in the paper. -/
-- The precondition: the robot must visit $d/(1-u)$ or $-d/(1-u)$ to catch the target, and the adversary puts the target on the other side (Theorem 1).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Coleman2022Line_line_one_away_full_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_full) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

/-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving away, $d$ and $u$ known" is tight.  Exactly $(3-u)/(1-u)$; 3 for a static target. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_one_away_full (M : Model) (hassumptions : M.assumptions = assumptions_line_one_away_full) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ∧ RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

end line_one_away_full

end moving_target_search

end Claims
