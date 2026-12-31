module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_f2f_away_speed` of the family `moving-target-search`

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

section line_two_f2f_away_speed
-- Variant "Line, two face-to-face robots, away, $u$ known".

/-- The variant's assumptions, as the survey records them: communication = f2f, direction = away, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal. -/
def assumptions_line_two_f2f_away_speed : Assumptions :=
  [("communication", "f2f"), ("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "speed"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Linear]** (role "best"), on the variant "Line, two face-to-face robots, away, $u$ known", under the assumptions communication = f2f, direction = away, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal: - agents, memory -, time \\frac{(3+u)^2}{(1-u)^2}.  Introductory and best: each robot zigzags on its own side (Algorithm 4, Theorem 3.1, unboundedly many turns), or both walk apart at speed $(3u+1)/(3+u)$ and the finder fetches the other (Algorithm 5, Theorem 3.3, three turns, the fewest possible by Theorem 3.4). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Jawhar2026Linear_line_two_f2f_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_away_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((((3 : ℝ) + (M.realParam .targetSpeed w)) ^ 2) / (((1 : ℝ) - (M.realParam .targetSpeed w)) ^ 2)))

/-- **Survey lower bound [Jawhar2026Linear]** on the measure `time`: at least \\frac{3-u}{1-u}.  Bottleneck: unknown side.   -/
-- The precondition: bound for robots that know $d$ and $u$ (Theorem 2.2 of [Jawhar2026Linear]).
-- The precondition: the argument does not use the communication model.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Jawhar2026Linear_line_two_f2f_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_away_speed) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (((3 : ℝ) - (M.realParam .targetSpeed w)) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

-- **Survey optimality**: the measure `time` of the variant "Line, two face-to-face robots, away, $u$ known" is gap.  Against the full-knowledge bound, a factor $(3+u)/(1-u)$; at $u = 0$ the ratio 9 is optimal [Chrobak2015GroupSearch].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $(3+u)^2/(1-u)^2$ optimal for two face-to-face robots for every $u \\in (0,1)$, as it is for one robot?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_two_f2f_away_speed

end moving_target_search

end Claims
