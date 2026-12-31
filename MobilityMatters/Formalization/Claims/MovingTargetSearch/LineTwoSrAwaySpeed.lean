module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_sr_away_speed` of the family `moving-target-search`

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

section line_two_sr_away_speed
-- Variant "Line, a sender and a receiver, away, $u$ known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = away, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal. -/
def assumptions_line_two_sr_away_speed : Assumptions :=
  [("communication", "sr"), ("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "speed"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2025Linear]** (role "best"), on the variant "Line, a sender and a receiver, away, $u$ known", under the assumptions communication = sr, direction = away, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal: - agents, memory -, time \\frac{\\sqrt{u^2-2u+2}+1}{\\sqrt{u^2-2u+2}-1}.  Introductory and best (Algorithm 3, Theorem 4): the sender walks away at reduced speed, the receiver at unit speed; generalises [Czyzowicz2021GroupEvacuation]. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Jawhar2025Linear_line_two_sr_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_away_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((Real.sqrt (((((M.realParam .targetSpeed w) ^ 2) - ((2 : ℝ) * (M.realParam .targetSpeed w))) + (2 : ℝ))) + (1 : ℝ)) / (Real.sqrt (((((M.realParam .targetSpeed w) ^ 2) - ((2 : ℝ) * (M.realParam .targetSpeed w))) + (2 : ℝ))) - (1 : ℝ))))

/-- **Survey lower bound [Czyzowicz2021GroupEvacuation]** on the measure `time`: at least 3+2\\sqrt2\\ (u = 0).  Bottleneck: one-way communication.   -/
-- The precondition: static target.
-- The precondition: Theorem 10 of [Czyzowicz2021GroupEvacuation].
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2021GroupEvacuation_line_two_sr_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_away_speed) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun w => (M.realParam .targetSpeed w) = (0 : ℝ)) (fun w => (3 : ℝ) + ((2 : ℝ) * Real.sqrt ((2 : ℝ))))

-- **Survey optimality**: the measure `time` of the variant "Line, a sender and a receiver, away, $u$ known" is unknown.  Optimal at $u = 0$; no lower bound for $u > 0$ beyond the full-knowledge argument.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is $(\\sqrt{u^2-2u+2}+1)/(\\sqrt{u^2-2u+2}-1)$ optimal for a sender and a receiver for $u > 0$?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_two_sr_away_speed

end moving_target_search

end Claims
