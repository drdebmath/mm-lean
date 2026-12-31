module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_sr_toward_speed` of the family `moving-target-search`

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

section line_two_sr_toward_speed
-- Variant "Line, a sender and a receiver, toward, $u$ known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = toward, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal. -/
def assumptions_line_two_sr_toward_speed : Assumptions :=
  [("communication", "sr"), ("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "speed"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2025Linear]** (role "best"), on the variant "Line, a sender and a receiver, toward, $u$ known", under the assumptions communication = sr, direction = toward, domain = line, faults = none, knowledge = speed, robots = two, speeds = equal: - agents, memory -, time \\frac{\\sqrt{u^2+2u+2}+1}{\\sqrt{u^2+2u+2}-1}\\ (u \\le \\tfrac13),\\ 1+\\frac1u\\ (u \\ge \\tfrac13).  Introductory and best: walking apart at two speeds (Algorithm 1, Theorem 1) or waiting (Theorem 3); a zigzag strategy (Theorem 2) is dominated. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Jawhar2025Linear_line_two_sr_toward_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_toward_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => ((M.realParam .targetSpeed w) ≤ ((1 : ℝ) / (3 : ℝ)) ∨ (M.realParam .targetSpeed w) ≥ ((1 : ℝ) / (3 : ℝ)))) (fun w => if (M.realParam .targetSpeed w) ≤ ((1 : ℝ) / (3 : ℝ)) then ((Real.sqrt (((((M.realParam .targetSpeed w) ^ 2) + ((2 : ℝ) * (M.realParam .targetSpeed w))) + (2 : ℝ))) + (1 : ℝ)) / (Real.sqrt (((((M.realParam .targetSpeed w) ^ 2) + ((2 : ℝ) * (M.realParam .targetSpeed w))) + (2 : ℝ))) - (1 : ℝ))) else (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)))

-- **Survey optimality**: the measure `time` of the variant "Line, a sender and a receiver, toward, $u$ known" is unknown.  No lower bound is stated.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end line_two_sr_toward_speed

end moving_target_search

end Claims
