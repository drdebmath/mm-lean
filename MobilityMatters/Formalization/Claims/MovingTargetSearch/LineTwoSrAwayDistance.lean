module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_sr_away_distance` of the family `moving-target-search`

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

section line_two_sr_away_distance
-- Variant "Line, a sender and a receiver, away, $d$ known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = away, domain = line, faults = none, knowledge = distance, robots = two, speeds = equal. -/
def assumptions_line_two_sr_away_distance : Assumptions :=
  [("communication", "sr"), ("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "distance"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2025Linear]** (role "best"), on the variant "Line, a sender and a receiver, away, $d$ known", under the assumptions communication = sr, direction = away, domain = line, faults = none, knowledge = distance, robots = two, speeds = equal: - agents, memory -, time 1+O(M^{10/3}\\log M),\\ M = \\tfrac{1}{1-u}.  Introductory and best (Algorithm 5, Theorem 6). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
-- An O-term `O(G)` is `C * max 1 G` for one constant `C` (the `max 1` keeps the
-- reading an upper bound where `G` is small or negative).
def obligation_Jawhar2025Linear_line_two_sr_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_away_distance) : Prop :=
  ∃ C : ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + C * max 1 ((((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))) ^ (((10 : ℝ) / (3 : ℝ)) : ℝ)) * Real.log (((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))))

/-- **Survey lower bound [Jawhar2025Linear]** on the measure `time`: at least 1+\\frac{2}{1-u}.  Bottleneck: unknown side.   -/
-- The precondition: Theorem 7.
-- The precondition: the first robot to reach $d/(1-u)$ finds the target on the other side.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Jawhar2025Linear_line_two_sr_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_away_distance) : Prop :=
  RNeedsAt M (fun w => (M.realParam .targetSpeed w)) (fun _ => True) (fun w => (1 : ℝ) + ((2 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))

-- **Survey optimality**: the measure `time` of the variant "Line, a sender and a receiver, away, $d$ known" is gap.  Polynomial in $1/(1-u)$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end line_two_sr_away_distance

end moving_target_search

end Claims
