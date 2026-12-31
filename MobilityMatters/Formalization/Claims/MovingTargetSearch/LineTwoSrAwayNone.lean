module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_sr_away_none` of the family `moving-target-search`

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

section line_two_sr_away_none
-- Variant "Line, a sender and a receiver, away, nothing known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = away, domain = line, faults = none, knowledge = none, robots = two, speeds = equal. -/
def assumptions_line_two_sr_away_none : Assumptions :=
  [("communication", "sr"), ("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2025Linear]** (role "best"), on the variant "Line, a sender and a receiver, away, nothing known", under the assumptions communication = sr, direction = away, domain = line, faults = none, knowledge = none, robots = two, speeds = equal: - agents, memory -, time 1+O(M^{16/3}\\log M\\,(\\log\\log M)^{3/2}).  Introductory and best (Algorithm 6, Theorem 9), with $M = \\max\\{d, 1/(1-u)\\}$; the proof ends with a factor $6^{\\log\\log M}$, which the statement writes as $\\log M$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the target's initial distance `d` (`M.realParam .targetDist w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
-- An O-term `O(G)` is `C * max 1 G` for one constant `C` (the `max 1` keeps the
-- reading an upper bound where `G` is small or negative).
def obligation_Jawhar2025Linear_line_two_sr_away_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_sr_away_none) : Prop :=
  ∃ C : ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + C * max 1 ((((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ (((16 : ℝ) / (3 : ℝ)) : ℝ)) * Real.log ((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))))) * (Real.log (Real.log ((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))))) ^ (((3 : ℝ) / (2 : ℝ)) : ℝ))))

-- **Survey optimality**: the measure `time` of the variant "Line, a sender and a receiver, away, nothing known" is gap.  No lower bound beyond those of the stronger settings.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end line_two_sr_away_none

end moving_target_search

end Claims
