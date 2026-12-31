module

public import MobilityMatters.Formalization.Framework.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_two_f2f_away_none` of the family `moving-target-search`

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

section line_two_f2f_away_none
-- Variant "Line, two face-to-face robots, away, nothing known".

/-- The variant's assumptions, as the survey records them: communication = f2f, direction = away, domain = line, faults = none, knowledge = none, robots = two, speeds = equal. -/
def assumptions_line_two_f2f_away_none : Assumptions :=
  [("communication", "f2f"), ("direction", "away"), ("domain", "line"), ("faults", "none"), ("knowledge", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Linear]** (role "best"), on the variant "Line, two face-to-face robots, away, nothing known", under the assumptions communication = f2f, direction = away, domain = line, faults = none, knowledge = none, robots = two, speeds = equal: - agents, memory -, time 12M^7 + 192(\\log\\log M+3)M^{10}\\log^2 M/d.  Introductory and best (Algorithm 10, Theorem 5.1), with $M = \\max\\{d, 1/(1-u)\\}$; three turns (Theorem 5.2). -/
-- Restated by review (hub task 7300, ruling of 26 Dec 2026): the ratio of [Jawhar2026Linear] Theorem 5.1
-- in the real parameters, with `M = max(d, 1/(1-u))`, on every instance.  The theorem names no base
-- of the logarithm; its proof (`2^(i-1) ≤ log(1/(1-v))` for `2^(2^(i-1)) ≤ 1/(1-v)`) fixes base 2.
def obligation_Jawhar2026Linear_line_two_f2f_away_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_two_f2f_away_none) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
      (fun _ => True)
      (fun w => (12 : ℝ) * (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ 7 +
        (192 : ℝ) * (Real.logb 2 (Real.logb 2 (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) + 3) *
        (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ 10 *
        (Real.logb 2 (max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) ^ 2 *
        ((1 : ℝ) / (M.realParam .targetDist w)))

-- **Survey optimality**: the measure `time` of the variant "Line, two face-to-face robots, away, nothing known" is gap.  No lower bound beyond those of the stronger settings.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end line_two_f2f_away_none

end moving_target_search

end Claims
