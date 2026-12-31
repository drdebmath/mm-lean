module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays_two_f2f_away_none` of the family `moving-target-search`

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

section rays_two_f2f_away_none
-- Variant "$m$ rays, two face-to-face robots, away, nothing known".

/-- The variant's assumptions, as the survey records them: communication = f2f, direction = away, faults = none, knowledge = none, robots = two, speeds = equal. -/
def assumptions_rays_two_f2f_away_none : Assumptions :=
  [("communication", "f2f"), ("direction", "away"), ("faults", "none"), ("knowledge", "none"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Capturing]** (role "best"), on the variant "$m$ rays, two face-to-face robots, away, nothing known", under the assumptions communication = f2f, direction = away, faults = none, knowledge = none, robots = two, speeds = equal: - agents, memory -, time 1+O\\bigl(M^{2^{(m+4)/2}}\\log^2 M\\log\\log M\\bigr)\\ (m \\text{ even}).  Introductory and best (Theorem 2.3), $M = \\max\\{d, 1/(1-u)\\}$; exponent $2^{(m+5)/2}$ for odd $m$. Preprint. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the target's initial distance `d` (`M.realParam .targetDist w`); the number `m` of rays (`M.edges w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
-- An O-term `O(G)` is `C m * max 1 G` (the `max 1` keeps the reading an upper
-- bound where `G` is small or negative), with a constant that **depends on**
-- `m` (reviewed, `o_const_of` of `REAL_PARAM_VARIANTS`): the source's constant hides a factor `4^{m/2}` ([Jawhar2026Capturing], proof of Theorem 2.2: `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}`), and the ratio is at least `m` (Lemma 4.1), so one constant for every `m` would make the row false.
def obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_f2f_away_none) : Prop :=
  ∃ C : ℕ → ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Even (M.edges w)) (fun w => (1 : ℝ) + C (M.edges w) * max 1 ((((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ (((2 : ℝ) ^ (((((M.edges w : ℕ) : ℝ) + (4 : ℝ)) / (2 : ℝ)) : ℝ)) : ℝ)) * (Real.log ((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))) ^ 2)) * Real.log (Real.log ((max (M.realParam .targetDist w) ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))))))))

-- **Survey optimality**: the measure `time` of the variant "$m$ rays, two face-to-face robots, away, nothing known" is gap.  No matching lower bound.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end rays_two_f2f_away_none

end moving_target_search

end Claims
