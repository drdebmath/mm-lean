module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_priority` of the family `evacuation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Evacuation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace evacuation
-- The survey's problem `evacuation`: Evacuation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section disk_priority
-- Variant "Priority evacuation (queen and servants), disk".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = none, goal = queen, speeds = equal. -/
def assumptions_disk_priority : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "none"), ("goal", "queen"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2018Priority]** (role "best"), on the variant "Priority evacuation (queen and servants), disk", under the assumptions communication = wireless, domain = disk, faults = none, goal = queen, speeds = equal: - agents, memory -, time 2+4(\\sqrt2-1)\\pi/\\sigma.  Conditions the survey records for this result: $\\sigma \\ge 4$ servants.  Introductory and current best (Theorem 1). The exact times of the algorithm are computed numerically, e.g. $3.113$ for $\\sigma = 4$ against the closed-form upper bound $3.301$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- Reviewed rewriting of the survey's value: `σ` is the number of servants of [Czyzowicz2018Priority] (abstract p.1: `(n + 1)-robots ... The remaining n robots (servants)`), so `σ = k - 1` for the team `k` (hub task 221).
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (5 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2018Priority_disk_priority_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority) : Prop :=
  ∀ k : ℕ, 5 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (2 : ℝ) + ((((4 : ℝ) * (Real.sqrt ((2 : ℝ)) - (1 : ℝ))) * Real.pi) / ((k : ℝ) - (1 : ℝ))))

/-- **Survey lower bound [Czyzowicz2018Priority]** on the measure `time`: at least 1+\\tfrac{2}{\\sigma}\\arccos\\left(-\\tfrac{2}{\\sigma}\\right)+\\sqrt{1-\\tfrac{4}{\\sigma^2}}.  Bottleneck: unknown exit.  Theorem 5 of [Czyzowicz2018Priority]; it exceeds $2+\\pi/\\sigma+2/\\sigma^2$, the leading terms of its expansion in $1/\\sigma$, which is the form stated in the abstract (e.g. $2.913$ against $2.910$ for $\\sigma = 4$). The naive bound is $2+\\pi/(\\sigma+1)$. -/
-- The precondition: $\\sigma \\ge 4$ servants, wireless.
-- The precondition: all robots start at the centre of a unit disk.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- Reviewed rewriting of the survey's value: `σ` is the number of servants of [Czyzowicz2018Priority] (abstract p.1: `(n + 1)-robots ... The remaining n robots (servants)`), so `σ = k - 1` for the team `k` (hub task 221).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2018Priority_disk_priority_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_priority) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (5 : ℝ)) (fun w => (1 : ℝ) + (((2 : ℝ) / (((M.team w : ℕ) : ℝ) - (1 : ℝ))) * Real.arccos ((-((2 : ℝ) / (((M.team w : ℕ) : ℝ) - (1 : ℝ)))))) + Real.sqrt (((1 : ℝ) - ((4 : ℝ) / ((((M.team w : ℕ) : ℝ) - (1 : ℝ)) ^ 2)))))

-- **Survey optimality**: the measure `time` of the variant "Priority evacuation (queen and servants), disk" is gap.  For large $\\sigma$ the gap between the closed-form bounds is about $(4\\sqrt2-5)\\pi/\\sigma \\approx 0.657\\pi/\\sigma$ [Czyzowicz2018Priority].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap for priority evacuation; for one servant the bounds differ by about 0.25 (a 2024 preprint, not yet in the bibliography).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_priority

end evacuation

end Claims
