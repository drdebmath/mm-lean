module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_crash` of the family `linear-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LinearSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace linear_search
-- The survey's problem `linear-search`: Linear search (cow path)
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_crash
-- Variant "$k$ robots on a line, $f$ crash faults".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, emergence = present, faults = crash, goal = search, speeds = equal. -/
def assumptions_line_crash : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("emergence", "present"), ("faults", "crash"), ("goal", "search"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2019FaultyLine]** (role "best"), on the variant "$k$ robots on a line, $f$ crash faults", under the assumptions communication = wireless, domain = line, emergence = present, faults = crash, goal = search, speeds = equal: - agents, memory -, time 2\\rho^{\\rho}/(\\rho-1)^{\\rho-1}+1.  Introductory and current best (proportional schedules, Theorem 1); the algorithm needs no communication; optimality proved by [Kupavskii2018Lower]. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k ∧ k < 4), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2019FaultyLine_line_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_crash) : Prop :=
  ∀ k : ℕ, 2 ≤ k ∧ k < 4 → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (((2 : ℝ) * ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) ^ ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) : ℝ))) / (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) - (1 : ℝ)) ^ (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) - (1 : ℝ)) : ℝ))) + (1 : ℝ))

/-- **Survey lower bound [Kupavskii2018Lower]** on the measure `time`: at least 2\\rho^{\\rho}/(\\rho-1)^{\\rho-1}+1.  Bottleneck: faulty reports.   -/
-- The precondition: $\\rho = 2(f+1)/k$, for $k < 2(f+1)$.
-- The precondition: ratio 1 if $k \\ge 2f+2$.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Kupavskii2018Lower_line_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_crash) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ) ∧ ((M.team w : ℕ) : ℝ) < (4 : ℝ)) (fun w => (((2 : ℝ) * ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) ^ ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) : ℝ))) / (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) - (1 : ℝ)) ^ (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) - (1 : ℝ)) : ℝ))) + (1 : ℝ))

/-- **Survey optimality**: the measure `time` of the variant "$k$ robots on a line, $f$ crash faults" is tight.  Matching bounds. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_line_crash (M : Model) (hassumptions : M.assumptions = assumptions_line_crash) : Prop :=
  (∀ k : ℕ, 2 ≤ k ∧ k < 4 → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (((2 : ℝ) * ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) ^ ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) : ℝ))) / (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) - (1 : ℝ)) ^ (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)) - (1 : ℝ)) : ℝ))) + (1 : ℝ))) ∧ RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ) ∧ ((M.team w : ℕ) : ℝ) < (4 : ℝ)) (fun w => (((2 : ℝ) * ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) ^ ((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) : ℝ))) / (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) - (1 : ℝ)) ^ (((((2 : ℝ) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)) - (1 : ℝ)) : ℝ))) + (1 : ℝ))

end line_crash

end linear_search

end Claims
