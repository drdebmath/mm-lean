module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_byzantine` of the family `linear-search`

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

section line_byzantine
-- Variant "$k$ robots on a line, Byzantine faults".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = line, emergence = present, goal = search, speeds = equal. -/
def assumptions_line_byzantine : Assumptions :=
  [("communication", "wireless"), ("domain", "line"), ("emergence", "present"), ("goal", "search"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2021Byzantine]** (role "best"), on the variant "$k$ robots on a line, Byzantine faults", under the assumptions communication = wireless, domain = line, emergence = present, goal = search, speeds = equal: - agents, memory -, time \\text{depends on } f/k.  Introductory and current best; optimal for some densities of faulty robots. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- Reviewed rewriting of the survey's value: the survey's value depends on the density `f/k`; [Czyzowicz2021Byzantine] Theorem 1 gives `9` for every `2f+1 ≤ n` (the model's budget `f = 1`, teams `n ≥ 3`); the better ratios of Theorems 2-5 hold for particular densities and are not stated.
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (3 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2021Byzantine_line_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_byzantine) : Prop :=
  ∀ k : ℕ, 3 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (9 : ℝ))

/-- **Survey lower bound [Kupavskii2018Lower]** on the measure `time`: at least \\approx 5.23.  Bottleneck: indistinguishable Byzantine agents.   -/
-- The precondition: $k = 3$, $f = 1$.
-- The precondition: improves 3.93 of [Czyzowicz2021Byzantine].
-- The measure of this family is a **real** number, and the source proves the
-- bound for one team: it is stated for the algorithms of 3 robots (reviewed
-- table `LOWER_TEAM_TABLE`), as `RNeedsAt` on the instances of that team.
-- Reviewed: [Kupavskii2018Lower]: the bound is for `k = 3` robots with `f = 1` Byzantine
-- fault (the record's precondition); the model's Byzantine budget is `f = 1`, and its team
-- is the algorithm's, so the bound is stated for the algorithms of three robots
-- The survey writes the bound as an approximation (`\\approx 5.23`), so the value
-- is rounded **down** at the last digit.
def obligation_lb_Kupavskii2018Lower_line_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_byzantine) : Prop :=
  RNeedsAt M (fun w => M.team w) (fun w => M.team w = 3) (fun _ => ((522 : ℝ) / 100))

-- **Survey optimality**: the measure `time` of the variant "$k$ robots on a line, Byzantine faults" is gap.  For $k=3$, $f=1$ the upper bound is not matched.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Determine the optimal competitive ratio $B(k,f)$ for Byzantine search on the line; already $B(3,1)$ is open.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end line_byzantine

end linear_search

end Claims
