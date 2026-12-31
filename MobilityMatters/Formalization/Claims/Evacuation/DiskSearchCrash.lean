module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_search_crash` of the family `evacuation`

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

section disk_search_crash
-- Variant "Disk search, $k$ wireless robots, $f$ crash faults".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = crash, goal = search, speeds = equal. -/
def assumptions_disk_search_crash : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "crash"), ("goal", "search"), ("speeds", "equal")]

/-- **Survey result [Georgiou2023OptimalCircle]** (role "best"), on the variant "Disk search, $k$ wireless robots, $f$ crash faults", under the assumptions communication = wireless, domain = disk, faults = crash, goal = search, speeds = equal: - agents, memory -, time 1+2\\pi(f+1)/k.  Introductory and current best (Theorem 2): robot $i$ explores $f+1$ consecutive arcs of length $2\\pi/k$ from the point $2\\pi i/k$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2023OptimalCircle_disk_search_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_crash) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)))

/-- **Survey lower bound [Georgiou2023OptimalCircle]** on the measure `time`: at least 1+2\\pi(f+1)/k.  Bottleneck: faulty reports.   -/
-- The precondition: Theorem 1.
-- The precondition: every point of the boundary must be visited by $f+1$ robots.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023OptimalCircle_disk_search_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_crash) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)))

/-- **Survey optimality**: the measure `time` of the variant "Disk search, $k$ wireless robots, $f$ crash faults" is tight.  Exact. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_disk_search_crash (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_crash) : Prop :=
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / (k : ℝ)))) ∧ RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)))

end disk_search_crash

end evacuation

end Claims
