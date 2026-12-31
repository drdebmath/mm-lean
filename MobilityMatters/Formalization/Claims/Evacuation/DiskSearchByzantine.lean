module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_search_byzantine` of the family `evacuation`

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

section disk_search_byzantine
-- Variant "Disk search, $k$ wireless robots, one Byzantine".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = disk, faults = byzantine, goal = search, speeds = equal. -/
def assumptions_disk_search_byzantine : Assumptions :=
  [("communication", "wireless"), ("domain", "disk"), ("faults", "byzantine"), ("goal", "search"), ("speeds", "equal")]

/-- **Survey result [Georgiou2023OptimalCircle]** (role "best"), on the variant "Disk search, $k$ wireless robots, one Byzantine", under the assumptions communication = wireless, domain = disk, faults = byzantine, goal = search, speeds = equal: - agents, memory -, time 1+4\\pi/k.  Introductory and current best (Theorem 3, with separate analyses for $k = 3, 4$ in Lemma 1 and Section 4.2). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (3 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Georgiou2023OptimalCircle_disk_search_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_byzantine) : Prop :=
  ∀ k : ℕ, 3 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (((4 : ℝ) * Real.pi) / (k : ℝ)))

/-- **Survey lower bound [Georgiou2023OptimalCircle]** on the measure `time`: at least 1+4\\pi/k.  Bottleneck: faulty reports.   -/
-- The precondition: Corollary 1: the crash bound of Theorem 1 with $f=1$.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023OptimalCircle_disk_search_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_byzantine) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + (((4 : ℝ) * Real.pi) / ((M.team w : ℕ) : ℝ)))

/-- **Survey optimality**: the measure `time` of the variant "Disk search, $k$ wireless robots, one Byzantine" is tight.  Exact for one Byzantine robot. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_disk_search_byzantine (M : Model) (hassumptions : M.assumptions = assumptions_disk_search_byzantine) : Prop :=
  (∀ k : ℕ, 3 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (((4 : ℝ) * Real.pi) / (k : ℝ)))) ∧ RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + (((4 : ℝ) * Real.pi) / ((M.team w : ℕ) : ℝ)))

-- **Open question of the survey**: Search of the disk with $f \\ge 2$ Byzantine robots: only the crash lower bound $1+2\\pi(f+1)/k$ and evacuation upper bounds are known [Georgiou2023OptimalCircle] [Behrouz2025Byzantine].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_search_byzantine

end evacuation

end Claims
