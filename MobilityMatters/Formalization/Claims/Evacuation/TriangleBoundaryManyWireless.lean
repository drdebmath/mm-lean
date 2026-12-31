module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangle_boundary_many_wireless` of the family `evacuation`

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

section triangle_boundary_many_wireless
-- Variant "Triangle, any number of wireless robots starting on the boundary".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = triangle-boundary, faults = none, speeds = equal. -/
def assumptions_triangle_boundary_many_wireless : Assumptions :=
  [("communication", "wireless"), ("domain", "triangle-boundary"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Czyzowicz2015Wireless]** (role "best"), on the variant "Triangle, any number of wireless robots starting on the boundary", under the assumptions communication = wireless, domain = triangle-boundary, faults = none, speeds = equal: - agents, memory -, time 3/2+y.  Introductory and current best: two robots walk the boundary in opposite directions (Theorem 1); more robots do no better (Theorem 3). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): y.
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_boundary_many_wireless) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((3 : ℝ) / (2 : ℝ)) + (M.realParam .startOffset w))

/-- **Survey lower bound [Czyzowicz2015Wireless]** on the measure `time`: at least 3/2+y.  Bottleneck: unknown exit.   -/
-- The precondition: Theorems 1 and 3.
-- The precondition: unit equilateral triangle, given start on the boundary.
-- The precondition: the argument does not depend on the number of robots.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): y.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangle_boundary_many_wireless) : Prop :=
  RNeedsAt M (fun w => (M.realParam .startOffset w)) (fun _ => True) (fun w => ((3 : ℝ) / (2 : ℝ)) + (M.realParam .startOffset w))

/-- **Survey optimality**: the measure `time` of the variant "Triangle, any number of wireless robots starting on the boundary" is tight.  Exact for every $k \\ge 2$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_triangle_boundary_many_wireless (M : Model) (hassumptions : M.assumptions = assumptions_triangle_boundary_many_wireless) : Prop :=
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => ((3 : ℝ) / (2 : ℝ)) + (M.realParam .startOffset w))) ∧ RNeedsAt M (fun w => (M.realParam .startOffset w)) (fun _ => True) (fun w => ((3 : ℝ) / (2 : ℝ)) + (M.realParam .startOffset w))

end triangle_boundary_many_wireless

end evacuation

end Claims
