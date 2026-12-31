module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays` of the family `linear-search`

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

section rays
-- Variant "One robot on $m$ rays".

/-- The variant's assumptions, as the survey records them: emergence = present, faults = none, goal = search, robots = one, speeds = equal. -/
def assumptions_rays : Assumptions :=
  [("emergence", "present"), ("faults", "none"), ("goal", "search"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [BaezaYates1993Searching]** (role "best"), on the variant "One robot on $m$ rays", under the assumptions emergence = present, faults = none, goal = search, robots = one, speeds = equal: - agents, memory -, time 1+\\frac{2m^m}{(m-1)^{m-1}}.  Introductory and current best: generalized linear spiral search, turning points $(m/(m-1))^i$ and rays visited cyclically. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the number `m` of rays (`M.realParam .rays w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_BaezaYates1993Searching_rays_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (((2 : ℝ) * ((M.realParam .rays w) ^ ((M.realParam .rays w) : ℝ))) / (((M.realParam .rays w) - (1 : ℝ)) ^ (((M.realParam .rays w) - (1 : ℝ)) : ℝ))))

/-- **Survey lower bound [BaezaYates1993Searching]** on the measure `time`: at least 1+\\frac{2m^m}{(m-1)^{m-1}}.  Bottleneck: unknown distance.  Theorem 2.3 of [BaezaYates1993Searching]. -/
-- The precondition: deterministic.
-- The precondition: target at an unknown integer distance on one of $m$ rays.
-- The precondition: ratio up to lower-order terms.
-- The precondition: also the special case $k=1$, $f=0$ of [Kupavskii2018Lower].
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the number `m` of rays (`M.realParam .rays w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_BaezaYates1993Searching_rays_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays) : Prop :=
  RNeedsAt M (fun w => (M.realParam .rays w)) (fun _ => True) (fun w => (1 : ℝ) + (((2 : ℝ) * ((M.realParam .rays w) ^ ((M.realParam .rays w) : ℝ))) / (((M.realParam .rays w) - (1 : ℝ)) ^ (((M.realParam .rays w) - (1 : ℝ)) : ℝ))))

/-- **Survey optimality**: the measure `time` of the variant "One robot on $m$ rays" is tight.  Exact. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_rays (M : Model) (hassumptions : M.assumptions = assumptions_rays) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (1 : ℝ) + (((2 : ℝ) * ((M.realParam .rays w) ^ ((M.realParam .rays w) : ℝ))) / (((M.realParam .rays w) - (1 : ℝ)) ^ (((M.realParam .rays w) - (1 : ℝ)) : ℝ)))) ∧ RNeedsAt M (fun w => (M.realParam .rays w)) (fun _ => True) (fun w => (1 : ℝ) + (((2 : ℝ) * ((M.realParam .rays w) ^ ((M.realParam .rays w) : ℝ))) / (((M.realParam .rays w) - (1 : ℝ)) ^ (((M.realParam .rays w) - (1 : ℝ)) : ℝ))))

end rays

end linear_search

end Claims
