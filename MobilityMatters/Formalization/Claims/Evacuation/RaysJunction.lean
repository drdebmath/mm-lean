module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays_junction` of the family `evacuation`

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

section rays_junction
-- Variant "$m$ rays, $k = m$ wireless robots at the junction".

/-- The variant's assumptions, as the survey records them: communication = wireless, domain = rays, faults = none, speeds = equal. -/
def assumptions_rays_junction : Assumptions :=
  [("communication", "wireless"), ("domain", "rays"), ("faults", "none"), ("speeds", "equal")]

/-- **Survey result [Brandt2020Rays]** (role "best"), on the variant "$m$ rays, $k = m$ wireless robots at the junction", under the assumptions communication = wireless, domain = rays, faults = none, speeds = equal: - agents, memory -, time 3.  Introductory and current best (Observation 1): each robot explores its own ray. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- Reviewed rewriting of the survey's value: [Brandt2020Rays] Observation 1 (p. 4) is for `s = j` and `k = m`: the slice of the instances with `m = k` rays.
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Brandt2020Rays_rays_junction_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_junction) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun w => (M.realParam .rays w = (k : ℝ))) (fun w => (3 : ℝ))

/-- **Survey lower bound [Brandt2020Rays]** on the measure `time`: at least 3.  Bottleneck: unknown exit.   -/
-- The precondition: Observation 2.
-- The precondition: every $2 \\le k \\le m$.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`); the number `m` of rays (`M.realParam .rays w`, the instance's `rays`, known to the robots, EF1).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Brandt2020Rays_rays_junction_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_junction) : Prop :=
  RNeedsAt M (fun w => (((M.team w : ℕ) : ℝ), (M.realParam .rays w))) (fun w => ((M.team w : ℕ) : ℝ) ≤ (M.realParam .rays w)) (fun w => (3 : ℝ))

/-- **Survey optimality**: the measure `time` of the variant "$m$ rays, $k = m$ wireless robots at the junction" is tight.  Exactly 3. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_rays_junction (M : Model) (hassumptions : M.assumptions = assumptions_rays_junction) : Prop :=
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun w => (M.realParam .rays w = (k : ℝ))) (fun w => (3 : ℝ))) ∧ RNeedsAt M (fun w => (((M.team w : ℕ) : ℝ), (M.realParam .rays w))) (fun w => ((M.team w : ℕ) : ℝ) ≤ (M.realParam .rays w)) (fun w => (3 : ℝ))

-- **Open question of the survey**: Starting off the junction with $k = m$: close $2+\\sqrt{7/3} \\approx 3.528$ against $4$ [Brandt2020Rays].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Fewer robots than rays ($1 < k < m$): the bounds $3+2\\lfloor (m-1)/k\\rfloor$ and $1+2\\tfrac{m-1}{k}(1+\\tfrac{k}{m-1})^{1+(m-1)/k}$ differ [Brandt2020Rays].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rays_junction

end evacuation

end Claims
