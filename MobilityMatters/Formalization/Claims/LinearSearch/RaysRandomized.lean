module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays_randomized` of the family `linear-search`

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

section rays_randomized
-- Variant "One randomized robot on $m$ rays".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, emergence = present, faults = none, goal = search, robots = one, speeds = equal. -/
def assumptions_rays_randomized : Assumptions :=
  [("algorithm", "randomized"), ("emergence", "present"), ("faults", "none"), ("goal", "search"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Kao1996Randomized]** (role "best"), on the variant "One randomized robot on $m$ rays", under the assumptions algorithm = randomized, emergence = present, faults = none, goal = search, robots = one, speeds = equal: - agents, memory -, time \\min_{\\gamma>1}\\Bigl(1+\\frac{2}{m}\\cdot\\frac{1+\\gamma+\\dots+\\gamma^{m-1}}{\\ln\\gamma}\\Bigr).  Introductory and current best (SmartCow): a random permutation of the rays, a random initial distance, then the rays in cyclic order with turning distances growing by the factor $\\gamma$; ratio $1+\\frac{2}{m}\\cdot\\frac{1+\\gamma+\\dots+\\gamma^{m-1}}{\\ln\\gamma}$ for every $\\gamma > 1$ (Theorem 3.1), minimised at the unique root of an equation in $\\gamma$ (Theorem 5.1), and about $3.088\\,m + o(m)$ (Theorem 6.1). For $m = 2$ it is about $4.5911$. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the number `m` of rays (`M.realParam .rays w`).
-- Reviewed rewriting of the survey's value: `1 + γ + … + γ^{m-1}` is written `(γ^m - 1)/(γ - 1)`, the same value for `γ > 1`.
-- The survey's value is read as an **infimum** over strategies (reviewed
-- `infimum`): for every `ε > 0` one algorithm is within `ε` of it; [Kao1996Randomized] reach the value with a continuous random phase, and the model's randomised strategies have finitely many outcomes, so the value is approached and not claimed attained.
-- The claim is read **one value of `μ` at a time** (reviewed `per_value`):
-- for every value in the source's range, one algorithm meets the bound on the
-- admitted instances of that value; the algorithm may read the value, as the
-- source's does.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Kao1996Randomized_rays_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_randomized) : Prop :=
  ∀ μ : ℝ, (∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) = μ) → ∀ ε : ℝ, 0 < ε → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam .rays w) = μ) (fun w => ((⨅ g : Set.Ioi (1 : ℝ), ((1 : ℝ) + (((2 : ℝ) / (M.realParam .rays w)) * (((((g : ℝ) ^ ((M.realParam .rays w) : ℝ)) - (1 : ℝ)) / ((g : ℝ) - (1 : ℝ))) / Real.log ((g : ℝ))))))) + ε)

/-- **Survey lower bound [Ma2026Cyclic]** on the measure `time`: at least \\min_{\\gamma>1}\\Bigl(1+\\frac{2}{m}\\cdot\\frac{1+\\gamma+\\dots+\\gamma^{m-1}}{\\ln\\gamma}\\Bigr).  Bottleneck: unknown distance.  Theorem of Section 6 of [Ma2026Cyclic] (with Propositions 1–3 and Appendix A), a preprint. It writes out the proof of Fact 4 of Kao, Ma, Sipser and Yin, which was left to an unpublished manuscript of 1994; the authors say they rebuilt it from hand-written notes. $\\gamma$ is the factor by which the turning distance grows from one trip to the next. -/
-- The precondition: expected competitive ratio against an oblivious adversary.
-- The precondition: Yao's principle: the target lies on a ray chosen uniformly at random, at a distance $x \\ge 1$ with density $\\varepsilon x^{-(1+\\varepsilon)}$, and $\\varepsilon \\to 0$.
-- The precondition: for strategies that visit the rays in a fixed cyclic order the bound is due to Kao, Ma, Sipser and Yin (Journal of Algorithms 29, 1998; not in the bibliography, not read), as reported by [Kao1996Randomized] and [Ma2026Cyclic].
-- The precondition: [Ma2026Cyclic] show that some optimal deterministic strategy against this distribution is cyclic, so the bound holds for every randomized strategy.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the number `m` of rays (`M.realParam .rays w`).
-- Reviewed rewriting of the survey's value: `1 + γ + … + γ^{m-1}` is written `(γ^m - 1)/(γ - 1)`, the same value for `γ > 1`.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Ma2026Cyclic_rays_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_randomized) : Prop :=
  RNeedsAt M (fun w => (M.realParam .rays w)) (fun _ => True) (fun w => (⨅ g : Set.Ioi (1 : ℝ), ((1 : ℝ) + (((2 : ℝ) / (M.realParam .rays w)) * (((((g : ℝ) ^ ((M.realParam .rays w) : ℝ)) - (1 : ℝ)) / ((g : ℝ) - (1 : ℝ))) / Real.log ((g : ℝ)))))))

/-- **Survey optimality**: the measure `time` of the variant "One randomized robot on $m$ rays" is tight.  Exact, if the bound of Kao, Ma, Sipser and Yin for cyclic strategies (not read) is accepted; the step from cyclic to all strategies is in a preprint [Ma2026Cyclic]. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
def obligation_optimal_time_rays_randomized (M : Model) (hassumptions : M.assumptions = assumptions_rays_randomized) : Prop :=
  (∀ μ : ℝ, (∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) = μ) → ∀ ε : ℝ, 0 < ε → RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (M.realParam .rays w) = μ) (fun w => ((⨅ g : Set.Ioi (1 : ℝ), ((1 : ℝ) + (((2 : ℝ) / (M.realParam .rays w)) * (((((g : ℝ) ^ ((M.realParam .rays w) : ℝ)) - (1 : ℝ)) / ((g : ℝ) - (1 : ℝ))) / Real.log ((g : ℝ))))))) + ε)) ∧ RNeedsAt M (fun w => (M.realParam .rays w)) (fun _ => True) (fun w => (⨅ g : Set.Ioi (1 : ℝ), ((1 : ℝ) + (((2 : ℝ) / (M.realParam .rays w)) * (((((g : ℝ) ^ ((M.realParam .rays w) : ℝ)) - (1 : ℝ)) / ((g : ℝ) - (1 : ℝ))) / Real.log ((g : ℝ)))))))

end rays_randomized

end linear_search

end Claims
