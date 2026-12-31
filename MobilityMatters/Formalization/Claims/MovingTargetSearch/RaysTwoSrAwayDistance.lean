module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays_two_sr_away_distance` of the family `moving-target-search`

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

section rays_two_sr_away_distance
-- Variant "$m$ rays, a sender and a receiver, away, $d$ known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = away, faults = none, knowledge = distance, robots = two, speeds = equal. -/
def assumptions_rays_two_sr_away_distance : Assumptions :=
  [("communication", "sr"), ("direction", "away"), ("faults", "none"), ("knowledge", "distance"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Capturing]** (role "best"), on the variant "$m$ rays, a sender and a receiver, away, $d$ known", under the assumptions communication = sr, direction = away, faults = none, knowledge = distance, robots = two, speeds = equal: - agents, memory -, time O(M)+O\\bigl(M^{2^{(m+1)/2}+1}\\log^2 M\\bigr),\\ M = \\tfrac{1}{1-u}\\ (m \\text{ odd}).  Introductory and best for odd $m$ (Algorithm 5, Theorem 3.4). Preprint. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the number `m` of rays (`M.edges w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
-- An O-term `O(G)` is `C m * max 1 G` (the `max 1` keeps the reading an upper
-- bound where `G` is small or negative), with a constant that **depends on**
-- `m` (reviewed, `o_const_of` of `REAL_PARAM_VARIANTS`): the source's constant hides a factor `4^{m/2}` ([Jawhar2026Capturing], proof of Theorem 2.2: `CR ≤ 1 + u^{2^{(m+2)/2}}·4^{r+m/2}`), and the ratio is at least `m` (Lemma 4.1), so one constant for every `m` would make the row false.
def obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_sr_away_distance) : Prop :=
  ∃ C : ℕ → ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Odd (M.edges w)) (fun w => C (M.edges w) * max 1 ((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))) + C (M.edges w) * max 1 ((((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))) ^ ((((2 : ℝ) ^ (((((M.edges w : ℕ) : ℝ) + (1 : ℝ)) / (2 : ℝ)) : ℝ)) + (1 : ℝ)) : ℝ)) * (Real.log (((1 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ 2)))

/-- **Survey lower bound [Jawhar2026Capturing]** on the measure `time`: at least m.  Bottleneck: unknown ray.   -/
-- The precondition: Lemma 4.1.
-- The precondition: any deterministic algorithm with two unit-speed robots.
-- Audit of 25 Nov (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (M.edges w) ≤ M.time alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: one target does not state a worst case at each ray count, and the ceiling of the claimed ratio can reach m while the real ratio is strictly below m.
-- The survey's record: bound "m"; preconditions "Lemma 4.1"; "any deterministic algorithm with two unit-speed robots".
-- Reviewed 25 Nov 2026 (hub task 288): [Jawhar2026Capturing], equation (1), p. 2, takes the
-- supremum of the competitive ratio over initial distances and target speeds. Lemma 4.1 (§4,
-- p. 11) bounds this real supremum below by m for every admitted ray count m. Read as
-- `RNeedsAt` on `M.cost`, indexed by `M.edges`.
def obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_sr_away_distance) : Prop :=
  RNeedsAt M (fun w => M.edges w) (fun _ => True) (fun w => ((M.edges w : ℕ) : ℝ))

-- **Survey optimality**: the measure `time` of the variant "$m$ rays, a sender and a receiver, away, $d$ known" is gap.  Exponential gap in $m$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end rays_two_sr_away_distance

end moving_target_search

end Claims
