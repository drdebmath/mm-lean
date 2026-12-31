module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rays_two_sr_away_speed` of the family `moving-target-search`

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

section rays_two_sr_away_speed
-- Variant "$m$ rays, a sender and a receiver, away, $u$ known".

/-- The variant's assumptions, as the survey records them: communication = sr, direction = away, faults = none, knowledge = speed, robots = two, speeds = equal. -/
def assumptions_rays_two_sr_away_speed : Assumptions :=
  [("communication", "sr"), ("direction", "away"), ("faults", "none"), ("knowledge", "speed"), ("robots", "two"), ("speeds", "equal")]

/-- **Survey result [Jawhar2026Capturing]** (role "best"), on the variant "$m$ rays, a sender and a receiver, away, $u$ known", under the assumptions communication = sr, direction = away, faults = none, knowledge = speed, robots = two, speeds = equal: - agents, memory -, time \\frac{2}{1-u}+\\frac{(m-1)(1+u^2)}{(1+u)(1-u)}\\Bigl(\\frac{(m+1)(1+u)}{(m-1)(1-u)}\\Bigr)^{(m+1)/2}\\ (m \\text{ odd}).  Introductory and best for odd $m$ (Algorithm 4, Theorem 3.2); 10 for $m = 3$, $u = 0$. For even $m$ the paper uses the face-to-face algorithm. Preprint. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the number `m` of rays (`M.edges w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Jawhar2026Capturing_rays_two_sr_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_sr_away_speed) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => Odd (M.edges w)) (fun w => ((2 : ℝ) / ((1 : ℝ) - (M.realParam .targetSpeed w))) + ((((((M.edges w : ℕ) : ℝ) - (1 : ℝ)) * ((1 : ℝ) + ((M.realParam .targetSpeed w) ^ 2))) / (((1 : ℝ) + (M.realParam .targetSpeed w)) * ((1 : ℝ) - (M.realParam .targetSpeed w)))) * ((((((M.edges w : ℕ) : ℝ) + (1 : ℝ)) * ((1 : ℝ) + (M.realParam .targetSpeed w))) / ((((M.edges w : ℕ) : ℝ) - (1 : ℝ)) * ((1 : ℝ) - (M.realParam .targetSpeed w)))) ^ (((((M.edges w : ℕ) : ℝ) + (1 : ℝ)) / (2 : ℝ)) : ℝ))))

/-- **Survey lower bound [Jawhar2026Capturing]** on the measure `time`: at least m.  Bottleneck: unknown ray.   -/
-- The precondition: Lemma 4.1.
-- The precondition: any deterministic algorithm with two unit-speed robots.
-- The precondition: the target on the last ray explored.
-- Audit of 25 Nov (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, (M.edges w) ≤ M.time alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: one target does not state a worst case at each ray count, and the ceiling of the claimed ratio can reach m while the real ratio is strictly below m.
-- The survey's record: bound "m"; preconditions "Lemma 4.1"; "any deterministic algorithm with two unit-speed robots"; "the target on the last ray explored".
-- Reviewed 25 Nov 2026 (hub task 288): [Jawhar2026Capturing], equation (1), p. 2, takes the
-- supremum of the competitive ratio over initial distances and target speeds. Lemma 4.1 (§4,
-- p. 11) bounds this real supremum below by m for every admitted ray count m. Read as
-- `RNeedsAt` on `M.cost`, indexed by `M.edges`.
def obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_sr_away_speed) : Prop :=
  RNeedsAt M (fun w => M.edges w) (fun _ => True) (fun w => ((M.edges w : ℕ) : ℝ))

/-- **Survey lower bound [Jawhar2026Capturing]** on the measure `time`: at least (m-1)+2+2\\sqrt2\\ (u = 0).  Bottleneck: one-way communication.   -/
-- The precondition: Theorem 3.3.
-- The precondition: static target.
-- The precondition: adapts Lemmas 26 and 29 of [Czyzowicz2021GroupEvacuation]; the proof is a sketch.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`); the number `m` of rays (`M.edges w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_1 (M : Model) (hassumptions : M.assumptions = assumptions_rays_two_sr_away_speed) : Prop :=
  RNeedsAt M (fun w => ((M.realParam .targetSpeed w), ((M.edges w : ℕ) : ℝ))) (fun w => (M.realParam .targetSpeed w) = (0 : ℝ)) (fun w => ((M.edges w : ℕ) : ℝ) - (1 : ℝ) + (2 : ℝ) + ((2 : ℝ) * Real.sqrt ((2 : ℝ))))

-- **Survey optimality**: the measure `time` of the variant "$m$ rays, a sender and a receiver, away, $u$ known" is gap.  For $m = 3$, $u = 0$: $4+2\\sqrt2 \\approx 6.83$ against 10.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: For even $m \\ge 4$, can a sender and a receiver beat two face-to-face robots, as they do on the line?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rays_two_sr_away_speed

end moving_target_search

end Claims
