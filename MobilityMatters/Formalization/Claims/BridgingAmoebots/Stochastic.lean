module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stochastic` of the family `bridging-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BridgingAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace bridging_amoebots
-- The survey's problem `bridging-amoebots`: Bridging
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stochastic
-- Variant "Markov chain, sequential".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, scheduler = sequential. -/
def assumptions_stochastic : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("scheduler", "sequential")]

-- **Survey result [AndresArroyo2018Bridging]** (role "best"), on the variant "Markov chain, sequential", under the assumptions algorithm = randomized, memory = constant, scheduler = sequential: - agents, memory -, time \\text{eventually}.  Introductory and current best for shortcut bridging; the trade-off depends on the gap angle.
-- Not stated (reviewed result, hub task 131): the engine cannot state the source's claim.
-- [AndresArroyo2018Bridging] Thm 3.6 (p.12) and Thms 4.5, 4.9 (pp.19, 22) are about the
-- stationary distribution of a randomised Markov chain (a particle chosen uniformly at random,
-- Alg. M p.9; bias parameters lambda, gamma): for lambda > 2+sqrt(2), gamma > 1 and n large the
-- weighted perimeter is within an alpha-factor of its minimum with all but exponentially small
-- probability, with a gap-angle trade-off on V-shaped land.  The paper's instance
-- (L, O, sigma0, c, alpha) has land, two objects that sigma0 connects and gap sensing (sect.
-- 1.3, p.4); the Matter engine is deterministic, its instance has two bare sites and no land,
-- objects or c, and its view is occupancy only.  The deterministic reading `ClaimT
-- model_stochastic .finite .finite .finite .finite` is false over the generated model: one
-- particle cannot cover two distinct sites (scratch `T131.bridging_row_false`,
-- ownscratch/t131/Sanity.lean), an instance the paper excludes.  Needs a randomised amoebot
-- engine with land, objects and the weighted perimeter (follow-up of task 131).

-- **Survey result [Oh2024Bridge]** (role "other"), on the variant "Markov chain, sequential", under the assumptions algorithm = randomized, memory = constant, scheduler = sequential: - agents, memory -, time \\text{eventually}.  A single bridge almost certainly forms for large biases; occupancy-chain technique.
-- Not stated (reviewed result, hub task 131): the engine cannot state the source's claim.
-- [Oh2024Bridge]: "a single bridge almost certainly forms when eta and beta are sufficiently
-- large" (abstract, p.1; Thm 5 p.9, Thm 10 and Cor. 11 p.12) is a property of the stationary
-- distribution of a randomised chain on a w x h region with a scent gradient, analysed through
-- an occupancy chain with possibly several particles per site (p.3).  The Matter engine is
-- deterministic and has no region, gradient or bias parameters.  The deterministic reading
-- (the statement of row 0) is false over the generated model (scratch
-- `T131.bridging_row_false`).  Needs a randomised amoebot engine (follow-up of task 131).

-- **Survey optimality**: the measure `moves` of the variant "Markov chain, sequential" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Markov chain, sequential" is unknown.  Mixing time not bounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end stochastic

end bridging_amoebots

end Claims
