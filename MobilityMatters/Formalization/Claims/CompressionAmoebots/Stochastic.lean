module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stochastic` of the family `compression-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CompressionAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace compression_amoebots
-- The survey's problem `compression-amoebots`: Compression
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stochastic
-- Variant "Markov chain, sequential".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, scheduler = sequential. -/
def assumptions_stochastic : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("scheduler", "sequential")]

-- **Survey result [Cannon2016Compression]** (role "best"), on the variant "Markov chain, sequential", under the assumptions algorithm = randomized, memory = constant, scheduler = sequential: - agents, memory -, time \\text{eventually}.  Introductory and current best; with all but exponentially small probability.
-- Not stated (reviewed result, hub task 131): the engine cannot state the source's claim.
-- [Cannon2016Compression] Thm 4.5 (p.28): for any alpha > 1 and lambda > lambda* =
-- (2+sqrt(2))^(alpha/(alpha-1)) there are n* and zeta < 1 such that for n > n* the stationary
-- distribution of the randomised chain M (a particle and a neighbouring location chosen
-- uniformly at random, sect. 3.1 p.11) gives P(p(sigma) >= alpha * pmin) < zeta^sqrt(n).
-- The Matter engine is deterministic; alpha is in its instance and the program is chosen
-- before it, so the deterministic reading `ClaimT model_stochastic .finite .finite .finite
-- .finite` asks one program to reach a minimum-perimeter configuration from every connected
-- start, for every n, under every fair sequential schedule: a deterministic shape-formation
-- statement the paper does not make (neither proved nor refuted here).  Needs a randomised
-- amoebot engine with the bias parameter lambda (follow-up of task 131).

-- **Survey optimality**: the measure `moves` of the variant "Markov chain, sequential" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Markov chain, sequential" is unknown.  Mixing time not bounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Behaviour for $2.17 \\le \\lambda \\le 2+\\sqrt2$, and bounds on the convergence time.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end stochastic

end compression_amoebots

end Claims
