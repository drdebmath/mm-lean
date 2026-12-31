module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stochastic` of the family `separation-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/SeparationAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace separation_amoebots
-- The survey's problem `separation-amoebots`: Separation of coloured particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stochastic
-- Variant "Markov chain, sequential".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, scheduler = sequential. -/
def assumptions_stochastic : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("scheduler", "sequential")]

-- **Survey result [Cannon2019Separation]** (role "best"), on the variant "Markov chain, sequential", under the assumptions algorithm = randomized, memory = constant, scheduler = sequential: - agents, memory -, time \\text{eventually}.  Introductory and current best; proofs use cluster expansions and the high-temperature expansion of the Ising model.
-- Not stated (reviewed result, hub task 131): the engine cannot state the source's claim.
-- [Cannon2019Separation] Thm 6.8 (p.21) and Thm 7.10 (p.30) are about the stationary
-- distribution of a randomised chain with bias parameters lambda and gamma (a particle chosen
-- uniformly at random, p.8): for n large the configuration is alpha-compressed, and
-- (beta, delta)-separated (Def. 7.1, p.23), with all but exponentially small probability.
-- The Matter engine is deterministic, starts every particle in one state and never shows a
-- particle its own or a neighbour's colour; its goal `heteroPairs <= h` with a free h is not
-- (beta, delta)-separation.  The deterministic reading `ClaimT model_stochastic .finite
-- .finite .finite .finite` is false over the generated model: with two particles of distinct
-- colours and h = 0 every connected configuration has a heterogeneous adjacent pair
-- (finding S1; scratch `T131.separation_row_false`, ownscratch/t131/Separation.lean), an
-- instance the paper excludes (n large).  Needs a randomised amoebot engine with
-- per-particle colours visible to the particles (follow-up of task 131).

-- **Survey optimality**: the measure `moves` of the variant "Markov chain, sequential" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Markov chain, sequential" is unknown.  Mixing time not bounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Bounds on the convergence (mixing) time.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end stochastic

end separation_amoebots

end Claims
