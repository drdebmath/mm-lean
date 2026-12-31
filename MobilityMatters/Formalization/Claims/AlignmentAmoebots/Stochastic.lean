module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stochastic` of the family `alignment-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/AlignmentAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace alignment_amoebots
-- The survey's problem `alignment-amoebots`: Alignment
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section stochastic
-- Variant "Markov chain, sequential".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, scheduler = sequential. -/
def assumptions_stochastic : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("scheduler", "sequential")]

-- **Survey result [Kedia2022Alignment]** (role "best"), on the variant "Markov chain, sequential", under the assumptions algorithm = randomized, memory = constant, scheduler = sequential: - agents, memory -, time \\text{eventually}.  Introductory and current best; simply connected and unconstrained settings.
-- Not stated (reviewed result, hub task 131): the engine cannot state the source's claim.
-- [Kedia2022Alignment] Thm 11 (p.17) is about the stationary distribution of a randomised
-- Markov chain (Potts weights, bias parameters; each particle activated uniformly at random
-- by a Poisson clock, sect. 3 p.7): for 1/2 < eta < 1, 1 < alpha < alpha* and gamma > gamma*,
-- conditioned on an alpha-compressed boundary, the probability of not being (1-eta)-aligned
-- (Def. 10, p.17) is exponentially small.  The Matter engine is deterministic (no coins and no
-- Markov chain; `algorithm = randomized` is a label only), starts every particle in the
-- program's one initial state and shows a particle no neighbour state, so no spin can be
-- compared.  The deterministic reading `ClaimT model_stochastic .finite .finite .finite
-- .finite` is trivially true: every run meets `AlignmentTask` at round 0, all spins being
-- equal (scratch `T131.alignment_task_trivial`, ownscratch/t131/Sanity.lean), so stating it
-- would give a vacuous PROVED.  Needs a randomised amoebot engine with per-particle initial
-- spins (q >= 2 in the instance) and neighbour-readable state (follow-up of task 131).

-- **Survey optimality**: the measure `moves` of the variant "Markov chain, sequential" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Markov chain, sequential" is unknown.  Mixing time not bounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end stochastic

end alignment_amoebots

end Claims
