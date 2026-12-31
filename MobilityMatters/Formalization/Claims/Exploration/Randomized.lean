module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section randomized
-- Variant "Randomized exploration when $n$ is known".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, direction = undirected, dynamics = static, knowledge = bound-n, termination = stop. -/
def assumptions_randomized : Assumptions :=
  [("algorithm", "randomized"), ("direction", "undirected"), ("dynamics", "static"), ("knowledge", "bound-n"), ("termination", "stop")]

-- **Survey result [Aleliunas1979Random]** (role "best"), on the variant "Randomized exploration when $n$ is known", under the assumptions algorithm = randomized, direction = undirected, dynamics = static, knowledge = bound-n, termination = stop: - agents, memory O(\\log n), time O(mn).  Conditions the survey records for this result: expected time; stops correctly with constant probability (Monte Carlo).  Expected cover time at most $2m(n-1)$ from any start (Theorem 4). Running the walk for a multiple of that many steps with an $O(\\log n)$-bit counter gives the Monte Carlo agent.
-- Not stated (hub task 237, ruling of 22 Nov 2026; engine finding E1): the variant has no model.
-- The graph-agent engine has no random source (scripts/generate_models.py, UNIMPLEMENTED_VALUES
-- ("algorithm", "randomized"): "a randomized algorithm would be read as a deterministic one"),
-- and the deterministic `ClaimT` shape cannot express an expected time or a correct stop with
-- constant probability.  [Aleliunas1979Random] Thm 4 (p. 219): the expected cover time of a random
-- walk on a connected undirected graph is at most 2e(n-1) from any start; the source's model is a
-- probabilistic log-space Turing machine.  The Monte Carlo agent (walk c·m·n steps with an
-- O(log n)-bit counter, then stop) is derived from Thm 4 by Markov's inequality, not stated in the
-- source.  Needs a randomised graph-agent engine (expected-time and success-probability claims).

-- **Survey optimality**: the measure `memory` of the variant "Randomized exploration when $n$ is known" is unknown.  No lower bound recorded for randomized agents.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Randomized exploration when $n$ is known" is unknown.  No lower bound recorded for randomized agents.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the memory needed by a randomized agent that must stop correctly with high probability, as a function of $n$?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end randomized

end exploration

end Claims
