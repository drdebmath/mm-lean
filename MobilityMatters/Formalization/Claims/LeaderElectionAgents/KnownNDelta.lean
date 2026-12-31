module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `known_n_delta` of the family `leader-election-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_agents
-- The survey's problem `leader-election-agents`: Leader election by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section known_n_delta
-- Variant "Knowing $n$ and $\\Delta$".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = n-delta, timing = sync. -/
def assumptions_known_n_delta : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("knowledge", "n-delta"), ("timing", "sync")]

-- **Survey result [Kshemkalyani2026Leader]** (role "best"), on the variant "Knowing $n$ and $\\Delta$", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = n-delta, timing = sync: - agents, memory O(\\log n), time O(n\\log^2 n+D\\Delta\\log n).  Theorem 1 (Lemma 2): disperse in $O(n\\log^2 n)$ rounds [Sudo2024NearLinear], knowing $n$ to detect the end, then flood the largest ID over the ID-bit schedule. The abstract omits the $\\log n$ factor of the second term. From a rooted start $O(n\\log n+D\\Delta\\log n)$ rounds, from a dispersed start $O(D\\Delta\\log n)$ (Remark 1).
-- Not stated (reviewed result, hub task 271, coordinator ruling of 18 Nov 2026, R6): no model.
-- [Kshemkalyani2026Leader] Theorem 1 (Lemma 2): O(n log^2 n + D Delta log n) rounds, O(log n) bits, k = n,
-- with n and Delta known (p.6: the true values) and the constant c of the identifier range known.
-- The graph-agent engine has no knowledge value that gives the program n and Delta: the generator
-- skips `knowledge = n-delta` (`Survey/LeaderElectionAgents/Models.lean`, variants with no model), so a
-- proposition over an arbitrary `M` with these assumptions would be decided by a junk model.
-- Restated by planned hub task 141 (knowledge n-delta and the known-n-delta models).

-- **Survey optimality**: the measure `memory` of the variant "Knowing $n$ and $\\Delta$" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Knowing $n$ and $\\Delta$" is unknown.  No lower bound. From an arbitrary start, the $O(n)$ rounds without knowledge [Chand2026MDS] carry over to this setting and dominate the bound recorded here, as does $O(n\\log^2 n)$ [Kshemkalyani2025NearLinear].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end known_n_delta

end leader_election_agents

end Claims
