module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized_chirality` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_amoebots
-- The survey's problem `leader-election-amoebots`: Leader election in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section randomized_chirality
-- Variant "Randomized, with chirality".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, movement = moving, orientation = chirality, scheduler = strong. -/
def assumptions_randomized_chirality : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("movement", "moving"), ("orientation", "chirality"), ("scheduler", "strong")]

-- **Survey result [Derakhshandeh2015Leader]** (role "introductory"), on the variant "Randomized, with chirality", under the assumptions algorithm = randomized, memory = constant, movement = moving, orientation = chirality, scheduler = strong: - agents, memory -, time O(L_{max}).  Expected rounds; $L_{max}$ is the longest boundary.
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026): not statable faithfully; no falsity
-- is claimed.  [Derakhshandeh2015Leader] Theorem 2 (§3.4 p. 11: "Algorithm 1 requires O(Lmax) rounds
-- on expectation") is an expected bound, with Lmax the length of the longest boundary, proved in a
-- simplified cycle model under the assumption "that phases still progress in lockstep" with
-- cycle-wide knowledge (§3 pp. 7-8); the asynchronous constant-memory local protocol (§3.5) has no
-- analysis in the paper.  The paper's particles share bond memory that "can be read and written by
-- both particles" (p. 2) and toss coins (§3.2, §3.5); they start contracted with empty memory
-- (§1.2 pp. 4-5), and the leader knows it is the only one (p. 5).  The matter engine has no
-- communication or neighbour memory (engine finding E1), no random runs and so no expectation (matter
-- finding 2), admits expanded starts (E3), reads the family goal, an eventual leader flag without an
-- irrevocable declaration (E6), and has no measure Lmax; the generated row put `Bound.finite` in every
-- slot.  Restate after the randomised amoebot engine (hub task 143: coins, expectation), the engine
-- follow-up (hub task 144: E1 with shared bond memory, E3 with `InitiallyContracted`), the
-- per-variant goal readings of leader-election-amoebots (hub task 1376: an irrevocable declaration)
-- and the boundary-length measures owed from hub task 273 (C2).

-- **Survey result [Daymude2017Improved]** (role "best"), on the variant "Randomized, with chirality", under the assumptions algorithm = randomized, memory = constant, movement = moving, orientation = chirality, scheduler = strong: - agents, memory -, time O(n).  With high probability; restated as $O(L_{out}+D)$ by [Dufoulon2021Efficient].
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026): not statable faithfully; no falsity
-- is claimed.  [Daymude2017Improved] Corollary 3 (p. 22: "O(n) rounds, w.h.p.", with probability at
-- least 1 - n^(-c), c > 1, §1 p. 2 n. 3) follows from Theorem 2 (p. 21, O(L) w.h.p., L the outer
-- boundary length); Corollary 4 (p. 25) adds termination of all particles in O(L + D) w.h.p.  The
-- particles are anonymous with constant memory and no estimate of n, have fixed local ports with a
-- common chirality and memory that neighbours read and write (§1.1 pp. 2-3), start connected,
-- contracted and with empty memories (§1.3 p. 4; expanded starts only by the simulation of
-- Appendix A.1 p. 25), use coin flips, and the leader declares irreversibly while no other particle
-- ever declares (§1.3 p. 4).  The matter engine has no communication or neighbour memory (engine
-- finding E1), no random runs and so no w.h.p. statement (matter finding 2), admits expanded starts
-- with no simulation semantics (E3), and reads the family goal without an irrevocable declaration
-- (E6); the generated row read `Bound.bigO M.size` on universally successful deterministic runs.
-- Restate after the randomised amoebot engine (hub task 143: coins, w.h.p.), the engine follow-up
-- (hub task 144: E1 with shared memory, E3 with `InitiallyContracted`) and the per-variant goal
-- readings of leader-election-amoebots (hub task 1376: an irrevocable declaration); L and D as model
-- measures are owed from hub task 273 (C2).

-- **Survey optimality**: the measure `moves` of the variant "Randomized, with chirality" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Randomized, with chirality" is unknown.  No proven lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end randomized_chirality

end leader_election_amoebots

end Claims
