module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized_stationary` of the family `leader-election-amoebots`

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

section randomized_stationary
-- Variant "Stationary, randomized, sequential, holes allowed".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, memory = constant, movement = stationary, scheduler = sequential. -/
def assumptions_randomized_stationary : Assumptions :=
  [("algorithm", "randomized"), ("memory", "constant"), ("movement", "stationary"), ("scheduler", "sequential")]

-- **Survey result [Warner2026FaultTolerant]** (role "best"), on the variant "Stationary, randomized, sequential, holes allowed", under the assumptions algorithm = randomized, memory = constant, movement = stationary, scheduler = sequential: - agents, memory -, time O(n\\log n).  Conditions the survey records for this result: neighbours know their relative orientation: the rotation or reflection of the lattice that maps one particle's local directions to the other's; with high probability; crash-recovery faults allowed; time counted after the last crash.  Introductory and current best, as stated in Section 3.2 without proof (a brief announcement). Every candidate is the root of a tree. In each phase every root flips a coin, and a tree whose root flipped 0 attaches to a neighbouring tree whose root flipped 1, so a constant fraction of the candidates disappears in expectation and $O(\\log n)$ phases suffice with high probability. A solitude check certifies that one tree remains: particles compute their coordinates relative to their root bit by bit and compare them across each edge. The paper says \"runtime\" without naming the unit.
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026): false over the model by E1
-- (two-particle line, audit 274): two contracted particles on a line whose private frames differ by
-- a half-turn have equal occupancy views, and with no neighbour reads and no movement the fair
-- round-robin sequential run keeps their states equal after every pair of steps, so no program keeps
-- one leader; the falsity is the engine's (E1), not the paper's.  Also not faithful:
-- [Warner2026FaultTolerant] §3.2 (p. 25:3) asserts an O(n log n) "runtime bound with high probability
-- after the last crash" without a proof and without naming the runtime unit; the bound needs coins
-- ("a constant fraction of candidates disappears in expectation ... O(log n) phases suffice with high
-- probability"), which the engine lacks (matter finding 2); the particles read their neighbours'
-- states and know the relative orientation across each occupied edge (§2 pp. 25:2-25:3), which the
-- engine lacks (E1); crashes clear memory into a detectable state and progress is measured after the
-- last of finitely many crashes, which is NOT FORMALISED (the model has `faultBudget := 0`); the
-- paper also covers the FCC lattice, outside the 2D engine; and its goal is that one particle
-- irreversibly declares leader and all others declare non-leader (§2.4), not the family goal (E6).
-- Restate after the randomised amoebot engine (hub task 143), the engine follow-up (hub task 144:
-- neighbour reads, relative orientations; the two-particle line is its regression example) and the
-- per-variant goal readings of leader-election-amoebots (hub task 1376), with a crash-recovery
-- environment if one is formalised.

-- **Survey optimality**: the measure `moves` of the variant "Stationary, randomized, sequential, holes allowed" is tight.  No moves.
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026; retired, hub task 151 drops it): the
-- row was stated on the time slot (`Bound.exact 0` on the rounds; contract M1 of hub task 275), and
-- it is false over the model by E1 (two-particle line, audit 274: no program solves the admitted
-- two-particle start); a restatement on `M.onMoves` is equally false by E1.  The record's "No moves"
-- is [Warner2026FaultTolerant] §3.2 (p. 25:3; candidate trees merge and solitude is verified without
-- physical movement) with `movesTotal_eq_zero_of_stationary`.  Restate on `M.onMoves` after the
-- randomised amoebot engine (hub task 143) and the engine follow-up (hub task 144).

-- **Survey optimality**: the measure `time` of the variant "Stationary, randomized, sequential, holes allowed" is unknown.  No lower bound; the upper bound is stated without proof.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Prove the $O(n\\log n)$ bound with high probability that [Warner2026FaultTolerant] states without proof, and give a lower bound on rounds.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Can stationary randomized particles without a common orientation elect a unique leader on configurations with holes under the strong or the weak scheduler, which let several particles act at the same time?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end randomized_stationary

end leader_election_amoebots

end Claims
