module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `asynchronous` of the family `leader-election-amoebots`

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

section asynchronous
-- Variant "Stationary, asynchronous, no orientation, no holes".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, scheduler = weak, shape = simply-connected. -/
def assumptions_asynchronous : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("scheduler", "weak"), ("shape", "simply-connected")]

-- **Survey result [Briones2023Asynchronous]** (role "best"), on the variant "Stationary, asynchronous, no orientation, no holes", under the assumptions memory = constant, movement = stationary, scheduler = weak, shape = simply-connected: - agents, memory -, time \\text{finite}.  Introductory and current best (Corollary 6): the sequential algorithm transformed by the concurrency control framework [Daymude2023Canonical]; the paper says its runtime \"has not yet been analyzed\".
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): [Briones2023Asynchronous] Cor. 6
-- (p. 16) needs neighbour Read/Write of public memory and persistent orientations (p. 3) and the
-- Lock-based concurrency control of [Daymude2023Canonical] (§7, p. 15); the matter engine has none
-- of them (engine findings E1, E2, E4).  The deterministic reading is false over the generated model
-- by E1 (T272.rows_false, ownscratch/lane3/t272/Sanity.lean: no program solves the admitted
-- two-particle line).  The restatement (after the engine follow-up) reads the goal
-- `GoalIrrevocable` (Survey/LeaderElectionAmoebots/Goal.lean) and the moves row reads `M.onMoves`.

-- **Survey optimality**: the measure `moves` of the variant "Stationary, asynchronous, no orientation, no holes" is tight.  No moves.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): [Briones2023Asynchronous] Cor. 6
-- (p. 16) needs neighbour Read/Write of public memory and persistent orientations (p. 3) and the
-- Lock-based concurrency control of [Daymude2023Canonical] (§7, p. 15); the matter engine has none
-- of them (engine findings E1, E2, E4).  The deterministic reading is false over the generated model
-- by E1 (T272.rows_false, ownscratch/lane3/t272/Sanity.lean: no program solves the admitted
-- two-particle line).  The restatement (after the engine follow-up) reads the goal
-- `GoalIrrevocable` (Survey/LeaderElectionAmoebots/Goal.lean) and the moves row reads `M.onMoves`.

-- **Survey optimality**: the measure `time` of the variant "Stationary, asynchronous, no orientation, no holes" is unknown.  Runtime not analysed under the asynchronous adversary.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Deterministic leader election in $O(L_{out}+D)$ rounds under a weaker scheduler [Dufoulon2021Efficient].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end asynchronous

end leader_election_amoebots

end Claims
