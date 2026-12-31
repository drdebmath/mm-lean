module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot_holes` of the family `leader-election-amoebots`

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

section silbot_holes
-- Variant "SILBOT with holes".

/-- The variant's assumptions, as the survey records them: memory = oblivious, movement = moving, scheduler = weak. -/
def assumptions_silbot_holes : Assumptions :=
  [("memory", "oblivious"), ("movement", "moving"), ("scheduler", "weak")]

-- **Survey result [DAngelo2020Silent]** (role "best"), on the variant "SILBOT with holes", under the assumptions memory = oblivious, movement = moving, scheduler = weak: - agents, memory -, time O(n^2).  Conditions the survey records for this result: exterior awareness: a particle tells an empty node in a hole from an exterior empty node within its view; 2-hop view.  Introductory and current best: Algorithm CHLE (Theorem 3) fills the holes (compaction: the configuration becomes simply connected) while electing at most three leaders; on hole-free configurations it behaves as LESC.
-- Not stated (hub task 275, coordinator ruling of 25 Nov 2026): [DAngelo2020Silent] Thm 3
-- (p. 207630): Algorithm CHLE, from "any connected configuration of contracted particles",
-- terminates after O(n^2) rounds; it needs Exterior Awareness (Def. 3, p. 207629), which is not an
-- assumption of this variant (memory, movement and scheduler only) and has no reading in the engine;
-- the split of `silbot-holes` into a plain and an exterior-awareness variant awaits the user's
-- survey-data decision.
-- Its leaders are "one, two or three mutually adjacent" particles (Def. 1, p. 207623), read off the
-- shape: a particle is a LEADER if it is CONTRACTED with at most two other contracted adjacent
-- particles, a NON-LEADER if it is EXPANDED (p. 207623); the paper notes that a single leader needs
-- randomization or a sequential scheduler (p. 207623, citing [23]).  The algorithm reads a 2-hop view
-- (p. 207621; "without communication, 1-hop visibility is not enough for a particle to decide
-- whether it is a LEADER", p. 207623) and expands toward occupied nodes, irrevocably, with forced
-- contraction and connectivity over occupied and semi-occupied nodes (pp. 207622-3).  The matter
-- engine has a 1-hop view (`AmpView`), expansion only into an empty node, revocable (`contractHead`),
-- connectivity over occupied nodes (engine finding SILBOT: hub task 132 D11/D12, hub task 134 D4/D5),
-- and the model reads the leader from the program state (E6).  False over the generated model by
-- N1 of hub task 273 (`ObliviousNoElection.not_solves_of_oblivious`, Survey/LeaderElectionAmoebots/ObliviousNoElection.lean):
-- an oblivious program has one state, so all particles agree and no program solves the admitted
-- two-particle line.  Restate after the planned hub task 145 (SILBOT move semantics: 2-hop view,
-- exterior awareness, committed expansion, semi-occupied nodes, stale views) and the per-variant goal
-- fix: `GoalSilbotLeaders` (Goal.lean) with `leader := contracted`, at most three mutually adjacent
-- leaders (a unique leader is stronger than Def. 1), connectivity over occupied and semi-occupied
-- nodes, and the contracted start `InitiallyContracted` (E3).

-- **Survey lower bound [DAngelo2020Silent]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  Theorem 2: every move some particle could be instructed to make disconnects the system under some schedule.
-- The precondition: a connected configuration with a hole in which groups of particles have identical 2-hop views.
-- The precondition: the adversary activates each such set simultaneously, each particle twice in a row.
-- The precondition: the system must stay connected.
-- The precondition: holds even with unlimited memory and chirality.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey optimality**: the measure `moves` of the variant "SILBOT with holes" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "SILBOT with holes" is impossible.  Impossible in plain SILBOT; with exterior awareness $O(n^2)$ rounds and no lower bound.
-- Not stated (hub task 275, coordinator ruling of 25 Nov 2026): the plain `QuestionT` holds over the
-- generated model only by N1 of hub task 273 (`ObliviousNoElection.not_solves_of_oblivious`, Survey/LeaderElectionAmoebots/ObliviousNoElection.lean):
-- no oblivious program elects for n >= 2.  It does not hold by [DAngelo2020Silent] Thm 2
-- (p. 207628), so booking it would be a vacuous PROVED.  Thm 2 ("PLE cannot be solved without
-- disconnecting the set of particles.  This holds even if the particles are endowed with unlimited
-- memory and chirality") assumes no exterior awareness, kept connectivity and SILBOT's irrevocable
-- expansions; Lean programs may revoke and hand over, so it does not transfer to the engine even
-- with the goal fixed.  Over one model it also contradicts the variant's result row (Thm 3, with
-- exterior awareness).  Restate as `QuestionOnT` on the hole class of a plain (no exterior
-- awareness) variant after the planned hub task 145, the goal fix (`GoalSilbotLeaders`,
-- `leader := contracted`) and the survey-data split of `silbot-holes`.

-- **Open question of the survey**: Can SILBOT particles elect leaders from configurations with holes if the system may disconnect temporarily, without exterior awareness? The impossibility of [DAngelo2020Silent] assumes that connectivity is preserved.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end silbot_holes

end leader_election_amoebots

end Claims
