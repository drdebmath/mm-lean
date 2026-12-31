module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `stationary_direction` of the family `leader-election-amoebots`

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

section stationary_direction
-- Variant "Stationary, common direction, no chirality".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, orientation = direction, scheduler = strong. -/
def assumptions_stationary_direction : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("orientation", "direction"), ("scheduler", "strong")]

-- **Survey result [Chalopin2026Stationary]** (role "best"), on the variant "Stationary, common direction, no chirality", under the assumptions memory = constant, movement = stationary, orientation = direction, scheduler = strong: - agents, memory -, time O(n^3).  Introductory and current best (Section 6); implicit termination, unique leader, deterministic, stationary.
-- Not stated (hub task 276, coordinator ruling of 25 Nov 2026): [Chalopin2026Stationary]'s algorithm
-- (§5; §6 p. 20: "our algorithm works in O(n^3) activation units") passes messages between
-- neighbours (p. 4: "they can communicate with particles at distance one by exchanging messages
-- ... both p and p' know the ports m is sent and received through") and detects common chirality
-- by them (Notes 1-3, pp. 4-5).  The matter engine has no communication (engine finding E1),
-- re-chooses each particle's chirality every round (E2), admits expanded starts (E3, against p. 4:
-- "each of the nodes in this subset contains exactly one particle"), and its goal has neither
-- irrevocability nor silence (G1, against p. 2: "a unique particle eventually switches its state to
-- leader and no particle ever changes state again").  False over the generated model by E1
-- (twin configuration: a connected start of 16 contracted particles with a one-node hole, symmetric
-- under a reflection that fixes direction 0, whose twin particles have equal local views under a
-- fixed common direction; with no communication and no movement the round-robin sequential run keeps
-- twins in equal states, so the leaders come in pairs; argued in audit 276, views checked by the
-- reviewer).  Restate after the engine follow-up (hub task 144: E1, and E3 with
-- `InitiallyContracted`) and the per-variant-goal task of leader-election-amoebots (a silent,
-- irrevocable goal, "no particle ever changes state again"; `GoalIrrevocable` alone does not ask
-- for silence; a persistent compass, E2).

/-- **Survey lower bound [Chalopin2026Stationary]** on the measure `time`: at least \\text{explicit termination impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: Theorem 1: deterministic algorithms.
-- The precondition: connected configuration with obstacles (holes).
-- The precondition: common direction (one axis), no chirality.
-- The precondition: holds even under a synchronous scheduler.
-- The precondition: implicit termination remains possible.
-- [Chalopin2026Stationary] Theorem 1 p. 6 (explicit termination, fair synchronous scheduler), read on
-- `model_stationary_direction_explicit_sync` (hub task #2983, `ROW_BINDINGS`).  STATED ONLY.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Chalopin2026Stationary_stationary_direction_0 (M : Model) (hassumptions : M.assumptions = assumptions_stationary_direction) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `moves` of the variant "Stationary, common direction, no chirality" is tight.  No moves.
-- Not stated (hub task 276, coordinator ruling of 25 Nov 2026; retired, hub task 151 drops it): the
-- row was stated on the time slot (`Bound.exact 0` on the rounds; contract M1 of hub task 275), and
-- it is false over the generated model by E1 (the twin configuration of this variant's result row:
-- no program solves it).  A restatement on `M.onMoves` would be equally false while every admitted
-- start must be solved.  The record's "No moves" is [Chalopin2026Stationary] p. 4 ("they cannot
-- move") with `movesTotal_eq_zero_of_stationary`.  Restate on `M.onMoves` after the engine follow-up
-- (hub task 144: E1, E3) and the per-variant-goal task of leader-election-amoebots.

-- **Survey optimality**: the measure `time` of the variant "Stationary, common direction, no chirality" is unknown.  No round bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end stationary_direction

end leader_election_amoebots

end Claims
