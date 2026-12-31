module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `deterministic_none` of the family `leader-election-amoebots`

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

section deterministic_none
-- Variant "Deterministic, no orientation".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = moving, scheduler = strong. -/
def assumptions_deterministic_none : Assumptions :=
  [("memory", "constant"), ("movement", "moving"), ("scheduler", "strong")]

-- **Survey result [Emek2019Deterministic]** (role "best"), on the variant "Deterministic, no orientation", under the assumptions memory = constant, movement = moving, scheduler = strong: - agents, memory -, time O(L_{out}n^2).  Introductory and current best; also yields agreement on chirality.
-- Not stated (hub task 273, coordinator ruling of 25 Nov 2026, Q1): [Emek2019Deterministic]'s boundary
-- detection, segment counts and pull chains (Thm 13 p. 23, Thm 14 p. 31) read and write the neighbours'
-- per-port memory (p. 5: "P reads the memories of adjacent particles"; fn. 6 p. 6), keep per-node
-- state in an expanded particle (p. 6) and use atomic push and pull handovers under permanent
-- connectivity (p. 6, p. 16); the matter engine has no communication (engine finding E1), a head-only
-- view (N2), a split pull with no push (N5) and re-chosen orientations (E2), so the algorithm cannot
-- run.  The engine also asks less (no termination, G1, against "Design a terminating algorithm"
-- §1.1.4 p. 7) and admits expanded starts (E3, against p. 3 "initially contracted").  Not refuted and
-- not false: the generated `ClaimT ... finite` cannot be compared with the paper in either direction
-- (the team-2 protocol `TeamShapes.proof_Emek2019Deterministic_deterministic_none_0_team2` signals by
-- movement).  Prerequisite: planned hub task 144 (matter engine: neighbour-readable constant memory,
-- atomic handover) with N2 (two-endpoint view, per-node state), N5 (push and pull), E3
-- (`InitiallyContracted` as the family input), the terminating goal `GoalIrrevocable`
-- (Survey/LeaderElectionAmoebots/Goal.lean) and L_out as a model measure for O(L_out n^2).

-- **Survey optimality**: the measure `moves` of the variant "Deterministic, no orientation" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Deterministic, no orientation" is gap.  Far from the linear bound known with chirality.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Deterministic leader election without chirality in linear time.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end deterministic_none

end leader_election_amoebots

end Claims
