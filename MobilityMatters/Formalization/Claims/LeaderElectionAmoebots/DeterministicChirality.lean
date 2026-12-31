module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `deterministic_chirality` of the family `leader-election-amoebots`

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

section deterministic_chirality
-- Variant "Deterministic, with chirality".

/-- The variant's assumptions, as the survey records them: connectivity = may-disconnect, memory = constant, movement = moving, orientation = chirality, scheduler = strong. -/
def assumptions_deterministic_chirality : Assumptions :=
  [("connectivity", "may-disconnect"), ("memory", "constant"), ("movement", "moving"), ("orientation", "chirality"), ("scheduler", "strong")]

-- **Survey result [Dufoulon2021Efficient]** (role "best"), on the variant "Deterministic, with chirality", under the assumptions connectivity = may-disconnect, memory = constant, movement = moving, orientation = chirality, scheduler = strong: - agents, memory -, time O(L_{out}+D).  Introductory for linear time and current best; $O(D_A)$, where $D_A$ is the diameter of the area enclosed by the particles (holes included), if particles know whether their boundary is the outer one. The system may temporarily disconnect.
-- Not stated (hub task 273, coordinator ruling of 25 Nov 2026, Q1): [Dufoulon2021Efficient]'s DLE,
-- Collect and OBD (Thm 18 p. 16, Thm 23 p. 19, Thm 41 p. 41) read and write the neighbours' memory and
-- use the neighbours' port numbers (p. 8: "it reads the memories of its neighbors ... updates ... its
-- neighbors' memories"); the matter engine has no communication (engine finding E1), re-chosen
-- orientations (E2), a head-only view of an expanded particle (N2) and a split pull with no push (N5),
-- so the algorithm cannot run.  The engine also asks less than the paper (no termination, G1; the
-- may-disconnect condition read at the program constant `p.bound`, N4, against p. 8 "connected at the
-- beginning and at the end") and admits expanded starts (E3, against p. 8 "connected, non-empty
-- contracted configurations").  Not refuted and not false: the generated `ClaimT ... finite` cannot be
-- compared with the paper in either direction (the team-2 protocol
-- `TeamShapes.proof_Dufoulon2021Efficient_deterministic_chirality_0_team2` signals by movement).
-- Prerequisite: planned hub task 144 (matter engine: neighbour-readable constant memory, atomic
-- handover) with N2 (two-endpoint view, same-particle bit), N4 (end connectivity at stabilisation or
-- termination, not at `p.bound`), E3 (`InitiallyContracted` as the family input), the terminating goal
-- `GoalIrrevocable` (Survey/LeaderElectionAmoebots/Goal.lean) and L_out, D as model measures for
-- O(L_out + D).

-- **Survey optimality**: the measure `moves` of the variant "Deterministic, with chirality" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Deterministic, with chirality" is unknown.  Only an informal $\\Omega(D)$ remark; no proven lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Fast deterministic leader election under weaker (non-atomic) schedulers, and without letting the system disconnect [Dufoulon2021Efficient].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end deterministic_chirality

end leader_election_amoebots

end Claims
