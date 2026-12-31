module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `sequential_stationary` of the family `leader-election-amoebots`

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

section sequential_stationary
-- Variant "Stationary, sequential, no orientation, no holes".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, scheduler = sequential, shape = simply-connected. -/
def assumptions_sequential_stationary : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("scheduler", "sequential"), ("shape", "simply-connected")]

/-- **Survey result [Briones2023Asynchronous]** (role "best"), on the variant "Stationary, sequential, no orientation, no holes", under the assumptions memory = constant, movement = stationary, scheduler = sequential, shape = simply-connected: - agents, memory -, time O(n).  Conditions the survey records for this result: unfair sequential adversary.  Introductory and current best (Theorem 3 and Corollary 4). -/
-- [Briones2023Asynchronous] Thm 3 p. 14 / Cor. 4 p. 15 (2D), on the source runtime (hub #3734).
-- Fair sequential activations; the paper's adversary is unfair (p. 4).
-- Time in activation epochs; each epoch contains a round of the paper (p. 4).  STATED ONLY.
def obligation_Briones2023Asynchronous_sequential_stationary_0 (M : Model) (hassumptions : M.assumptions = assumptions_sequential_stationary) : Prop :=
  ClaimT M Bound.finite Bound.finite Bound.finite (Bound.bigO (fun w => M.team w))

-- **Survey optimality**: the measure `moves` of the variant "Stationary, sequential, no orientation, no holes" is tight.  No moves.
-- Not stated (coordinator ruling of 23 Dec 2026, hub task 3734): a program of the source runtime
-- `Assemble/Matter/SequentialStationaryRuntime.lean` cannot move, so its move count is 0 for every
-- program (`moveCount_eq_zero`) and the row would be a vacuous PROVED.  Over the generic model the
-- row is false by engine finding E1 (hub task 275, T275.rows_false).

-- **Survey optimality**: the measure `time` of the variant "Stationary, sequential, no orientation, no holes" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end sequential_stationary

end leader_election_amoebots

end Claims
