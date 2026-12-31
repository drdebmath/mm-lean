module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `silbot` of the family `leader-election-amoebots`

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

section silbot
-- Variant "Silent oblivious particles (SILBOT)".

/-- The variant's assumptions, as the survey records them: memory = oblivious, movement = moving, scheduler = weak, shape = simply-connected. -/
def assumptions_silbot : Assumptions :=
  [("memory", "oblivious"), ("movement", "moving"), ("scheduler", "weak"), ("shape", "simply-connected")]

/-- **Survey result [DAngelo2020Silent]** (role "best"), on the variant "Silent oblivious particles (SILBOT)", under the assumptions memory = oblivious, movement = moving, scheduler = weak, shape = simply-connected: - agents, memory -, time O(n).  Conditions the survey records for this result: 2-hop view; initial configuration deeply simply connected (e.g. all particles contracted, no holes); no chirality, deterministic.  Introductory and current best: Algorithm LESC (Theorem 1), which only expands particles; an emulation of the erosion of [DiLuna2020Shape] with simpler rules. -/
def obligation_DAngelo2020Silent_silbot_0 (M : Model) (hassumptions : M.assumptions = assumptions_silbot) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

-- **Survey optimality**: the measure `moves` of the variant "Silent oblivious particles (SILBOT)" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Silent oblivious particles (SILBOT)" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end silbot

end leader_election_amoebots

end Claims
