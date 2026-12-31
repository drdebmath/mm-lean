module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Assemble.Matter.HolesRuntime

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `oblivious_direction` of the family `leader-election-amoebots`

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

section oblivious_direction
-- Variant "Oblivious, common compass, holes allowed".

/-- The variant's assumptions, as the survey records them: memory = oblivious, movement = moving, orientation = full, scheduler = sequential. -/
def assumptions_oblivious_direction : Assumptions :=
  [("memory", "oblivious"), ("movement", "moving"), ("orientation", "full"), ("scheduler", "sequential")]

/-- **Survey result [Chalopin2026Holes]** (role "best"), on the variant "Oblivious, common compass, holes allowed", under the assumptions memory = oblivious, movement = moving, orientation = full, scheduler = sequential: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: unfair sequential scheduler with atomic moves.  Introductory and current best; silent self-stabilising. -/
-- [Chalopin2026Holes] Thm 1 (p. 17), on the source runtime of hub task #2981
-- (`MobilityMatters.Assemble.Matter.HolesRuntime`): starts with holes and expanded particles,
-- one common compass (p. 7), the two-endpoint view with the same-particle bit (N2, p. 6), one
-- atomic contract-then-expand move (N3, p. 7), the unfair sequential scheduler (pp. 7-8), every
-- configuration connected and a silent unique positional leader (`VariantGoals.Holes.Goal`).
-- The row does not read `M`: the generated model of the variant keeps engine findings N1-N3.
-- STATED ONLY.
def obligation_Chalopin2026Holes_oblivious_direction_0 (M : Model) (hassumptions : M.assumptions = assumptions_oblivious_direction) : Prop :=
  MobilityMatters.Assemble.Matter.HolesRuntime.ClaimHoles

-- **Survey optimality**: the measure `moves` of the variant "Oblivious, common compass, holes allowed" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Oblivious, common compass, holes allowed" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end oblivious_direction

end leader_election_amoebots

end Claims
