module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `chirality_no_holes` of the family `leader-election-amoebots`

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

section chirality_no_holes
-- Variant "Stationary, chirality, no holes".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, orientation = chirality, scheduler = strong, shape = simply-connected. -/
def assumptions_chirality_no_holes : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("orientation", "chirality"), ("scheduler", "strong"), ("shape", "simply-connected")]

-- **Survey result [Gastineau2019Leader]** (role "best"), on the variant "Stationary, chirality, no holes", under the assumptions memory = constant, movement = stationary, orientation = chirality, scheduler = strong, shape = simply-connected: - agents, memory -, time O(n).  Introductory and current best: $O(r + m_{tree})$ rounds, fewer than $2n$ (Proposition 1). Also computes k-local identifiers; works on the square, triangular and king grids.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): [Gastineau2019Leader] Prop. 1 and
-- Thm 1 need the neighbours' states (p. 4: "each particle knows the state of the neighbors"); the
-- matter engine shows a particle none (engine finding E1).  The deterministic reading is false over
-- the generated model by E1 (T272.rows_false, ownscratch/lane3/t272/Sanity.lean: no program solves
-- the admitted two-particle line).  Restated as is after the engine follow-up, with the contracted
-- start (`InitiallyContracted`, engine finding E3); the moves row then reads `M.onMoves`.

-- **Survey optimality**: the measure `moves` of the variant "Stationary, chirality, no holes" is tight.  No moves.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): [Gastineau2019Leader] Prop. 1 and
-- Thm 1 need the neighbours' states (p. 4: "each particle knows the state of the neighbors"); the
-- matter engine shows a particle none (engine finding E1).  The deterministic reading is false over
-- the generated model by E1 (T272.rows_false, ownscratch/lane3/t272/Sanity.lean: no program solves
-- the admitted two-particle line).  Restated as is after the engine follow-up, with the contracted
-- start (`InitiallyContracted`, engine finding E3); the moves row then reads `M.onMoves`.

-- **Survey optimality**: the measure `time` of the variant "Stationary, chirality, no holes" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end chirality_no_holes

end leader_election_amoebots

end Claims
