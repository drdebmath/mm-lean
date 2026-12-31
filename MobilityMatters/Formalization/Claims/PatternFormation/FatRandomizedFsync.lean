module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_randomized_fsync` of the family `pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_formation
-- The survey's problem `pattern-formation`: Pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fat_randomized_fsync
-- Variant "Fat robots with lights, FSYNC, randomized, no agreement".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = fat, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited. -/
def assumptions_fat_randomized_fsync : Assumptions :=
  [("algorithm", "randomized"), ("body", "fat"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "fsync"), ("visibility", "unlimited")]

-- **Survey result [Alsaedi2025Pattern]** (role "best"), on the variant "Fat robots with lights, FSYNC, randomized, no agreement", under the assumptions algorithm = randomized, body = fat, faults = none, memory = lights, movement = rigid, scheduler = fsync, visibility = unlimited: - agents, 7 colours, memory -, time O(n)+O(\\kappa\\log n).  Conditions the survey records for this result: $n$ unknown; the pattern is scaled by a constant (8 colours without scaling).  Introductory and current best (Theorems 11, 16, 20, 21); with probability at least $1-n^{-\\kappa}$. Earlier versions used 10 and 11 colours.
-- Not stated (hub task 306, coordinator ruling of 25 Nov 2026): the engine cannot state
-- the source's claim.  [Alsaedi2025Pattern] Thms 20, 21 (arXiv 2306.14440v2 p.14): 7
-- colours (8 without scaling), "O(n)+O(q log n) rounds with probability at least
-- 1 − n^−q"; §3.2 p.5: "electing a leader is not possible using a deterministic
-- algorithm in an anonymous distributed system".  The plane engine's randomness is an
-- adversarial tape fixed at the start (`Assemble/Plane/Core.lean`, PE-random-tape), so
-- `ClaimT` over the model asks for sure success of a deterministic-with-state program, and
-- is refuted (argued): an equilateral-triangle start with frames rotated by 2π/3 against a
-- pattern of symmetricity 1 keeps its symmetry under FSYNC rigid moves.  Needs the
-- coin-run engine (follow-up of hub task 308), restated there w.h.p. or with probability
-- 1.  The team-2 theorem of `TeamShapes` is a degenerate fact, not evidence for the row.

-- **Survey optimality**: the measure `colours` of the variant "Fat robots with lights, FSYNC, randomized, no agreement" is unknown.  The minimum is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Fat robots with lights, FSYNC, randomized, no agreement" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end fat_randomized_fsync

end pattern_formation

end Claims
