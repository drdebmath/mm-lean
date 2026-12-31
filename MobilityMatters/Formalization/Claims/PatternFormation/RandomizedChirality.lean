module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized_chirality` of the family `pattern-formation`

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

section randomized_chirality
-- Variant "Randomized, ASYNC, chirality".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited. -/
def assumptions_randomized_chirality : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("frames", "chirality"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Yamauchi2014Randomized]** (role "introductory"), on the variant "Randomized, ASYNC, chirality", under the assumptions algorithm = randomized, body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 5$; neither the initial configuration nor the pattern has multiplicities; non-rigid moves.  Theorem 5: forms any pattern from any initial configuration with probability 1. A randomized phase reaches a configuration with symmetricity 1 (Theorem 4); the robots then run the deterministic algorithm of [Fujinaga2015Pattern], whose proof [Cicerone2019Asynchronous] report as not correct, so this result depends on a disputed proof.
-- Not stated (hub task 308, coordinator ruling of 25 Nov 2026; PE-random-tape). The oblivious
-- program reads state `Unit`; the randomized label supplies no fresh coins. The generated
-- deterministic guarantee is refuted in the audit by an argued regular-pentagon symmetry
-- execution against an asymmetric target. This refutation is not machine-checked.
-- Yamauchi2014Randomized Thm 5 requires probability 1 against an adversary adaptive after coin
-- draws, n ≥ 5 (missing from the old team bound), set patterns and strict progress during a move
-- (p.140; the engine permits pauses). The second phase relies on Fujinaga2015Pattern, whose
-- proof Cicerone2019Asynchronous p.1 and §1.1 dispute.

-- **Survey optimality**: the measure `colours` of the variant "Randomized, ASYNC, chirality" is tight.  No colours.
-- Not stated (hub task 308, coordinator ruling of 25 Nov 2026; PE-random-tape). The oblivious
-- program reads state `Unit`; the randomized label supplies no fresh coins. The generated
-- deterministic guarantee is refuted in the audit by an argued regular-pentagon symmetry
-- execution against an asymmetric target. This refutation is not machine-checked.
-- The zero-colour optimality proposition includes the same unsupported existence claim.
-- Yamauchi2014Randomized Thm 5 requires probability 1 against an adversary adaptive after coin
-- draws, n ≥ 5 (missing from the old team bound), set patterns and strict progress during a move
-- (p.140; the engine permits pauses). The second phase relies on Fujinaga2015Pattern, whose
-- proof Cicerone2019Asynchronous p.1 and §1.1 dispute.

-- **Survey optimality**: the measure `time` of the variant "Randomized, ASYNC, chirality" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: A proof that does not rely on the disputed algorithm of [Fujinaga2015Pattern], for example by combining the symmetry-breaking phase of [Yamauchi2014Randomized] with the algorithm of [Cicerone2019Asynchronous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end randomized_chirality

end pattern_formation

end Claims
