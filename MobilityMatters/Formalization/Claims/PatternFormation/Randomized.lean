module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `randomized` of the family `pattern-formation`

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

section randomized
-- Variant "Randomized, ASYNC, no agreement".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_randomized : Assumptions :=
  [("algorithm", "randomized"), ("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Bramas2016Probabilistic]** (role "disputed"), on the variant "Randomized, ASYNC, no agreement", under the assumptions algorithm = randomized, body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 5$; one random bit per cycle.  Patterns with multiplicity points are allowed, except gathering. Its proof is reported as not correct by [Cicerone2019Asynchronous].
-- Not stated (hub task 308, coordinator ruling of 25 Nov 2026; PE-random-tape). The oblivious
-- program reads state `Unit`; the randomized label supplies no fresh coins. The generated
-- deterministic guarantee is refuted in the audit by an argued regular-pentagon symmetry
-- execution against an asymmetric target. This refutation is not machine-checked.
-- Bramas2016Probabilistic Thm 1 requires a fresh bit per cycle and n ≥ 5, and forms a non-gathering
-- target with termination. Cicerone2019Asynchronous p.1 disputes its proof.

-- **Survey optimality**: the measure `colours` of the variant "Randomized, ASYNC, no agreement" is tight.  No colours.
-- Not stated (hub task 308, coordinator ruling of 25 Nov 2026; PE-random-tape). The oblivious
-- program reads state `Unit`; the randomized label supplies no fresh coins. The generated
-- deterministic guarantee is refuted in the audit by an argued regular-pentagon symmetry
-- execution against an asymmetric target. This refutation is not machine-checked.
-- The zero-colour optimality proposition includes the same unsupported existence claim.
-- Bramas2016Probabilistic Thm 1 requires a fresh bit per cycle and n ≥ 5, and forms a non-gathering
-- target with termination. Cicerone2019Asynchronous p.1 disputes its proof.

-- **Survey optimality**: the measure `time` of the variant "Randomized, ASYNC, no agreement" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end randomized

end pattern_formation

end Claims
