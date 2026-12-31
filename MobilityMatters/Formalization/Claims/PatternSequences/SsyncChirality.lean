module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync_chirality` of the family `pattern-sequences`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternSequences.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_sequences
-- The survey's problem `pattern-sequences`: Pattern sequences
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ssync_chirality
-- Variant "Oblivious, SSYNC, chirality".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, movement = rigid, opacity = transparent, scheduler = ssync, visibility = unlimited. -/
def assumptions_ssync_chirality : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Das2015Sequences]** (role "best"), on the variant "Oblivious, SSYNC, chirality", under the assumptions body = point, faults = none, frames = chirality, movement = rigid, opacity = transparent, scheduler = ssync, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best; with distinct identifiers, any sequence of patterns of size at most $n$. -/
def obligation_Das2015Sequences_ssync_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_chirality) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Oblivious, SSYNC, chirality" is tight.  No colours. -/
def obligation_optimal_colours_ssync_chirality (M : Model) (hassumptions : M.assumptions = assumptions_ssync_chirality) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Oblivious, SSYNC, chirality" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Form a sequence of patterns in ASYNC with oblivious robots [Das2015Sequences].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ssync_chirality

end pattern_sequences

end Claims
