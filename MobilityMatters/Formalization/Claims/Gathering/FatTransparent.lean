module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fat_transparent` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fat_transparent
-- Variant "Transparent fat robots, no chirality".

/-- The variant's assumptions, as the survey records them: body = fat, faults = none, opacity = transparent, team = three-plus, visibility = unlimited. -/
def assumptions_fat_transparent : Assumptions :=
  [("body", "fat"), ("faults", "none"), ("opacity", "transparent"), ("team", "three-plus"), ("visibility", "unlimited")]

-- **Survey result [GanChaudhuri2010Transparent]** (role "introductory"), on the variant "Transparent fat robots, no chirality", under the assumptions body = fat, faults = none, opacity = transparent, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 5$; robots start separated.  A short paper with no main theorem: an algorithm for $n \\ge 5$ asynchronous oblivious transparent fat robots that gathers them \"if no symmetric configuration [is] encountered during run time\"; excluding such configurations is left open.
-- Not stated (hub task 257, ruling of 22 Nov 2026, (1)): [GanChaudhuri2010Transparent] is
-- conditional on the run: p.4 "Initially all robots are assumed to be stationary", Algorithm 3
-- p.5 "Input: A set of separated robots", p.6 the robots "will gather if no symmetric
-- configuration encountered during run time".  No start class excludes run-time symmetry, so no
-- restatement over starts fits this source.  The variant has no model (PLANE_SKIP of
-- `scripts/generate_models.py`: the fat gathering goal is not assembled); the generic `ClaimT`
-- over every admitted instance would overstate the source.

-- **Survey result [GanChaudhuri2015Leader]** (role "best"), on the variant "Transparent fat robots, no chirality", under the assumptions body = fat, faults = none, opacity = transparent, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 5$; robots start separated (no two discs touching); rigid moves.  A configuration can be ordered, and a leader elected, if and only if it is asymmetric (Theorem 6); the algorithm gathers from every orderable start.
-- Not stated (hub task 257, ruling of 22 Nov 2026): [GanChaudhuri2015Leader] gathers from the
-- orderable starts only (Thm 6 p.27: orderable iff asymmetric, O_A), for n >= 5 separated,
-- initially stationary transparent fat robots (abstract p.1).  The generated row dropped n >= 5
-- (team `Bound.finite`) and quantifies over every start.  The variant has no model (PLANE_SKIP: the
-- fat gathering goal is not assembled).  Restate, once fat discs and the start class exist, with
-- team >= 5 over orderable, separated starts (precedents #236, #238, #277).

-- **Survey optimality**: the measure `colours` of the variant "Transparent fat robots, no chirality" is tight.  No colours.
-- Not stated (hub task 257, ruling of 22 Nov 2026, (2); as hub task 277 R7): 0 colours is the
-- oblivious assumption of [GanChaudhuri2010Transparent] and [GanChaudhuri2015Leader], not an
-- optimality result; the upper half of ColourComplexityIsT M 0 needs an algorithm that gathers on
-- every admitted instance, which neither source proves (2010: conditional on run-time symmetry,
-- p.6; 2015: orderable starts only, Thm 6 p.27).  The variant has no model (PLANE_SKIP).

-- **Survey optimality**: the measure `time` of the variant "Transparent fat robots, no chirality" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering transparent fat robots from symmetric starts; the paper proves no general impossibility [GanChaudhuri2015Leader].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fat_transparent

end gathering

end Claims
