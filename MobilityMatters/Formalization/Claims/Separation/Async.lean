module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `separation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Separation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace separation
-- The survey's problem `separation`: Separation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async
-- Variant "ASYNC, one common axis".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited. -/
def assumptions_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Seike2023Separation]** (role "introductory"), on the variant "ASYNC, one common axis", under the assumptions body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: synchronous setting.  As reported by [Flocchini2025Separation]; the SSS 2023 paper was not read.
-- Not stated (reviewed, hub task 314, coordinator ruling of 23 Nov 2026): the source's model
-- is not the variant's.  [Seike2023Separation] (SSS 2023, LNCS 14310 pp.328-343) was not read
-- (no open copy); per [Flocchini2025Separation] p.184 and [Pyati2026Separation] p.2 its result
-- is the separation into concentric circles by oblivious robots with common chirality under
-- SSYNC.  The variant `async` is ASYNC with one-axis agreement and asks for parallel lines
-- (`GoalAsync`), i.e. [Flocchini2025Separation]'s result; the survey's precondition
-- "synchronous setting" is not carried by the obligation.  Needs its own variant
-- (ssync, chirality, circles) or a text-only record (survey-data correction).

/-- **Survey result [Flocchini2025Separation]** (role "best"), on the variant "ASYNC, one common axis", under the assumptions body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Separation into parallel lines. -/
def obligation_Flocchini2025Separation_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Flocchini2025Separation]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  
-- The precondition: if some robot is uniquely coloured.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey optimality**: the measure `colours` of the variant "ASYNC, one common axis" is tight.  The colours are given, not chosen.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "ASYNC, one common axis" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end async

end separation

end Claims
