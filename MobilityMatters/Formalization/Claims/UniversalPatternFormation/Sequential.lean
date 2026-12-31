module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `sequential` of the family `universal-pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniversalPatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace universal_pattern_formation
-- The survey's problem `universal-pattern-formation`: Universal pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section sequential
-- Variant "Sequential schedulers".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = sequential, visibility = unlimited. -/
def assumptions_sequential : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "sequential"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2026Universal]** (role "best"), on the variant "Sequential schedulers", under the assumptions body = point, faults = none, opacity = transparent, scheduler = sequential, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best; no additional assumptions except for point formation. -/
def obligation_Flocchini2026Universal_sequential_0 (M : Model) (hassumptions : M.assumptions = assumptions_sequential) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Flocchini2026Universal]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  
-- Not stated (reviewed lower bound, hub task 326, coordinator ruling of 23 Nov 2026): wrong variant.
-- [Flocchini2026Universal] Theorem 1, p.6: "UPF* is unsolvable under FSYNC by a set of n >= 3
-- robots, even if the robots have strong multiplicity detection, share the same coordinate
-- system, their movements are rigid, and one of them is distinguishable".  The impossibility
-- is for the FSYNC scheduler; the variant `sequential` has a sequential scheduler, under which
-- the same paper solves UPF* (Theorems 2 and 3, pp.17 and 20).  A proposition `Question` over
-- the sequential model would state the negation of the paper's result.  Moving the record to
-- an `fsync` variant (scheduler fsync, strong multiplicity, common frame, rigid moves, a
-- distinguished robot, n >= 3) is a survey-data correction for the coordinator.

/-- **Survey optimality**: the measure `colours` of the variant "Sequential schedulers" is tight.  No colours. -/
def obligation_optimal_colours_sequential (M : Model) (hassumptions : M.assumptions = assumptions_sequential) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Sequential schedulers" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end sequential

end universal_pattern_formation

end Claims
