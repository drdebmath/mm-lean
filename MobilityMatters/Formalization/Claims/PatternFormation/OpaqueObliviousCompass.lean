module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `opaque_oblivious_compass` of the family `pattern-formation`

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

section opaque_oblivious_compass
-- Variant "Opaque oblivious robots, ASYNC, compass".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = compass, visibility = unlimited. -/
def assumptions_opaque_oblivious_compass : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "compass"), ("visibility", "unlimited")]

/-- **Survey lower bound [Bose2021Opaque]** on the measure `time`: at least \\text{impossible}.  Bottleneck: obstruction.   -/
-- The precondition: Theorem 1: oblivious opaque point robots, ASYNC.
-- The precondition: holds even with a common compass.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The source's team restriction is part of the covered team class.
def obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_opaque_oblivious_compass) : Prop :=
  QuestionT M (Bound.atLeast (fun w => if 8 ≤ M.team w ∧ M.team w % 3 = 2 then 0 else M.team w + 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Opaque oblivious robots, ASYNC, compass" is impossible.  Needs lights. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The source's team restriction is part of the covered team class.
def obligation_optimal_colours_opaque_oblivious_compass (M : Model) (hassumptions : M.assumptions = assumptions_opaque_oblivious_compass) : Prop :=
  QuestionT M (Bound.atLeast (fun w => if 8 ≤ M.team w ∧ M.team w % 3 = 2 then 0 else M.team w + 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Opaque oblivious robots, ASYNC, compass" is impossible.  Unsolvable without lights. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
-- The source's team restriction is part of the covered team class.
def obligation_optimal_time_opaque_oblivious_compass (M : Model) (hassumptions : M.assumptions = assumptions_opaque_oblivious_compass) : Prop :=
  QuestionT M (Bound.atLeast (fun w => if 8 ≤ M.team w ∧ M.team w % 3 = 2 then 0 else M.team w + 1)) Bound.finite Bound.finite Bound.finite

end opaque_oblivious_compass

end pattern_formation

end Claims
