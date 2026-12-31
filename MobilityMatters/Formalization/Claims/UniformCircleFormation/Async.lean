module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformCircleFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_circle_formation
-- The survey's problem `uniform-circle-formation`: Uniform circle formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async
-- Variant "ASYNC, oblivious, disoriented".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2017Uniform]** (role "best"), on the variant "ASYNC, oblivious, disoriented", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ne 4$.  Introductory for ASYNC and current best. The case $n = 4$ (square formation) is solved by [Mamino2016Square]. -/
-- The paper's team restriction is part of the covered team class.
def obligation_Flocchini2017Uniform_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M (Bound.atLeast (fun w => if M.team w = 4 then 5 else 3)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey result [Mamino2016Square]** (role "other"), on the variant "ASYNC, oblivious, disoriented", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n = 4$.  Completes the picture: synchrony, chirality and rigidity are computationally irrelevant for pattern formation. -/
-- The paper's team restriction is part of the covered team class.
def obligation_Mamino2016Square_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ClaimT M (Bound.exact 4) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Flocchini2017Uniform]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: if two robots start at the same point.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the co-located starts, `Models.colocatedStart` over the start sibling `Models.model_async_anyStart` (every start admitted; `model_async` itself has distinct starts only): two robots start at the same point ([Flocchini2017Uniform] p. 1: "if two robots are in the same location, the problem is easily seen to be unsolvable"; p. 5: the initial positions "must be n distinct locations").
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Flocchini2017Uniform_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) (instances : M.World → Prop) : Prop :=
  QuestionOnT M instances (Bound.atLeast (fun _ => 3)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC, oblivious, disoriented" is tight.  No colours. -/
def obligation_optimal_colours_async (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))

-- **Survey optimality**: the measure `time` of the variant "ASYNC, oblivious, disoriented" is unknown.  No time analysis of oblivious ASYNC uniform circle formation is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can oblivious robots without lights form a uniform circle in $O(1)$ epochs, with rigid or non-rigid moves? [Feletti2024Optimal]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async

end uniform_circle_formation

end Claims
