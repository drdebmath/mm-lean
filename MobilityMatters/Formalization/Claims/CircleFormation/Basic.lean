module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `basic` of the family `circle-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CircleFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace circle_formation
-- The survey's problem `circle-formation`: Circle formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section basic
-- Variant "Circle formation".
-- Model: hand-written, `model_basic` of `Survey/CircleFormation/BasicModel.lean` (hub task 6903),
-- bound by `HAND_WRITTEN_BINDINGS` since 26 Dec 2026.  Goal: `GoalBasic = Goal`, the frozen circle
-- (`Survey/CircleFormation/Goal.lean`).  [Flocchini2017Uniform] Theorem 6.1 (p. 76; ASYNC, no
-- chirality, non-rigid, oblivious, 0 colours) forms a uniform circle, hence `FormsCircle`; it
-- rests on Theorems 5.3.14 (n > 5), 5.4.1 (n = 3), 5.4.3 (n = 5) and the case n = 4 cited from
-- its reference [21], not proved in [Flocchini2017Uniform].  The rows are proved by a program of
-- our own, not by that algorithm.  Colours tight at 0; time not analysed.

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_basic : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2017Uniform]** (role "best"), on the variant "Circle formation", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory for ASYNC and current best: Theorem 6.1 forms a uniform circle, hence a circle, in ASYNC without chirality and with non-rigid moves. -/
def obligation_Flocchini2017Uniform_basic_0 (M : Model) (hassumptions : M.assumptions = assumptions_basic) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Circle formation" is tight.  No colours. -/
def obligation_optimal_colours_basic (M : Model) (hassumptions : M.assumptions = assumptions_basic) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Circle formation" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end basic

end circle_formation

end Claims
