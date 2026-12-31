module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_async_one_axis` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section lights_async_one_axis
-- Variant "Lights, ASYNC, non-rigid, one axis".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, memory = lights, visibility = unlimited. -/
def assumptions_lights_async_one_axis : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("memory", "lights"), ("visibility", "unlimited")]

/-- **Survey result [DiLuna2017Mutual]** (role "introductory"), on the variant "Lights, ASYNC, non-rigid, one axis", under the assumptions body = point, faults = none, frames = one-axis, memory = lights, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Introductory (Theorem 1.2(d)): 3 colours. -/
def obligation_DiLuna2017Mutual_lights_async_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_one_axis) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Sharma2015Optimal]** (role "best"), on the variant "Lights, ASYNC, non-rigid, one axis", under the assumptions body = point, faults = none, frames = one-axis, memory = lights, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Current best for colours (Theorem 8, Theorem 3(b)): 2 colours, which is optimal. The conference version only sketches this case. -/
def obligation_Sharma2015Optimal_lights_async_one_axis_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_one_axis) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Poudel2021FaultTolerant]** (role "other"), on the variant "Lights, ASYNC, non-rigid, one axis", under the assumptions body = point, faults = none, frames = one-axis, memory = lights, visibility = unlimited: - agents, 3 colours, memory -, time O(n).  Conditions the survey records for this result: $n \\ge 3$.  Only time bound for this setting: its crash-tolerant algorithm (Theorem 1.1) with $f = 0$ runs in $O(n)$ epochs with 3 colours, collision-free; each robot moves at most once and the robots do not end on a convex hull. -/
-- The source's team restriction is part of the covered team class.
def obligation_Poudel2021FaultTolerant_lights_async_one_axis_2 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_one_axis) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.bigO (fun w => M.size w))

-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 292 row 9, ruling of 25 Nov 2026; engine finding PE-weak-termination,
-- as hub task 293 F1): the model's goal reads weak termination.  [DiLuna2017Mutual] Section 7,
-- p. 55, and footnote 1, p. 55, as for the variant `lights`: the argument needs a termination
-- that "cannot be undone", and with robots "only required to remain still forever" it "is
-- no longer valid".  [Sharma2015Optimal] Theorem 1, p. 197, repeats the bound for n unknown.
-- The event runs halt a robot once `terminate` is routed (hub task 292, `PLANE_PROGRAM_ROUTING`
-- of `scripts/generate_models.py`), but the goal `.terminating` still reads `StoppedFrom`
-- (`Survey/MutualVisibility/Goal.lean`), not halting, so the generated proposition is the
-- question the source calls open, not its bound.  A lower bound proved for this one-axis
-- model would also not follow from one for the disoriented model (more knowledge here).
-- Restated over the halt-aware goal of engine task #1405.

/-- **Survey optimality**: the measure `colours` of the variant "Lights, ASYNC, non-rigid, one axis" is tight.  Exactly 2 colours [Sharma2015Optimal]. -/
-- The colour lower bound the tightness would read (`obligation_lb_DiLuna2017Mutual_lights_async_one_axis_0`) is NOT STATED
-- (`RESULT_NOT_STATED`), so only the upper half is stated: some program
-- with at most 2 colours meets the goal in every instance it admits.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_lights_async_one_axis_upper`; the lower half is NOT STATED: the one-colour lower bound ([DiLuna2017Mutual] Section 7, p. 55; [Sharma2015Optimal] Theorem 1, p. 197) needs irrevocable termination, and the goal reads weak termination (`StoppedFrom`), under which [DiLuna2017Mutual] fn. 1, p. 55, calls the question open (hub task 292 row 10, finding PE-weak-termination); restated after engine task #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_lights_async_one_axis_upper (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_one_axis) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Lights, ASYNC, non-rigid, one axis" is unknown.  $O(n)$ epochs with 3 colours [Poudel2021FaultTolerant]; no lower bound beyond the trivial one.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Mutual visibility in non-rigid ASYNC without axis agreement, ideally with 2 colours [DiLuna2017Mutual].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end lights_async_one_axis

end mutual_visibility

end Claims
