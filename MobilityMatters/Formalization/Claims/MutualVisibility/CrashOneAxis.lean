module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_one_axis` of the family `mutual-visibility`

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

section crash_one_axis
-- Variant "Lights, mobility faults, ASYNC, one axis".
-- MODEL: hand-written and accepted, bound by `HAND_WRITTEN_BINDINGS`:
-- `Survey/MutualVisibility/CrashOneAxisSemantics.lean` (mobility faults: a faulty robot never
-- moves again but keeps Look, Compute and its light).  Until 21 Nov 2026 the
-- variant recorded `faults = crash`, and its model read the source's faults as crash faults
-- with budget 1; the survey now records the mobility fault, since the crashed robots of
-- [Poudel2021FaultTolerant] keep updating their lights, so that model is withdrawn.

/-- The variant's assumptions, as the survey records them: body = point, faults = mobility, frames = one-axis, memory = lights, visibility = unlimited. -/
def assumptions_crash_one_axis : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("frames", "one-axis"), ("memory", "lights"), ("visibility", "unlimited")]

/-- **Survey result [Poudel2021FaultTolerant]** (role "best"), on the variant "Lights, mobility faults, ASYNC, one axis", under the assumptions body = point, faults = mobility, frames = one-axis, memory = lights, visibility = unlimited: - agents, 3 colours, memory -, time O(n).  Conditions the survey records for this result: $n \\ge 3$; any $f \\le n$ crashes, $f$ unknown; a crashed robot's light keeps working: the crash stops only its movement.  Introductory and current best (Theorem 1.1): collision-free, non-rigid moves, each robot moves at most once, and the robots do not end on a convex hull. Improves the 4 colours of the WALCOM 2018 version to 3. In SSYNC 2 colours suffice (Theorem 4.10). -/
-- The source's team restriction is part of the covered team class.
def obligation_Poudel2021FaultTolerant_crash_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_one_axis) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.   -/
-- The precondition: fault-free bound (no robot crashes): one colour does not suffice when $n$ is unknown and robots must terminate (Section 7 of [DiLuna2017Mutual]).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: a start in which every robot already sees every other one is solved at once; the survey's bound is that no algorithm with one colour solves every start; the precondition "$n$ is unknown" is a precondition on the algorithm, which the model carries: one program for every team, written without the team size (`composeT`, `Knowledge.nothing`; hub task 294, review contract-294.md finding 8).
-- The survey's record: bound "2"; preconditions "fault-free bound (no robot crashes): one colour does not suffice when $n$ is unknown and robots must terminate (Section 7 of [DiLuna2017Mutual])".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_DiLuna2017Mutual_crash_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_one_axis) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Lights, mobility faults, ASYNC, one axis" is recorded as tight by the survey, but its recorded bounds do not meet (an interval of 2 or 3 colours, not a tightness).  2 or 3 colours. -/
-- The survey records "2 or 3": 3 colours suffice and one does not; whether 2 suffice in ASYNC
-- with mobility faults is the open question of the variant.  Upper half: [Poudel2021FaultTolerant],
-- Theorem 1.1, p. 2 (N ≥ 3, any f ≤ N mobility faults, ASYNC, non-rigid, one axis, 3 colours,
-- O(N) time).  Lower half: the fault-free one-colour bound, [DiLuna2017Mutual], Section 7,
-- p. 55 (prose, for n unknown and explicit termination; the argument has the gap recorded in
-- `verify/survey/mutual-visibility.md`), uniform over the starts of the variant.
-- The statement is the conjunction of: `obligation_Poudel2021FaultTolerant_crash_one_axis_0`, `obligation_lb_DiLuna2017Mutual_crash_one_axis_0`.
def obligation_optimal_colours_crash_one_axis (M : Model) (hassumptions : M.assumptions = assumptions_crash_one_axis) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.bigO (fun w => M.size w)) ∧ QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Lights, mobility faults, ASYNC, one axis" is unknown.  $O(n)$ epochs; no lower bound beyond the trivial one.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Mutual visibility with several crashes when a crashed robot's light stops changing too, which [Poudel2021FaultTolerant] call \"a major open problem\".
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Two colours in ASYNC with crashes [Poudel2021FaultTolerant].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end crash_one_axis

end mutual_visibility

end Claims
