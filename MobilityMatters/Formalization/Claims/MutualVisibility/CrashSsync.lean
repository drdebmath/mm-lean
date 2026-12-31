module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_ssync` of the family `mutual-visibility`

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

section crash_ssync
-- Variant "Lights, mobility faults, SSYNC, non-rigid".
-- NO MODEL (survey batch of 18 Nov 2026): the plane engine has no value `mobility` of the
-- axis `faults` (a faulty robot never moves again but keeps Look, Compute and its light), so
-- `scripts/generate_models.py` gives this variant no model.  The rows below are stated over
-- an arbitrary `M` (STATED ONLY, no model).  Until the survey batch of 18 Nov 2026 the
-- variant recorded `faults = crash`, and its model read the source's mobility faults as crash
-- faults with budget 1; the survey now records the mobility fault, whose faulty robots keep
-- changing their lights [Shukla2026BudgetConstrained], so that model is withdrawn.

/-- The variant's assumptions, as the survey records them: body = point, faults = mobility, memory = lights, scheduler = ssync, visibility = unlimited. -/
def assumptions_crash_ssync : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("memory", "lights"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Shukla2026BudgetConstrained]** (role "best"), on the variant "Lights, mobility faults, SSYNC, non-rigid", under the assumptions body = point, faults = mobility, memory = lights, scheduler = ssync, visibility = unlimited: - agents, 12 colours, memory -, time O(n).  Conditions the survey records for this result: $n \\ge 3$; a common fixed reference point that every robot sees in every Look, whatever robots lie in between, and that lies outside the convex hull of the initial configuration; it gives no common direction; a faulty robot keeps changing its light: the fault stops only its movement; every robot travels a total distance of at most a budget $B > 0$, the same for all, and knows how much of it remains.  Theorem 1: $O(n)$ epochs (Lemma 22), 12 colours, collision-free (Lemma 21), and each robot moves at most four times (Lemma 10); the robots are not sent to corners of a convex hull. A preprint; several proofs are only sketched. -/
-- The source's team restriction is part of the covered team class.
def obligation_Shukla2026BudgetConstrained_crash_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_ssync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.   -/
-- The precondition: fault-free bound (no robot faulty): one colour does not suffice when $n$ is unknown and robots must terminate (Section 7 of [DiLuna2017Mutual]).
-- Uniform lower bound: no program with one colour solves every admitted
-- instance; the per-instance `Needs` of the generator is not the survey's claim.
def obligation_lb_DiLuna2017Mutual_crash_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash_ssync) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Lights, mobility faults, SSYNC, non-rigid" is tight.  $\\Theta(1)$: between 2 and 12 colours. -/
-- The survey records an interval: 12 colours suffice and one does not; the exact minimum is
-- open.  Upper half: [Shukla2026BudgetConstrained], Theorem 1, p. 20 (SSYNC, non-rigid, 12
-- colours, O(n) epochs, any number of mobility faults; n ≥ 3 is in its problem definition,
-- p. 6; a preprint).  Lower half: the fault-free one-colour bound, [DiLuna2017Mutual],
-- Section 7, p. 55 (prose, for n unknown and explicit termination; the argument has the gap
-- recorded in `verify/survey/mutual-visibility.md`), uniform over the starts of the variant.
-- STATED ONLY, no model (hub task 290, ruling of 25 Nov 2026): the lower half's precondition
-- (fault-free, no other information) is not encoded; Shukla's beacon P* and movement budget
-- are extra information, and Di Luna's argument needs explicit termination.  The upper half
-- needs the beacon, the budget, the asymmetric goal and continuous collision safety of
-- engine task #350.
-- The statement is the conjunction of: `obligation_Shukla2026BudgetConstrained_crash_ssync_0`, `obligation_lb_DiLuna2017Mutual_crash_ssync_0`.
def obligation_optimal_colours_crash_ssync (M : Model) (hassumptions : M.assumptions = assumptions_crash_ssync) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => M.size w)) ∧ QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Lights, mobility faults, SSYNC, non-rigid" is unknown.  $O(n)$ epochs; no lower bound beyond the trivial one.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can mobility-fault-tolerant mutual visibility under a movement budget be solved without the common reference point and without any axis agreement [Shukla2026BudgetConstrained]?
-- Not stated (hub task 290, coordinator ruling of 25 Nov 2026).  [Shukla2026BudgetConstrained]
-- §4 p. 20 asks for the budget-constrained mobility-fault problem without the common fixed
-- reference point P* and without local axis agreement; the variant has no model (no value
-- `mobility` of the axis `faults`, engine task #350), and the question removes an assumption
-- of the result, so it concerns another model.  It was the placeholder `True`.

-- **Open question of the survey**: Does the budget-constrained algorithm extend to ASYNC [Shukla2026BudgetConstrained]?
-- Not stated (hub task 290, coordinator ruling of 25 Nov 2026).  [Shukla2026BudgetConstrained]
-- §4 p. 20: "extending the proposed algorithm to the ASYNC model"; the question changes the
-- scheduler of the variant (SSYNC) and names no bound, and the variant has no model (engine
-- task #350).  It was the placeholder `True`.

end crash_ssync

end mutual_visibility

end Claims
