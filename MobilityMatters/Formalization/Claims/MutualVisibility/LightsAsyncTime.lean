module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_async_time` of the family `mutual-visibility`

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

section lights_async_time
-- Variant "Lights, ASYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited. -/
def assumptions_lights_async_time : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("visibility", "unlimited")]

/-- **Survey result [DiLuna2017Mutual]** (role "introductory"), on the variant "Lights, ASYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Collision-free. -/
def obligation_DiLuna2017Mutual_lights_async_time_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Sharma2015Optimal]** (role "other"), on the variant "Lights, ASYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Fewest colours (Theorem 7, part of Theorem 3(a)): 2 colours, which is optimal; collision-free, finite time, no time analysis. Many proofs are omitted in this conference version. -/
def obligation_Sharma2015Optimal_lights_async_time_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Sharma2017Logarithmic]** (role "other"), on the variant "Lights, ASYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, 25 colours, memory -, time O(\\log n).  Theorem 1.1: $O(\\log n)$ epochs, collision-free, for any $n \\ge 1$; $O(1)$ colours, 25 by its Table I. Superseded in time by [Sharma2021Constant]. -/
def obligation_Sharma2017Logarithmic_lights_async_time_2 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 25)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w)))

/-- **Survey result [Sharma2021Constant]** (role "best"), on the variant "Lights, ASYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, visibility = unlimited: - agents, 47 colours, memory -, time O(1).  Theorem 1: $O(1)$ epochs, collision-free; first appeared in 2017. Its conclusion says 60 colours. -/
def obligation_Sharma2021Constant_lights_async_time_3 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 47)) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 293 F1, ruling of 25 Nov 2026; engine finding PE-weak-termination):
-- the model reads weak termination.  [DiLuna2017Mutual] Section 7, p. 55: one colour fails
-- because "a robot can never distinguish between an initial configuration in which it cannot
-- see some other robots, and a configuration in which all robots are visible and it is safe to
-- terminate (recall that the termination operation cannot be undone)".  Footnote 1, p. 55: "if
-- robots are only required to remain still forever after they have all become mutually
-- visible (as opposed to terminating their execution), then this argument is no longer valid.
-- With such a notion of weak termination, there could exist an algorithm for Mutual
-- Visibility that uses no colored lights".  The goal `.terminating` reads `StoppedFrom`
-- (`Assemble/Plane/Assumptions/Family/MutualVisibility/Goal.lean`), so the generated
-- proposition (no one-colour program stands still for ever in mutual visibility) is the
-- question the source calls open, not its bound.  Restated over the halt-aware goal of
-- engine task #1405.

/-- **Survey lower bound [Sharma2021Constant]** on the measure `time`: at least \\Omega(1).  Bottleneck: trivial.   -/
-- The precondition: at least one epoch.
-- Constant lower bound: a solver has an admitted instance requiring at least
-- one epoch (or with unbounded time); no growth clause.
def obligation_lb_Sharma2021Constant_lights_async_time_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  (∀ alg : M.Algo, (∀ w, M.admits alg w → M.Solves alg w) → ∃ w, M.admits alg w ∧ (¬ M.timeBounded alg w ∨ 1 ≤ M.time alg w))

/-- **Survey optimality**: the measure `colours` of the variant "Lights, ASYNC, rigid" is tight.  $\\Theta(1)$; exactly 2 colours for finite time [Sharma2015Optimal], 47 for $O(1)$ epochs. -/
-- Two recorded facts; the upper halves are stated.  (1) "Exactly 2 colours for finite time":
-- 2 colours suffice, [Sharma2015Optimal], Theorem 7, p. 13 (rigid ASYNC, no time analysis).
-- That one colour does not ([Sharma2015Optimal], Theorem 1, p. 2, stated there without proof;
-- [DiLuna2017Mutual], Section 7, p. 55, prose) needs n unknown and **explicit, irrevocable**
-- termination; the model's goal reads weak termination (`StoppedFrom`), under which
-- [DiLuna2017Mutual] fn. 1, p. 55, says the argument fails and the question is open, so that
-- half is NOT STATED (hub task 293 F1; restated after engine task #1405).  (2) "47 for O(1)
-- epochs": an upper bound only, [Sharma2021Constant], Theorem 1, p. 3 (O(1) epochs, O(1)
-- colours; 47 is the count of its Table 2, p. 32).  No lower bound on the colours of a
-- constant-time algorithm is recorded, and none is stated.
-- The statement is the conjunction of: `obligation_Sharma2015Optimal_lights_async_time_1`, `obligation_Sharma2021Constant_lights_async_time_3`.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_lights_async_time_upper`; the lower half is NOT STATED: the one-colour lower bound ([Sharma2015Optimal] Theorem 1, p. 2; [DiLuna2017Mutual] Section 7, p. 55) needs irrevocable termination, and the model reads weak termination (`StoppedFrom`), under which [DiLuna2017Mutual] fn. 1, p. 55, calls the question open (hub task 293 F1, finding PE-weak-termination); restated after engine task #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_lights_async_time_upper (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) ∧ ClaimT M Bound.finite (Bound.atMost (fun _ => 47)) (Bound.finite) (Bound.bigO (fun w => 1))

/-- **Survey optimality**: the measure `time` of the variant "Lights, ASYNC, rigid" is tight.  $\\Theta(1)$ epochs. -/
-- Constant lower bound: a solver has an admitted instance requiring at least
-- one epoch (or with unbounded time); no growth clause.
def obligation_optimal_time_lights_async_time (M : Model) (hassumptions : M.assumptions = assumptions_lights_async_time) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 47)) (Bound.finite) (Bound.bigO (fun w => 1)) ∧ (∀ alg : M.Algo, (∀ w, M.admits alg w → M.Solves alg w) → ∃ w, M.admits alg w ∧ (¬ M.timeBounded alg w ∨ 1 ≤ M.time alg w))

-- **Open question of the survey**: Fewer colours with $O(1)$ epochs [Sharma2021Constant].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Time bounds with non-rigid moves.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_async_time

end mutual_visibility

end Claims
