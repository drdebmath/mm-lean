module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_toward_distance` of the family `moving-target-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MovingTargetSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace moving_target_search
-- The survey's problem `moving-target-search`: Search for a moving target
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section line_one_toward_distance
-- Variant "One robot, line, target moving toward the origin, $d$ known".

/-- The variant's assumptions, as the survey records them: direction = toward, domain = line, faults = none, knowledge = distance, robots = one, speeds = equal. -/
def assumptions_line_one_toward_distance : Assumptions :=
  [("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "distance"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "best"), on the variant "One robot, line, target moving toward the origin, $d$ known", under the assumptions direction = toward, domain = line, faults = none, knowledge = distance, robots = one, speeds = equal: - agents, memory -, time 3.  Introductory and current best (Algorithm 6, Theorem 14): go for time $d$ on one side, then turn. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most 3.
def obligation_Coleman2022Line_line_one_toward_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_distance) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost (3))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least 3.  Bottleneck: unknown side.   -/
-- The precondition: a slow target ($u = \\varepsilon/3$) placed on the side opposite to the first of the points $\\pm(d-\\varepsilon)$ that the robot reaches (Theorem 14).
-- The precondition: a robot that never visits $\\pm d$ has an unbounded ratio for small $u$.
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below 3.
-- The bound is read on **moving** targets only (reviewed table `MOVING_LOWER`,
-- [Coleman2022Line] Section 1.1, p. 2 (targets move with constant speed v > 0) and Theorem
-- 14, pp. 14-15 (a slow target of speed v = ε/3 gives a ratio at least 3 - 3ε)): every
-- such algorithm, for every `ε > 0`, has an admitted instance with target speed `0 < u`
-- whose measure is at least the bound less `ε`; a static target (`u = 0`, admitted by the
-- model) does not discharge it.
def obligation_lb_Coleman2022Line_line_one_toward_distance_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_distance) : Prop :=
  RNeedsAt M (fun w => (0 < M.realParam .targetSpeed w : Prop)) (fun w => 0 < M.realParam .targetSpeed w) (fun _ => (3))

/-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving toward the origin, $d$ known" is tight.  Exactly 3. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`.
-- The lower half is read on **moving** targets only (`u > 0`,
-- reviewed table `MOVING_LOWER`), as the lower row is.
def obligation_optimal_time_line_one_toward_distance (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_distance) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact (3)) ∧ RNeedsAt M (fun w => (0 < M.realParam .targetSpeed w : Prop)) (fun w => 0 < M.realParam .targetSpeed w) (fun _ => (3))

end line_one_toward_distance

end moving_target_search

end Claims
