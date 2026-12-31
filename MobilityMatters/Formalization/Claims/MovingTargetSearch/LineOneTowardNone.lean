module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `line_one_toward_none` of the family `moving-target-search`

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

section line_one_toward_none
-- Variant "One robot, line, target moving toward the origin, nothing known".

/-- The variant's assumptions, as the survey records them: direction = toward, domain = line, faults = none, knowledge = none, robots = one, speeds = equal. -/
def assumptions_line_one_toward_none : Assumptions :=
  [("direction", "toward"), ("domain", "line"), ("faults", "none"), ("knowledge", "none"), ("robots", "one"), ("speeds", "equal")]

/-- **Survey result [Coleman2022Line]** (role "best"), on the variant "One robot, line, target moving toward the origin, nothing known", under the assumptions direction = toward, domain = line, faults = none, knowledge = none, robots = one, speeds = equal: - agents, memory -, time 1+\\frac1u.  Introductory and current best: the waiting algorithm (Theorems 4 and 18). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Coleman2022Line_line_one_toward_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_none) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (0 : ℝ) < (M.realParam .targetSpeed w)) (fun w => (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w)))

/-- **Survey lower bound [Coleman2022Line]** on the measure `time`: at least 1+\\frac1u.  Bottleneck: unknown side.   -/
-- The precondition: a robot that waits for time $t$ and then goes distance $d'$ on one side meets a target that starts at distance $d$ on the other side with speed $u = d/(t+d')$ no earlier than time $d/u$ (Theorem 18).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the target's speed `u` (`M.realParam .targetSpeed w`).
-- The parameters are **chosen by the adversary from the algorithm** (reviewed,
-- `adversary` of `REAL_PARAM_VARIANTS`): every algorithm that meets the goal has
-- an admitted instance whose real measure comes arbitrarily close to the bound at
-- that instance; not a bound for every value of the parameters. the source's adversary picks the speed from the strategy ([Coleman2022Line] Theorem 18: against a robot that waits `t` and then goes `d'`, a target at `-d` with `v = d/(t+d')`; [Jawhar2026Linear] Theorem 5.3; [Jawhar2025Linear] Theorem 8, `v = d/(t+x)`); read for every speed the bound is false (`MovingTargetSearch.Proofs.toward_none_lb_false`: the zigzag tuned to `1/100`).
def obligation_lb_Coleman2022Line_line_one_toward_none_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_none) : Prop :=
  ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w ∧ (0 : ℝ) < (M.realParam .targetSpeed w)) → (∀ w : M.World, M.admits alg w → (0 : ℝ) < (M.realParam .targetSpeed w) → M.Solves alg w) → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ ε > 0, ∃ w : M.World, M.admits alg w ∧ (M.realParam .targetSpeed w) = u₀ ∧ (1 : ℝ) + ((1 : ℝ) / u₀) - ε ≤ M.cost alg w

/-- **Survey optimality**: the measure `time` of the variant "One robot, line, target moving toward the origin, nothing known" is tight.  Exact; it grows without bound as $u \\to 0$. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound, read with the parameters chosen by
-- the adversary from the algorithm (reviewed `adversary`: the source's adversary picks the speed from the strategy ([Coleman2022Line] Theorem 18: against a robot that waits `t` and then goes `d'`, a target at `-d` with `v = d/(t+d')`; [Jawhar2026Linear] Theorem 5.3; [Jawhar2025Linear] Theorem 8, `v = d/(t+x)`); read for every speed the bound is false (`MovingTargetSearch.Proofs.toward_none_lb_false`: the zigzag tuned to `1/100`)).
def obligation_optimal_time_line_one_toward_none (M : Model) (hassumptions : M.assumptions = assumptions_line_one_toward_none) : Prop :=
  RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite) (fun w => (0 : ℝ) < (M.realParam .targetSpeed w)) (fun w => (1 : ℝ) + ((1 : ℝ) / (M.realParam .targetSpeed w))) ∧ ∀ alg : M.Algo, (∃ w : M.World, M.admits alg w ∧ (0 : ℝ) < (M.realParam .targetSpeed w)) → (∀ w : M.World, M.admits alg w → (0 : ℝ) < (M.realParam .targetSpeed w) → M.Solves alg w) → ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ ε > 0, ∃ w : M.World, M.admits alg w ∧ (M.realParam .targetSpeed w) = u₀ ∧ (1 : ℝ) + ((1 : ℝ) / u₀) - ε ≤ M.cost alg w

end line_one_toward_none

end moving_target_search

end Claims
