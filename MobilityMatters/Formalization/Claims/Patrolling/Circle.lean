module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `circle` of the family `patrolling`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Patrolling.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace patrolling
-- The survey's problem `patrolling`: Patrolling
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section circle
-- Variant "Closed fence, one-way, distinct speeds".

/-- The variant's assumptions, as the survey records them: domain = circle, faults = none, movement = one-way. -/
def assumptions_circle : Assumptions :=
  [("domain", "circle"), ("faults", "none"), ("movement", "one-way")]

/-- **Survey result [Czyzowicz2011Patrolling]** (role "introductory"), on the variant "Closed fence, one-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = one-way: - agents, memory -, time \\text{cyclic optimal for } k \\le 4.  The cyclic strategy (the $r$ fastest robots, equally spaced, all at speed $v_r$, with $r$ maximising $iv_i$) has idle time $1/\\max_i iv_i$ on the unit circle (Theorem 2); it is optimal for $k \\le 4$ (Theorem 3) and conjectured optimal for every $k$ (Conjecture 2). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the length `L` of the fence (`M.realParam .fenceLength w`); the sum `Σ_{i<k} v_i` of the robots' speeds (`M.realParam (.speedOf i) w`).
-- Reviewed rewriting of the survey's value: the survey names the cyclic strategy and its optimality for `k ≤ 4`; the value of the cyclic strategy is Theorem 2, idle time `1 / max_i i v_i` on the unit circle, so `L / Σ v_i` on the model's circle of circumference `L` with equal speeds (Theorem 3, the optimality for `k ≤ 4`, is not stated).
-- Reviewed rewriting of the survey's value: the domain is the instances whose robots have one speed, where Theorem 2's `max_i i v_i` is `k v = Σ v_i`; the general value `L / max_i i v_(i)` (speeds sorted) is not stated.
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (1 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2011Patrolling_circle_0 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  ∀ k : ℕ, 1 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun w => (∀ i < M.team w, M.realParam (.speedOf i) w = M.realParam (.speedOf 0) w)) (fun w => ((M.realParam .fenceLength w) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w)))

/-- **Survey result [Dumitrescu2014Fence]** (role "other"), on the variant "Closed fence, one-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = one-way: - agents, memory -, time \\text{cyclic not optimal}.  Theorem 1: 32 robots with speeds $v_i = 1/i$ have a periodic schedule with idle time strictly below $1$, the idle time of the cyclic strategy; this disproves Conjecture 2 of [Czyzowicz2011Patrolling], also when speeds must stay positive (Remark). Theorem 2: for every $\\tau \\in (0,1]$ and horizon $t \\ge \\tau$, $k \\le e^{4t/\\tau^2}$ robots with speeds $1/i$ keep the idle time at most $\\tau$ during $[0,t]$. -/
-- Restated by review (hub task 7295, ruling of 26 Dec 2026): [Dumitrescu2014Fence] Theorem 1 (p. 6): 32
-- robots of speeds `v, v/2, …, v/32` patrol every circle within `c` times the idle time
-- `L / max_r r v_r` of the cyclic strategy, for one constant `c < 1`.  NOT STATED: Theorem 2 (patrolling
-- during a finite time) and the Remark on positive speeds.
def obligation_Dumitrescu2014Fence_circle_1 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  ∃ c : ℝ, c < 1 ∧ RClaimAt M (Bound.exact 32) (Bound.finite) (Bound.finite)
      (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
        M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
      (fun w => c * (M.realParam .fenceLength w /
        ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w))

/-- **Survey result [Kawamura2020Simple]** (role "other"), on the variant "Closed fence, one-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = one-way: - agents, memory -, time \\tfrac{21}{20}\\times\\text{simple}.  Theorem 10: speeds and a schedule that patrol a circle of length $1.05\\max_r rv_r$ with idle time 1. Kawamura and Soejima conjecture that the cyclic strategy is not within any constant factor of optimal. -/
-- Restated by review (hub task 7295, ruling of 26 Dec 2026): [Kawamura2020Simple] Theorem 10 (p. 12): for
-- some team size `k`, robots of speeds `v, v/2, …, v/k` patrol every circle within the idle time
-- `L / (1.05 max_r r v_r)`, that is a circle of length `1.05 max_r r v_r` with idle time 1.
def obligation_Kawamura2020Simple_circle_2 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
        M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
      (fun w => M.realParam .fenceLength w /
        (21 / 20 * ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w))

/-- **Survey result [Haeupler2019Optimal]** (role "best"), on the variant "Closed fence, one-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = one-way: - agents, memory -, time \\frac{1}{33\\ln\\log_2 k}\\sum_i v_i.  Theorem 2.4: for large $k$ and any speeds, a schedule with idle time 1 on a one-way circle of this length. With speeds $1/i$ the cyclic strategy patrols length 1 and this schedule $\\Theta(\\log k/\\log\\log k)$, so the cyclic strategy is not within a constant factor of optimal, as Kawamura and Soejima conjectured. -/
-- Restated by review (hub task 7295, ruling of 26 Dec 2026): [Haeupler2019Optimal] Theorem 2.4 (p. 6): for
-- every large `k` and any speeds, a one-way schedule of idle time at most `33 ln(log₂ k) L / Σ v_i`, that
-- is a circle of length `Σ v_i / (33 ln(log₂ k))` with idle time 1.  NOT STATED: the consequence for the
-- speeds `1/i` (the ratio to the cyclic strategy is unbounded).
def obligation_Haeupler2019Optimal_circle_3 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
      (fun _ => True)
      (fun w => 33 * Real.log (Real.log (M.team w) / Real.log 2) * (M.realParam .fenceLength w /
        ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

/-- **Survey lower bound [Czyzowicz2011Patrolling]** on the measure `time`: at least L \\le \\sum_i v_i.  Bottleneck: space-time coverage.   -/
-- The precondition: Proposition 2: no schedule has idle time below $1/(v_1+\\dots+v_k)$ on the unit circle, in either direction.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the length `L` of the fence (`M.realParam .fenceLength w`); the sum `Σ_{i<k} v_i` of the robots' speeds (`M.realParam (.speedOf i) w`).
-- Reviewed rewriting of the survey's value: the survey writes the length `L` patrolled with idle time 1, `L ≤ Σ v_i`; on the model's circle of circumference `L` this is the idle time at least `L / Σ v_i` (Proposition 2: in a window of the idle time the robots cover at most its length times `Σ v_i`, and must cover the whole circle).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2011Patrolling_circle_0 (M : Model) (hassumptions : M.assumptions = assumptions_circle) : Prop :=
  RNeedsAt M (fun w => (M.realParam .fenceLength w, M.team w, fun i : ℕ => M.realParam (.speedOf i) w)) (fun _ => True) (fun w => ((M.realParam .fenceLength w) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w)))

-- **Survey optimality**: the measure `time` of the variant "Closed fence, one-way, distinct speeds" is near.  For every set of speeds, within a factor $O(\\log\\log k)$ of the trivial bound $\\sum_i v_i$; the ratio to the cyclic strategy is unbounded.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the factor $O(\\log\\log k)$ between the schedule of [Haeupler2019Optimal] and the bound $\\sum_i v_i$ on the one-way circle.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end circle

end patrolling

end Claims
