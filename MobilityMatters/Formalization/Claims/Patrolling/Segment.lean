module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `segment` of the family `patrolling`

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

section segment
-- Variant "Open fence, distinct speeds".

/-- The variant's assumptions, as the survey records them: domain = segment, faults = none, movement = two-way. -/
def assumptions_segment : Assumptions :=
  [("domain", "segment"), ("faults", "none"), ("movement", "two-way")]

/-- **Survey result [Czyzowicz2011Patrolling]** (role "introductory"), on the variant "Open fence, distinct speeds", under the assumptions domain = segment, faults = none, movement = two-way: - agents, memory -, time \\text{partition optimal for } k=2.  Introduces patrolling by robots with distinct speeds; shows the partition strategy optimal for $k=2$ (Theorem 1) and conjectures it optimal for every $k$ (Conjecture 1); [Kawamura2015Fence] disproved the conjecture. -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the length `L` of the fence (`M.realParam .fenceLength w`); the sum `Σ_{i<k} v_i` of the robots' speeds (`M.realParam (.speedOf i) w`).
-- Reviewed rewriting of the survey's value: the survey names the partition strategy and its optimality for `k = 2`; the value of the partition is Proposition 1, idle time `2 / Σ v_i` on the unit segment, so `2L / Σ v_i` on the model's segment of length `L`, for every team (Theorem 1, the optimality for `k = 2`, is not stated).
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (1 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Czyzowicz2011Patrolling_segment_0 (M : Model) (hassumptions : M.assumptions = assumptions_segment) : Prop :=
  ∀ k : ℕ, 1 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (((2 : ℝ) * (M.realParam .fenceLength w)) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w)))

/-- **Survey result [Kawamura2015Fence]** (role "other"), on the variant "Open fence, distinct speeds", under the assumptions domain = segment, faults = none, movement = two-way: - agents, memory -, time \\text{partition optimal for } k=2,3. -/
-- Restated (hub task 304, ruling of 19 Nov 2026, R1): [Kawamura2015Fence] Thm 3 (k = 2; also
-- [Czyzowicz2011Patrolling] Thm 1) and Thm 4 (k = 3), pp.2-3: the partition-based strategy is
-- optimal.  Its value is 2L / Σ_{i<k} v_i (result 0, [Czyzowicz2011Patrolling] Prop. 1), so
-- optimality is the lower bound: for every value of (L, k, speeds) with k ∈ {2, 3}, every
-- algorithm that meets the goal has instances with those values whose idle time comes
-- arbitrarily close to 2L / Σ v_i (`RNeedsAt`).  The upper half is result 0.  STATED ONLY.
def obligation_Kawamura2015Fence_segment_1 (M : Model) (hassumptions : M.assumptions = assumptions_segment) : Prop :=
  RNeedsAt M (fun w => (M.realParam .fenceLength w, M.team w, fun i : ℕ => M.realParam (.speedOf i) w)) (fun w => M.team w = 2 ∨ M.team w = 3) (fun w => (2 * M.realParam .fenceLength w) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

-- **Survey result [Dumitrescu2014Fence]** (role "other"), on the variant "Open fence, distinct speeds", under the assumptions domain = segment, faults = none, movement = two-way: - agents, memory -, time \\to\\tfrac{25}{24}\\times\\text{partition}.  Theorem 3: for every integer $x \\ge 2$, $k = 4x+1$ robots with $v_1 + \\dots + v_k = 16x+1$ patrol a segment of length $25x/3$ with idle time 1, against $(16x+1)/2$ for the partition; this improved the counterexample of [Kawamura2015Fence] and is superseded by the $4/3$ of [Kawamura2020Simple].
-- Not stated (hub task 304, ruling of 19 Nov 2026, R2).  [Dumitrescu2014Fence] Thm 3 (Sect. 4;
-- Sect. 1 item 2, p.4): for every x >= 2, k = 4x+1 robots with Σ v_i = 16x+1 patrol a segment of
-- length 25x/3 with idle time 1 (partition: (16x+1)/2).  The speeds of the construction are given
-- only in Sect. 4 and are not transcribed; an exact row would be RClaimAt with D := (team = 4x+1,
-- speeds = the paper's, len = 25x/3) and f := 1 (possible proof task).  The generated row `Claim M finite finite finite finite` holds by the partition strategy (result 0) and is weaker than the source, so it is not booked.

-- **Survey result [Kawamura2020Simple]** (role "other"), on the variant "Open fence, distinct speeds", under the assumptions domain = segment, faults = none, movement = two-way: - agents, memory -, time \\tfrac43\\times\\text{partition}.  Schedules that patrol a segment $4/3$ times longer than partition (efficiency approaching $2/3$); Kawamura and Soejima conjectured that $2/3$ is the best efficiency, which [Haeupler2019Optimal] disproved.
-- Not stated (hub task 304, ruling of 19 Nov 2026, R3).  [Kawamura2020Simple] Sect. 2.1 p.2: schedules
-- patrolling 4/3 times the partition's length; the speeds and schedule of the construction are not
-- transcribed, and the survey writes a ratio, not a value in the instance's parameters.  The generated row `Claim M finite finite finite finite` holds by the partition strategy (result 0) and is weaker than the source, so it is not booked.

-- **Survey result [Haeupler2019Optimal]** (role "best"), on the variant "Open fence, distinct speeds", under the assumptions domain = segment, faults = none, movement = two-way: - agents, memory -, time \\to 2\\times\\text{partition}.  Theorem 2.3: for large $k$, $k-1$ robots of speed 1 and one of speed $\\Theta(\\sqrt k)$ patrol a segment with efficiency $1 - 3.5/\\sqrt k$, where partition has efficiency $1/2$. By Theorem 2.1 and Lemma 2.2, efficiency $1-\\varepsilon$ needs $\\Omega(\\varepsilon^{-2})$ robots and a speed ratio $\\Omega(\\varepsilon^{-1})$, so the construction is asymptotically optimal.
-- Not stated (hub task 304, ruling of 19 Nov 2026, R4).  [Haeupler2019Optimal] Thm 2.3 p.5: "for any
-- sufficiently large k" (no threshold) k-1 robots of speed 1 and one of speed Θ(√k) reach
-- efficiency 1 - 3.5/√k; the exact speed is in the appendix construction, not transcribed.
-- Thm 2.1 is the stated lower bound lb_1; Lemma 2.2 is not stated.  The generated row `Claim M finite finite finite finite` holds by the partition strategy (result 0) and is weaker than the source, so it is not booked.

-- **Survey lower bound [Kawamura2015Fence]** on the measure `time`: at least \\text{partition is not optimal}.  Bottleneck: distinct speeds.  
-- The precondition: counterexample with $k = 6$ agents.
-- Not stated in the real parameters (reviewed table `REAL_PARAM_VARIANTS`):
-- prose: `partition is not optimal`; [Kawamura2015Fence] Thm 1 p.2: k = 6, speeds
-- 1,1,1,1,7/3,1/2 patrol length 7/2 with idle 1 (partition 41/12); an RClaimAt at that
-- instance is a possible proof task (declined 19 Nov 2026)
-- The bound \\text{partition is not optimal} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey lower bound [Haeupler2019Optimal]** on the measure `time`: at least L \\le \\sum_i \\frac{v_i}{1+v_i/v_{\\max}} < 2\\times\\text{partition}.  Bottleneck: space-time coverage.   -/
-- The precondition: Theorem 2.1: the longest segment patrolled with idle time 1, where $v_{\\max}$ is the largest speed.
-- The precondition: with equal speeds it gives the partition's $\\sum_i v_i/2$; for $k$ robots the efficiency $L/\\sum_i v_i$ is at most $1 - 1/\\sqrt{k+1}$ (Lemma 2.2).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the length `L` of the fence (`M.realParam .fenceLength w`); the sum `Σ_{i<k} v_i / (1 + v_i / v_max)` over the robots' speeds, `v_max` the largest of them (`M.realParam (.speedOf i) w`).
-- Reviewed rewriting of the survey's value: the survey writes the length `L` patrolled with idle time 1, `L ≤ Σ_i v_i/(1 + v_i/v_max)` (Theorem 2.1), and its comparison with the partition; scaling the time, the idle time of the model's segment of length `L` is at least `L / H`.
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Haeupler2019Optimal_segment_1 (M : Model) (hassumptions : M.assumptions = assumptions_segment) : Prop :=
  RNeedsAt M (fun w => (M.realParam .fenceLength w, M.team w, fun i : ℕ => M.realParam (.speedOf i) w)) (fun _ => True) (fun w => ((M.realParam .fenceLength w) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w / (1 + M.realParam (.speedOf i) w / (⨆ i : Fin (M.team w), M.realParam (.speedOf i) w)))))

/-- **Survey optimality**: the measure `time` of the variant "Open fence, distinct speeds" is tight.  The largest ratio between optimal schedules and partition tends to 2 and is never reached [Haeupler2019Optimal]. -/
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the tightness is
-- stated on the model's real measure `cost`, in the real parameters of
-- the instance (reviewed table `REAL_PARAM_VARIANTS`): the upper bound of the
-- best result (`RClaimAt`) and the lower bound (`RNeedsAt`, a supremum for each
-- value of the parameters).
-- The best result's bound is not read in the parameters, so only the lower
-- half of the tightness is stated.
def obligation_optimal_time_segment (M : Model) (hassumptions : M.assumptions = assumptions_segment) : Prop :=
  RNeedsAt M (fun w => (M.realParam .fenceLength w, M.team w, fun i : ℕ => M.realParam (.speedOf i) w)) (fun _ => True) (fun w => ((M.realParam .fenceLength w) / (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w / (1 + M.realParam (.speedOf i) w / (⨆ i : Fin (M.team w), M.realParam (.speedOf i) w)))))

-- **Open question of the survey**: Is computing an optimal schedule for given speeds on a segment hard?
-- Not stated (hub task 304, ruling of 19 Nov 2026, OPEN; precedent #301 R4).  Source not located:
-- no paper in papers/ poses it; [Kawamura2020Simple] Sect. 5 conjectures hardness only for the
-- Discretized Point Patrolling Problem, not the segment (survey-data note for the coordinator).
-- The engine has no complexity of computing a schedule; it was the placeholder `True`.

end segment

end patrolling

end Claims
