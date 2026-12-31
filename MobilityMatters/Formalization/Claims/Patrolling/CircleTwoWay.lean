module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `circle_two_way` of the family `patrolling`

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

section circle_two_way
-- Variant "Closed fence, two-way, distinct speeds".

/-- The variant's assumptions, as the survey records them: domain = circle, faults = none, movement = two-way. -/
def assumptions_circle_two_way : Assumptions :=
  [("domain", "circle"), ("faults", "none"), ("movement", "two-way")]

/-- **Survey result [Czyzowicz2011Patrolling]** (role "introductory"), on the variant "Closed fence, two-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = two-way: - agents, memory -, time \\tfrac{36}{35}\\times\\text{simple}.  For $k = 2$ no schedule moving in both directions beats the cyclic strategy (Theorem 4). For three robots with speeds $1, \\tfrac12, \\tfrac13$ a schedule in which some robots reverse has idle time $\\tfrac{35}{36}$, below the idle time $1$ of the cyclic strategy and of the partition (Theorem 5; the conference version omits the analysis and gives the schedule as a figure). Dumitrescu, Ghosh and Tóth restate these idle times (35/36 against 12/11 for the partition and 1 for the cyclic strategy) [Dumitrescu2014Fence]. -/
-- Restated by review (hub task 7295, ruling of 26 Dec 2026): [Czyzowicz2011Patrolling] Theorem 5 (p. 710):
-- three robots of speeds `v, v/2, v/3` patrol every circle within `35/36` of the better simple strategy,
-- the cyclic one (`L / max_r r v_r`) or the partition (`2L / Σ v_i`).  NOT STATED: Theorem 4 (two robots)
-- and that no one-way schedule does so (Theorem 3).
def obligation_Czyzowicz2011Patrolling_circle_two_way_0 (M : Model) (hassumptions : M.assumptions = assumptions_circle_two_way) : Prop :=
  RClaimAt M (Bound.exact 3) (Bound.finite) (Bound.finite)
      (fun w => ∀ i < M.team w, M.realParam (.speedOf i) w =
        M.realParam (.speedOf 0) w / ((i : ℝ) + 1))
      (fun w => 35 / 36 * min (M.realParam .fenceLength w /
          ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w)
        (2 * M.realParam .fenceLength w / ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

/-- **Survey result [Dumitrescu2014Fence]** (role "best"), on the variant "Closed fence, two-way, distinct speeds", under the assumptions domain = circle, faults = none, movement = two-way: - agents, memory -, time \\to\\tfrac32\\times\\text{simple}.  Proposition 1 (train algorithm $A_3$): robots $a_2,\\dots,a_k$ equally spaced move one way at speed $v_k$, and the fastest robot $a_1$ shuttles back and forth along the arc between the end and the start of the train. With $v_1 = 1$ and $v_2 = \\dots = v_k = 1/k$ its idle time tends to $2/3$, against $1$ for the partition and the cyclic strategy; for every $k \\ge 4$ some speeds make it beat both. Proposition 2: for every $k \\ge 2$ some speeds have an optimal schedule that leaves up to $k-1$ robots unused (on a segment every robot is needed). -/
-- Restated by review (hub task 7295, ruling of 26 Dec 2026): [Dumitrescu2014Fence] Proposition 1 (p. 9,
-- the train algorithm): `k` robots of speeds `v, v/k, …, v/k` patrol every circle within `c k` times the
-- better simple strategy, with `c k < 1` for `k ≥ 5` and `c k → 2/3`.  The source says `k ≥ 4`; its proof
-- needs `v_1/v_2 ≥ 2 + √5` and `v_1 ≤ k v_2`, hence `k ≥ 5` (`CircleBounds.train_four`).  NOT STATED:
-- Proposition 2 (unused robots).
def obligation_Dumitrescu2014Fence_circle_two_way_1 (M : Model) (hassumptions : M.assumptions = assumptions_circle_two_way) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k, 5 ≤ k → c k < 1) ∧ Filter.Tendsto c Filter.atTop (nhds (2 / 3)) ∧
      ∀ k, 5 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
        (fun w => ∀ i < M.team w, 1 ≤ i → M.realParam (.speedOf i) w =
          M.realParam (.speedOf 0) w / k)
        (fun w => c k * min (M.realParam .fenceLength w /
            ⨆ r : Fin (M.team w), ((r : ℝ) + 1) * M.realParam (.speedOf r) w)
          (2 * M.realParam .fenceLength w /
            ∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w))

-- **Survey optimality**: the measure `time` of the variant "Closed fence, two-way, distinct speeds" is unknown.  The largest ratio between optimal schedules and the simple strategies is unknown; it tends to at least $3/2$ for large $k$ [Dumitrescu2014Fence] and is at most 2.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the largest ratio between optimal schedules and the best simple strategy on the two-way circle? It lies between $3/2$ [Dumitrescu2014Fence] and 2, since partition patrols $\\sum_i v_i/2$ and no schedule patrols more than $\\sum_i v_i$ (Proposition 2 of [Czyzowicz2011Patrolling]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end circle_two_way

end patrolling

end Claims
