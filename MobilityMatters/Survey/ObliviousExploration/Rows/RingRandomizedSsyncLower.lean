module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingRandomizedSsync
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.RandomizedThreeFail

@[expose] public section
/-!
# Lower bound of `ring-randomized-ssync`: three probabilistic robots do not explore every ring

Hub task #6386; the row is stated over the generated model `Models.model_ring_randomized_ssync`
(audit #298, engine #829).

| Source | Lean | Status |
|---|---|---|
| [Devismes2013Probabilistic] RR-6838, Corollary 2, p. 15, as the survey row (no team of at most three robots explores and stops on every ring) | `obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model` | PROVED |
| the same, for each ring of `n ≥ 9` nodes and `1 ≤ k ≤ 3` robots | `three_robots_fail` | PROVED |
| the same, for each ring of `k < n ≤ 8` nodes (with Theorem 2, p. 11, for `k = 3`, `n = 4`) | -- | NOT FORMALISED here (the row does not need it; `k = 1` is `RingRandomized.one_robot_fails`) |
| Lemma 1, p. 8 (a sequential computation visits at most one new node per move) | `path_card` | PROVED (as used) |
| Lemma 4 and Corollary 1, pp. 9-10 (distinguishable configurations with a tower) | inside `three_robots_fail` | PROVED (as used, on a shortest computation) |

**Declared deviations.**
* The count is cruder than the paper's: a tower of all `k` robots counts as one more class, and the
  move that forms the first tower counts as a visit.  This gives `n ≤ k + ⌊n/2⌋ + 1`, false for `n ≥ 9`,
  where the paper gets `n - k + 1 ≤ ⌊n/2⌋`, false for `n > 4`.
* The model asks for termination with probability 1; the paper asks for finite expected time, which
  is stronger, so the impossibility here implies the paper's on these rings.
* The adversary is sequential until the configuration is terminal, as in the paper's Lemmas 1-5.

**Proof.**  A `Step` activates one robot, with an outcome of positive probability; a configuration is
`Terminal` if every robot stays with probability 1.
1. `exists_reach`: a solving program has a sequence of `Step`s from every start without towers to a
   terminal configuration.  The strategy activates, in every even round, a robot that can move.  Almost
   surely no outcome of probability 0 occurs, and every outcome of positive probability occurs in
   infinitely many even rounds, so the run stops only in a terminal configuration.
2. `path_visits`: every such sequence visits all nodes, because the adversary can follow it with
   positive probability and then activate everybody.
3. `Reach.sim`: rotations, reflections and renamings of the robots preserve the sequences.  So on a
   shortest sequence all configurations after the first have a tower and no two are alike;
   `tower_canon` leaves `⌊n/2⌋ + 1` classes.

**Non-vacuity.**  `small_teams_admitted`: teams of one to three robots are admitted.  The goal is attainable
in the same model: four robots solve the rings of 5 to 8 nodes
(`RowsRingRandomizedSsync.four_robots_explore`, #6093; not imported here).

**Files.**  The proof of `three_robots_fail` is in `Rows/Shared/RandomizedThreeFail.lean` (same names and
namespace); this file has the row and `small_teams_admitted`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncLower

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized

/-! ## The row -/

/-- Every team of one to three robots is admitted on the ring of nine nodes, so the class of the
row is inhabited by the teams it excludes. -/
theorem small_teams_admitted (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) :
    ∃ p : RandRingProgram, p.robots = k ∧
      Models.model_ring_randomized_ssync.admits p (⟨9, by norm_num⟩ : ObliviousRingInstance) :=
  ⟨⟨k, fun _ _ _ => .stay, fun _ _ _ => MeasurableSet.const _⟩, rfl, hk,
    show k < 9 by omega⟩

/-- **Survey lower bound** ([Devismes2013Probabilistic] RR-6838, Corollary 2, p. 15): no program of
at most three probabilistic robots explores and stops on every ring; the adversary chooses the
ring of nine nodes. -/
theorem obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model := by
  rintro ⟨p, hagents, -, -, -, ⟨w, hw, -⟩, hall⟩
  have hk : 0 < p.robots := hw.1
  have hk3 : p.robots ≤ 3 := hagents w
  exact three_robots_fail p hk hk3 ⟨9, by norm_num⟩ le_rfl
    (hall ⟨9, by norm_num⟩ ⟨hk, show p.robots < 9 by omega⟩ trivial)

end MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncLower
