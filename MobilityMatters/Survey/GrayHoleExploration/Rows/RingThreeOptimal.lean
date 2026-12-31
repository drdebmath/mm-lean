module

public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingTwoAgents
public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUpper
public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesUpper

@[expose] public section

/-!
# Three agents are optimal on rings with whiteboards or pebbles (hub task #6259)

For every ring size `n ≥ 4`, three agents explore every ring of size `n` with a gray hole, and every
protocol that explores all of them has at least three agents.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 10 p. 10 with Thm 2 p. 5 and Cor. 3 p. 6; whiteboards, co-located | `ring_whiteboards_optimal` | PROVED |
| [Goswami2025Perpetual] Thms 13 and 14 pp. 13 and 15 with Thm 2 p. 5; whiteboards, any start | `ring_whiteboards_scattered_optimal` | PROVED |
| [Goswami2025Perpetual] Thms 7 and 8 pp. 7 and 9 with Cor. 4 p. 6; two pebbles at the home | `ring_pebbles_optimal` | PROVED |
| the two bounds together, for each size | `optimal_of_upper` | PROVED |

## Proof

The upper bounds are those of `RingWhiteboardsUpper` (hub task #6257) and `RingPebblesUpper` (#6258).
The lower bound is `RingTwoAgents.question_ring` (#6256), stated there for the class of all sizes at
least 4.  The size is known, so an algorithm admits rings of one size only, and an algorithm that
explores all its rings of size `n ≥ 4` explores all its rings of size at least 4.

## Declared deviations

* The rows are read for each `n ≥ 4`; for `n = 3` two agents suffice ([Bhattacharya2026GrayHole]
  Prop. 2 with `f = 0`).
* The deviations of the three imported files apply: a board is unbounded and its size is not measured;
  the lower bound for any start uses the start with all agents at the home, so it does not cover
  pairwise distinct starts.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingThreeOptimal

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GrayHole

/-- **Three agents are optimal for each size `n ≥ 4`**, on rings of known size with a Byzantine black
hole and honest agents, as soon as three agents suffice for size `n`. -/
theorem optimal_of_upper {axes : GHAxes} (hT : axes.topology = .ring) (hh : axes.hole = .byzantine)
    (ht : axes.target = none) (hf : axes.faults = .none) (hs : axes.knowledge = .size)
    {goal : GHGoal} {n : ℕ} (hn : 4 ≤ n)
    (hup : ∃ alg : (assemble axes goal).Algo, (assemble axes goal).agents alg ≤ 3 ∧
      (∃ w, (assemble axes goal).admits alg w ∧ (assemble axes goal).size w = n) ∧
      ∀ w, (assemble axes goal).admits alg w → (assemble axes goal).size w = n →
        (assemble axes goal).Solves alg w) :
    AgentComplexityIsOn (assemble axes goal) (fun w => (assemble axes goal).size w = n) 3 := by
  obtain ⟨alg, ha, ⟨w, hw, hwn⟩, hall⟩ := hup
  refine ⟨⟨alg, ha, ⟨w, hwn, hw⟩, fun w h1 h2 => hall w h2 h1⟩, ?_⟩
  rintro alg ⟨w, hwn, hw⟩ hall
  by_contra hlt
  refine RingTwoAgents.question_ring hT hh ht hf goal
    ⟨alg, fun _ => by show (assemble axes goal).agents alg ≤ 2; omega, trivial, trivial, trivial,
      ⟨w, hw, le_of_le_of_eq hn hwn.symm⟩, fun v hv _ => hall v ?_ hv⟩
  exact (((admits_iff.1 hv).2.1 hs).trans ((admits_iff.1 hw).2.1 hs).symm).trans hwn

/-- [Goswami2025Perpetual] Thm 10 p. 10, Thm 2 p. 5, Cor. 3 p. 6: with whiteboards and a common home,
three agents are optimal on rings of every size `n ≥ 4`. -/
theorem ring_whiteboards_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_ring_whiteboards_at_model := by
  intro n hn
  obtain ⟨C, hC⟩ := RingWhiteboardsUpper.ring_whiteboards_upper
  obtain ⟨alg, ha, hw, hall⟩ := hC n (by omega)
  exact optimal_of_upper (axes := axes_ring_whiteboards) rfl rfl rfl rfl rfl hn
    ⟨alg, ha, hw, fun w h1 h2 => (hall w h1 h2).1⟩

/-- [Goswami2025Perpetual] Thms 13 and 14 pp. 13 and 15, Thm 2 p. 5: with whiteboards and any start, three agents are
optimal on rings of every size `n ≥ 4`. -/
theorem ring_whiteboards_scattered_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_ring_whiteboards_scattered_at_model := by
  intro n hn
  obtain ⟨C, hC⟩ := RingWhiteboardsUpper.ring_whiteboards_scattered_upper
  obtain ⟨alg, ha, hw, hall⟩ := hC n (by omega)
  exact optimal_of_upper (axes := axes_ring_whiteboards_scattered) rfl rfl rfl rfl rfl hn
    ⟨alg, ha, hw, fun w h1 h2 => (hall w h1 h2).1⟩

/-- [Goswami2025Perpetual] Thms 7 and 8 pp. 7 and 9, Cor. 4 p. 6: with two pebbles at the common home,
three agents are optimal on rings of every size `n ≥ 4`. -/
theorem ring_pebbles_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_ring_pebbles_at_model := by
  intro n hn
  obtain ⟨C, hC⟩ := RingPebblesUpper.ring_pebbles_upper
  obtain ⟨alg, ha, hw, hall⟩ := hC n (by omega)
  exact optimal_of_upper (axes := axes_ring_pebbles) rfl rfl rfl rfl rfl hn
    ⟨alg, ha, hw, fun w h1 h2 => (hall w h1 h2).1⟩

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingThreeOptimal
