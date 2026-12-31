module

public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredLower
public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredUpper

@[expose] public section

/-!
# Four scattered agents with one pebble each are optimal (hub task #6262)

For every sufficiently large `n`, four agents with one pebble each explore every ring of size `n` with
a Byzantine black hole from every start, and every protocol that does so has at least four agents.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thms 11 and 12 pp. 10 and 12 (four agents suffice) with Thm 5 p. 6 (three fail) | `ring_pebbles_scattered_optimal` | PROVED |

## Proof

The upper bound is `RingPebblesScatteredUpper.ring_pebbles_scattered_upper` (hub task #6261), the lower
bound is `RingPebblesScatteredLower.ring_pebbles_scattered_lb` (#6260), stated there for the class of all
sizes at least `n₀`.  The size is known, so an algorithm admits rings of one size only, and an algorithm
that explores all its rings of size `n ≥ n₀` explores all its rings of size at least `n₀`.

## Declared deviations

* The row asks for some threshold on the size; it is the larger of 3 and the threshold of the lower
  bound (60 in the proof of #6260).
* The deviations of the two imported files apply: the protocol for four agents is not the one of the
  source, and the starts of the lower bound are at distance 20, 20 and `n - 40`, not equally spaced.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredOptimal

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GrayHole

/-- [Goswami2025Perpetual] Thms 11 and 12 pp. 10 and 12, Thm 5 p. 6: with one pebble per agent and any
start, four agents are optimal on rings of every sufficiently large known size. -/
theorem ring_pebbles_scattered_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_ring_pebbles_scattered_at_model := by
  obtain ⟨n₀, hlow⟩ := RingPebblesScatteredLower.ring_pebbles_scattered_lb
  obtain ⟨C, hC⟩ := RingPebblesScatteredUpper.ring_pebbles_scattered_upper
  refine ⟨max n₀ 3, fun n hn => ?_⟩
  have h0 : n₀ ≤ n := (le_max_left _ _).trans hn
  obtain ⟨alg, ha, ⟨w, hw, hwn⟩, hall⟩ := hC n ((le_max_right _ _).trans hn)
  refine ⟨⟨alg, ha, ⟨w, hwn, hw⟩, fun w h1 h2 => (hall w h2 h1).1⟩, ?_⟩
  rintro alg ⟨w, hwn, hw⟩ hall
  by_contra hlt
  refine hlow ⟨alg, fun _ => Nat.le_of_lt_succ (not_le.1 hlt), trivial, trivial, trivial,
    ⟨w, hw, le_of_le_of_eq h0 hwn.symm⟩, fun v hv _ => hall v ?_ hv⟩
  exact (((admits_iff.1 hv).2.1 rfl).trans ((admits_iff.1 hw).2.1 rfl).symm).trans hwn

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredOptimal
