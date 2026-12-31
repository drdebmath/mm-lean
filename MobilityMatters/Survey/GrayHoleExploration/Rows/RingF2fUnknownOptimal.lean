module

public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownLower
public import MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownUpper

@[expose] public section

/-!
# Five agents that talk only when they meet are optimal on a ring of unknown size (hub task #6266)

Five co-located agents with face-to-face communication explore every oriented ring with a Byzantine
black hole perpetually without knowing its size, and every protocol that does so has at least five
agents.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Thm 7 p. 34 (five agents suffice) with Thm 6 p. 26 (four fail), row `obligation_optimal_agents_ring_f2f_unknown` | `ring_f2f_unknown_optimal` | PROVED (for agents that do not recognise the home, see below) |

## Proof

The upper bound is `RingF2fUnknownUpper.ring_f2f_unknown_five` (hub task #6265), the lower bound is
`RingF2fUnknownLower.ring_f2f_unknown_lb` (#6264), used with the threshold 0 on the size.  The lower
bound asks for an admitted instance; every protocol admits a ring with three nodes (`admitted`).

## Declared deviations

* **The agents do not recognise the home.**  The model gives them no home flag, while in the source the
  nodes are "anonymous except for the home node" (Sect. 1.1, p. 3).  So the optimality proved here is for
  agents that cannot recognise the home.  Compared with the source, the upper bound is not weaker and
  the lower bound is weaker on this point.
* The other deviations of the two imported files apply: the second run of the protocol for five agents
  differs from Algorithm 6, and the memory of the agents is not restricted.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownOptimal

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

/-- Every protocol admits a ring with three nodes: the size is unknown, so only the team is fixed. -/
theorem admitted (alg : model_ring_f2f_unknown.Algo) :
    ∃ w : model_ring_f2f_unknown.World, model_ring_f2f_unknown.admits alg w :=
  ⟨⟨RingF2fUnknownLower.worldOf (alg : GHAlgo).k 3 le_rfl 1 (by decide),
    RingF2fUnknownLower.ringG_oriented (n := 3) le_rfl, fun _ => rfl, fun _ _ => rfl⟩,
    admits_iff.2 ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

/-- **The survey's row** ([Bhattacharya2026GrayHole] Thm 7 p. 34, Thm 6 p. 26): five agents with
face-to-face communication are optimal for perpetual exploration of rings of unknown size with a gray
hole, when the agents do not recognise the home. -/
theorem ring_f2f_unknown_optimal :
    Claims.gray_hole_exploration.obligation_optimal_agents_ring_f2f_unknown_at_model := by
  obtain ⟨alg, ha, -, -, -, ⟨w, hw⟩, hall⟩ := RingF2fUnknownUpper.ring_f2f_unknown_five
  refine ⟨⟨alg, ha w, ⟨w, hw⟩, hall⟩, fun alg hall => ?_⟩
  by_contra hlt
  obtain ⟨w, hw⟩ := admitted alg
  exact RingF2fUnknownLower.ring_f2f_unknown_lb 0 ⟨alg,
    fun _ => Nat.le_of_lt_succ (Nat.lt_of_not_le hlt), trivial, trivial, trivial,
    ⟨w, hw, Nat.zero_le _⟩, fun v hv _ => hall v hv⟩

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUnknownOptimal
