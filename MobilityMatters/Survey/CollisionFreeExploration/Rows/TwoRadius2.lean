module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Protocol
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ColourZero

@[expose] public section

/-!
# Collision-free exploration, `two-radius-2`: the colour row

Hub task 411. Variant `two_radius_2` of the family `collision-free-exploration` (two identical
agents on an anonymous connected port-labelled graph with `n ≥ 3` nodes, told an upper bound
`N ≥ n`, seeing the ball of radius 2 with the other agent and the port by which they entered
their node; adversarial wake-up; no pebbles), model `Models.model_two_radius_2`. Audit: hub task
187 (accepted, commit `372e68de`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2025Deterministic] Theorem 3.1, p. 15: time `O(R(N) log N)` | `obligation_Bhagat2025Deterministic_two_radius_2_0` (in `Rows/TwoRadius2ViewExp.lean`) | PROVED there |
| [Papin2026Deterministic] Theorem 9.1, PDF p. 12: time `O(R(N))` | `obligation_Papin2026Deterministic_two_radius_2_1` (in `Rows/TwoRadius2ViewExp.lean`) | PROVED there |
| the existence of an algorithm, no time bound | `TwoRadius2Protocol.two_radius_2_explore` | PROVED there (hub task 495) |
| survey "No pebbles." ([Bhagat2025Deterministic] p. 2, [Papin2026Deterministic] p. 4) | `obligation_optimal_colours_two_radius_2` | PROVED (from the result row via `ColourZero.colourComplexity_zero_of_claimT`) |

**Where the row comes from.** The two result rows had no time bound until 27 Dec 2026 and were
proved here; they now have the bounds of the sources, in the time `R` of any single-agent
exploration (hub tasks 7354 and 7355). The colour row `ColourComplexityIs model_two_radius_2 0`
needs existence only: `TwoRadius2Protocol.two_radius_2_explore`. Its algorithm `TwoRadius2Algo.r2Algo`
follows the architecture of [Papin2026Deterministic] Algorithm 1 with its own, simpler handshake
(see `Lemmas/TwoRadius2Protocol.lean`). Papin §3 (PDF pp. 4-5) shows that Bhagat's ProvisionalStop
can collide. The row follows from that claim (`ColourZero.colourComplexity_zero_of_claimT`, hub task 456): the model requires `colours = 0` of
every admissible algorithm when the variant gives no help (`help := .none`), and the lower half
`0 ≤ colours` is trivial.

**Declared deviations relied on** (audit #187, model docstring): vision read as radius 2
([Papin2026Deterministic] p. 4 says "distance less than 2"; its Def. 4.1, p. 6, needs radius 2);
the times are not in this file. `knowledge := .boundN` matches both sources
(E2 does not apply).

-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- **Row `obligation_optimal_colours_two_radius_2`** (the survey's "No pebbles."): some
algorithm with zero pebble colours meets the goal in every instance it admits, and no algorithm
uses fewer. -/
theorem obligation_optimal_colours_two_radius_2 :
    Claims.collision_free_exploration.obligation_optimal_colours_two_radius_2
      model_two_radius_2 model_two_radius_2_assumptions :=
  ColourZero.colourComplexity_zero_of_claimT axes_two_radius_2 familyGoal rfl
    TwoRadius2Protocol.two_radius_2_explore

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2
