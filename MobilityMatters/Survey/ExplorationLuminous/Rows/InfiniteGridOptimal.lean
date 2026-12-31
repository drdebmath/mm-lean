module

public import MobilityMatters.Survey.ExplorationLuminous.Rows.InfiniteGridLower
public import MobilityMatters.Survey.ExplorationLuminous.Rows.InftriFiveRobots
public import MobilityMatters.Survey.ExplorationLuminous.Rows.InfhexFiveRobots

@[expose] public section

/-!
# Five robots are optimal on the infinite triangular and hexagonal grids

Each row combines an algorithm for five robots (`InftriFiveRobots.alg`, `InfhexFiveRobots.alg`) with
the lower bound of five robots (`InfiniteGridLower`).  The model is
`Assemble/LuminousInfGrid.lean`: FSYNC, luminous opaque robots, no compass and no chirality.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Thm 1 (p. 7) and Thm 4 (p. 9), triangular grid, visibility 1 (row `obligation_optimal_agents_inftri_fsync_visit`) | `optimal_agents_inftri_fsync_visit` | PROVED |
| the same, triangular grid, visibility 2 (row `obligation_optimal_agents_inftri_fsync_visit_phi2`) | `optimal_agents_inftri_fsync_visit_phi2` | PROVED |
| [Babicky2026Infinite] Thm 1 (p. 7) and Thms 5, 11, hexagonal grid, visibility 2 (row `obligation_optimal_agents_infhex_fsync_visit_phi2`) | `optimal_agents_infhex_fsync_visit_phi2` | PROVED |

## Where the two halves come from

* **At most five.** The algorithms `A₃^△` (triangular grid, any visibility) and `A⎔₁` (hexagonal
  grid, visibility 2) of [Babicky2026Infinite], each with three colours.
* **At least five.** `InfiniteGridLower.four_robots_fail`: at most four robots miss a node, for every
  visibility radius and every number of colours.

## Declared deviations

* Those of the imported files and of the model.  In particular, on the hexagonal grid a frame is
  admissible if it maps the neighbours of the node to the neighbours of the origin.
* The algorithm of [Das2025Infinite] (five robots, four colours, triangular grid, visibility 2) is
  not used and is NOT FORMALISED; the row needs only one algorithm with five robots.
* The rows do not bound the number of colours: the survey records no colour lower bound for five
  robots.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InfiniteGridOptimal

open MobilityMatters.Assemble.LuminousInfGrid

/-- [Babicky2026Infinite], Theorems 1 and 4: on the infinite triangular grid with visibility 1, five
robots explore and four do not. -/
theorem optimal_agents_inftri_fsync_visit :
    Claims.exploration_luminous.obligation_optimal_agents_inftri_fsync_visit_at_model :=
  ⟨⟨(InftriFiveRobots.alg : InfGridAlgo .tri), le_refl 5, ⟨(), trivial⟩,
    fun _ _ => InftriFiveRobots.alg_solves le_rfl⟩,
    fun a h => not_lt.1 fun hl => InfiniteGridLower.lb_inftri_fsync_visit a () trivial hl (h () trivial)⟩

/-- [Babicky2026Infinite], Theorems 1 and 4: on the infinite triangular grid with visibility 2, five
robots explore and four do not. -/
theorem optimal_agents_inftri_fsync_visit_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_inftri_fsync_visit_phi2_at_model :=
  ⟨⟨(InftriFiveRobots.alg : InfGridAlgo .tri), le_refl 5, ⟨(), trivial⟩,
    fun _ _ => InftriFiveRobots.alg_solves one_le_two⟩,
    fun a h => not_lt.1 fun hl => InfiniteGridLower.lb_inftri_fsync_visit_phi2 a () trivial hl (h () trivial)⟩

/-- [Babicky2026Infinite], Theorems 1, 5 and 11: on the infinite hexagonal grid with visibility 2,
five robots explore and four do not. -/
theorem optimal_agents_infhex_fsync_visit_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_infhex_fsync_visit_phi2_at_model :=
  ⟨⟨InfhexFiveRobots.alg, le_refl 5, ⟨(), trivial⟩, fun _ _ => InfhexFiveRobots.alg_solves⟩,
    fun a h => not_lt.1 fun hl => InfiniteGridLower.lb_infhex_fsync_visit_phi2 a () trivial hl (h () trivial)⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InfiniteGridOptimal
