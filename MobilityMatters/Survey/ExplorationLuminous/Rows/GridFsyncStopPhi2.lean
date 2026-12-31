module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridFsyncStopPhi2Four

@[expose] public section

/-!
# Grids, FSYNC, terminating, no chirality, `φ = 2`: the rows of hub task #697

| Source | Lean name | Status |
| --- | --- | --- |
| [Nagahama2022Grid] §4.2.4 (PDF p. 12): 4 robots, 1 colour (Algorithm 2 with `W` replaced by two `G`'s) | `obligation_Nagahama2022Grid_grid_fsync_stop_phi2_1` | PROVED (via subtask #704, `GridFsyncStopPhi2Four.four_one_colour_explores`, proved sorry-free) |

The row is reduced to `four_one_colour_explores` (subtask #704): some `GridAlgo2` with four
robots and one colour solves `Solves2G` on every grid of `GridWorld`.  The bounds `≤ 4` robots and
`≤ 1` colour follow from its equalities, the class is inhabited by the `2 × 3` grid.

Declared readings of audit #246 (accepted, commit `2ef92d7f`) that the proof relies on: the model
is `Assemble.LuminousGridVariants.assemblePhi2`; instances `GridWorld` = the source's
`m ≥ 2, n ≥ 3` in both orientations; the rule reads the own colour, the own node's colour counts
and the canonical `φ = 2` view (no `m`, `n`); one designated start per grid; towers and colour
counts (strong multiplicity); no chirality = the scheduler picks a symmetry realising the
canonical view (`Admissible2G`); FSYNC; terminating goal = eventually constant configuration
with every node visited (G1).  The source's construction is informal; any correct algorithm
proves this existential row.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridFsyncStopPhi2

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.LuminousGridVariants

/-- **[Nagahama2022Grid] §4.2.4**: four robots with one colour (oblivious) suffice. -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_phi2_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_1
      model_grid_fsync_stop_phi2 model_grid_fsync_stop_phi2_assumptions := by
  obtain ⟨alg, hr, hc, hs⟩ := GridFsyncStopPhi2Four.four_one_colour_explores
  refine ⟨alg, fun _ => ?_, fun _ => ?_, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, ?_⟩
  · show alg.robots ≤ 4
    omega
  · show alg.colours ≤ 1
    omega
  · intro w _
    exact hs w.1.1 w.1.2 w.2

end MobilityMatters.Survey.ExplorationLuminous.RowsGridFsyncStopPhi2

#print axioms MobilityMatters.Survey.ExplorationLuminous.RowsGridFsyncStopPhi2.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_1
