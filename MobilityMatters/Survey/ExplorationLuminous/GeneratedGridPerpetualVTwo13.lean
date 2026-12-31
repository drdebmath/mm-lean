module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
public import MobilityMatters.Theorems.GridPerpetualVTwo13

@[expose] public section

/-!
# The perpetual grid row with chirality at `φ = 2`: three oblivious robots (`V^two_13`)

Over the generated model of `grid-fsync-perpetual-chirality-phi2`
(`Assemble/LuminousGridPerpetual.lean`, `assemblePerpChiralityPhi2`), the algorithm `V^two_13`
of [Bramas2023Chirality] (three robots, one colour; `Theorems/GridPerpetualVTwo13.lean`, the
paper's pictures as drawn, no correction) explores every admitted grid perpetually: an algorithm
of three robots admits the grids with at least three rows and three columns (the paper's
precondition, "at least `n` lines and `n` columns"), and `vTwo13_solves` holds on all of them.

| obligation | theorem | status |
|---|---|---|
| `Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1` (≤ 3 robots, ≤ 1 colour) | `result_three_oblivious_phi2` | proved |

The survey records the result with the assumptions "exclusive" and "opaque robots"; the model's
robots are transparent and may share a node, and the transcription reads the paper's hidden nodes
as "anything", so the claim proved here is the paper's; the run never builds a tower nor crosses
two robots on an edge (`search/grid-perpetual/vtwo13.py`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo13

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVTwo13

/-- `V^two_13` explores every grid it admits (`φ = 2`). -/
theorem vTwo13_admitted (w : model_grid_fsync_perpetual_chirality_phi2.World)
    (hw : model_grid_fsync_perpetual_chirality_phi2.admits vTwo13 w) :
    model_grid_fsync_perpetual_chirality_phi2.Solves vTwo13 w :=
  vTwo13_solves w.1.1 w.1.2 hw.1 hw.2

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality-phi2`: three oblivious robots (one
colour) explore every grid perpetually — PROVED over the generated model** (the algorithm
`V^two_13`, Theorem 7). -/
theorem result_three_oblivious_phi2 :
    Claims.exploration_luminous.obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨vTwo13, fun _ => le_refl 3, fun _ => le_refl 1, trivial, trivial, ⟨⟨(3, 3), by norm_num, by norm_num⟩, by decide, by decide⟩, vTwo13_admitted⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo13

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo13.result_three_oblivious_phi2
