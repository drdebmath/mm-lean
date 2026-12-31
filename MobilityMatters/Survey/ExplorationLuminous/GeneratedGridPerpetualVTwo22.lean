module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
public import MobilityMatters.Theorems.GridPerpetualVTwo22

@[expose] public section

/-!
# The perpetual grid row with chirality at `φ = 2`: two robots, two colours (`V^two_22`)

Over the generated model of `grid-fsync-perpetual-chirality-phi2`
(`Assemble/LuminousGridPerpetual.lean`, `assemblePerpChiralityPhi2`), the algorithm `V^two_22`
of [Bramas2023Chirality] (two robots, two colours `F`, `L`; `Theorems/GridPerpetualVTwo22.lean`,
with two extra pictures for the `3 × 3` grid, where the paper's rules miss the centre) explores
every admitted grid perpetually: an algorithm of two robots admits the grids with at least two
rows and two columns, and `vTwo22_solves` holds on all of them.

| obligation | theorem | status |
|---|---|---|
| `Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0` (≤ 2 robots, ≤ 2 colours) | `result_chirality_phi2` | proved |
| `optimal_colours_grid_fsync_perpetual_chirality_phi2` (two robots: two colours, tight) | `optimal_colours_chirality_phi2` | proved (upper half `V^two_22`, lower half `lb_colours_chirality_phi2`) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo22

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVTwo22

/-- `V^two_22` explores every grid it admits (`φ = 2`). -/
theorem vTwo22_admitted (w : model_grid_fsync_perpetual_chirality_phi2.World)
    (hw : model_grid_fsync_perpetual_chirality_phi2.admits vTwo22 w) :
    model_grid_fsync_perpetual_chirality_phi2.Solves vTwo22 w :=
  vTwo22_solves w.1.1 w.1.2 hw.1 hw.2

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality-phi2`: two robots with two colours
explore every grid perpetually — PROVED over the generated model** (the algorithm `V^two_22`,
Theorem 6, with the correction on the `3 × 3` grid). -/
theorem result_chirality_phi2 :
    Claims.exploration_luminous.obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨vTwo22, fun _ => le_refl 2, fun _ => le_refl 2, trivial, trivial, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vTwo22_admitted⟩

/-- **The colour complexity of two robots at `φ = 2` with chirality is two — PROVED over the
generated model**: `V^two_22` (upper half), two robots with one colour fail on the `13 × 13`
grid (`lb_colours_chirality_phi2`, Theorem 2). -/
theorem optimal_colours_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨⟨vTwo22, fun _ => rfl, fun _ => le_refl 2, trivial, trivial, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vTwo22_admitted⟩,
    lb_colours_chirality_phi2⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo22

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo22.result_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualVTwo22.optimal_colours_chirality_phi2
