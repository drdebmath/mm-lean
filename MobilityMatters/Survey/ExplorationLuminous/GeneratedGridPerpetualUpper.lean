module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
public import MobilityMatters.Theorems.GridPerpetualVOne32

@[expose] public section

/-!
# The perpetual grid rows with chirality: the upper halves (`V^one_32`)

Over the generated models of `grid-fsync-perpetual-chirality` (`φ = 1`) and
`grid-fsync-perpetual-chirality-phi2` (`φ = 2`) (`Assemble/LuminousGridPerpetual.lean`), the
algorithm `V^one_32` of [Bramas2023Chirality] (two robots, three colours `F`, `L`, `R`;
`Theorems/GridPerpetualVOne32.lean`) explores every admitted grid perpetually: an algorithm of
two robots admits the grids with at least two rows and two columns, and `vOne32_solves` /
`vOne32R2_solves` hold on all of them (`2 × 2` included).

| obligation | theorem | status |
|---|---|---|
| `Bramas2023Chirality_grid_fsync_perpetual_chirality_0` (2 robots, ≤ 3 colours, `φ = 1`) | `result_chirality` | proved |
| `optimal_agents_grid_fsync_perpetual_chirality` (`AgentComplexityIs M 2`) | `optimal_agents_chirality` | proved |
| `optimal_colours_grid_fsync_perpetual_chirality`, first conjunct | `optimal_colours_chirality_upper` | proved (second conjunct: Theorem 3, open here) |
| `optimal_agents_grid_fsync_perpetual_chirality_phi2` (`AgentComplexityIs M 2`) | `optimal_agents_chirality_phi2` | proved (witness `V^one_32` read on the `φ = 2` view: two robots, three colours) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVOne32

/-- `V^one_32` explores every grid it admits (`φ = 1`). -/
theorem vOne32_admitted (w : model_grid_fsync_perpetual_chirality.World)
    (hw : model_grid_fsync_perpetual_chirality.admits vOne32 w) :
    model_grid_fsync_perpetual_chirality.Solves vOne32 w :=
  vOne32_solves w.1.1 w.1.2 hw.1 hw.2

/-- `V^one_32` read on the `φ = 2` view explores every grid it admits. -/
theorem vOne32R2_admitted (w : model_grid_fsync_perpetual_chirality_phi2.World)
    (hw : model_grid_fsync_perpetual_chirality_phi2.admits vOne32R2 w) :
    model_grid_fsync_perpetual_chirality_phi2.Solves vOne32R2 w :=
  vOne32R2_solves w.1.1 w.1.2 hw.1 hw.2

/-- **[Bramas2023Chirality], `grid-fsync-perpetual-chirality`: two robots with three colours
explore every grid perpetually — PROVED over the generated model** (the algorithm `V^one_32`,
Theorem 5). -/
theorem result_chirality :
    Claims.exploration_luminous.obligation_Bramas2023Chirality_grid_fsync_perpetual_chirality_0
      model_grid_fsync_perpetual_chirality model_grid_fsync_perpetual_chirality_assumptions :=
  ⟨vOne32, fun _ => le_refl 2, fun _ => le_refl 3, trivial, trivial, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vOne32_admitted⟩

/-- **The agent complexity of `grid-fsync-perpetual-chirality` is two — PROVED over the
generated model**: `V^one_32` (upper half), one robot fails (`two_le_agents_chirality`). -/
theorem optimal_agents_chirality :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_perpetual_chirality
      model_grid_fsync_perpetual_chirality model_grid_fsync_perpetual_chirality_assumptions :=
  ⟨⟨vOne32, le_refl 2, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vOne32_admitted⟩, two_le_agents_chirality⟩

/-- The first conjunct of `optimal_colours_grid_fsync_perpetual_chirality`: two robots with three
colours explore every admitted grid. -/
theorem optimal_colours_chirality_upper :
    Claim model_grid_fsync_perpetual_chirality (Bound.exact 2) (Bound.atMost (fun _ => 3))
      Bound.finite Bound.finite :=
  ⟨vOne32, fun _ => rfl, fun _ => le_refl 3, trivial, trivial, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vOne32_admitted⟩

/-- **The agent complexity of `grid-fsync-perpetual-chirality-phi2` is two — PROVED over the
generated model**: `V^one_32` read on the `φ = 2` view (upper half; two robots, three colours),
one robot fails (`two_le_agents_chirality_phi2`). -/
theorem optimal_agents_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2
      model_grid_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨⟨vOne32R2, le_refl 2, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, vOne32R2_admitted⟩, two_le_agents_chirality_phi2⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper.result_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper.optimal_agents_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper.optimal_colours_chirality_upper
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualUpper.optimal_agents_chirality_phi2
