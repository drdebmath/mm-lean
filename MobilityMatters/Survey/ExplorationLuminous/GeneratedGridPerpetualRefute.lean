module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetual
public import MobilityMatters.Theorems.GridPerpetualTwoColourTableSolves

@[expose] public section

/-!
# The perpetual grid row with chirality at `φ = 1`: two colours suffice for two robots

Over the generated model of `grid-fsync-perpetual-chirality` (`Assemble/LuminousGridPerpetual.lean`,
`assemblePerpChirality`: FSYNC, `φ = 1`, common chirality, towers allowed, **a designated start per
grid**), the algorithm `twoColAlgo` (`Theorems/GridPerpetualTwoColourTable*.lean`: two robots,
two colours, a table of 30 views found by `search/grid-perpetual-local/local_search.c`) explores
every grid with at least two rows and two columns perpetually (`twoColAlgo_solves`).

| obligation | theorem | status |
|---|---|---|
| `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (2 robots need ≥ 3 colours) | `not_lb_colours_chirality` | **NEGATION PROVED** |
| `optimal_colours_grid_fsync_perpetual_chirality` (three colours, tight) | `not_optimal_colours_chirality` | **NEGATION PROVED** (its second conjunct is the obligation above) |
| two robots with two colours meet the goal on every admitted grid | `two_colours_chirality` | proved (`Claim`) |

**The model's start policy.** The model designates one start per grid.  The table's runs were
also checked (not proved) from **every** placement of the local pattern "colour `0`, then colour
`1` on its east neighbour" (and of each of its four rotations), on every grid with sides
`2 … 24`, with no tower and no edge swap (`search/grid-perpetual-local/validate_local.py`): so in
simulation the algorithm also meets [Bramas2023Chirality]'s locally-defined initial
configurations (§2.7).  See `proof/grid-perpetual-chirality-theorem3-plan.md` and the report of
`search/grid-perpetual-local/`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (twoColAlgo twoColAlgo_solves)

/-- `twoColAlgo` explores every grid it admits. -/
theorem twoColAlgo_admitted (w : model_grid_fsync_perpetual_chirality.World)
    (hw : model_grid_fsync_perpetual_chirality.admits twoColAlgo w) :
    model_grid_fsync_perpetual_chirality.Solves twoColAlgo w :=
  twoColAlgo_solves w.1.1 w.1.2 hw.1 hw.2

/-- The `2 × 2` grid. -/
def w22 : PGridWorld := ⟨(2, 2), by norm_num, by norm_num⟩

/-- **Two robots with two colours explore every admitted grid** (FSYNC, `φ = 1`, chirality). -/
theorem two_colours_chirality :
    Claim model_grid_fsync_perpetual_chirality (Bound.exact 2) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨twoColAlgo, fun _ => rfl, fun _ => le_refl 2, trivial, trivial, ⟨⟨(2, 2), by norm_num, by norm_num⟩, by decide, by decide⟩, twoColAlgo_admitted⟩

/-- **[Bramas2023Chirality], Theorem 3, in the generated model: FALSE.**  Two robots with two
colours do explore every admitted grid perpetually (`twoColAlgo`), so the obligation "two robots
need at least three colours" fails; the class is inhabited (the `2 × 2` grid). -/
theorem not_lb_colours_chirality :
    ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1
      model_grid_fsync_perpetual_chirality model_grid_fsync_perpetual_chirality_assumptions := by
  intro h
  apply h
  exact ⟨twoColAlgo, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨w22, ⟨le_refl 2, le_refl 2⟩, trivial⟩, fun w hw _ => twoColAlgo_admitted w hw⟩

/-- **The survey's "three colours, tight" is false in the generated model**: its second conjunct
is the obligation refuted above. -/
theorem not_optimal_colours_chirality :
    ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_perpetual_chirality
      model_grid_fsync_perpetual_chirality model_grid_fsync_perpetual_chirality_assumptions :=
  fun h => not_lb_colours_chirality h.2

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute.not_lb_colours_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute.two_colours_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedGridPerpetualRefute.not_optimal_colours_chirality
