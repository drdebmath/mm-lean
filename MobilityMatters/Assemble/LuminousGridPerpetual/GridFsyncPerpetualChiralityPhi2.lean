module

public import MobilityMatters.Assemble.LuminousGridPerpetual
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The models of `LuminousGridPerpetual` for the variant `GridFsyncPerpetualChiralityPhi2`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousGridPerpetual.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousGridPerpetual.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousGridPerpetual

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot syms nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid
  (GCell GView GBot GConfig countG contentG nbhdG GridAlgo StartOnGrid permG leastOfG)
open MobilityMatters.Assemble.LuminousGridVariants
  (rots rots_sub canonR canonFrameR canonFrameR_spec viewR stepC runC AdmissibleC moveG vec offs
    hat hat_vec hat_offs vec_mem cellAt nbhd2G nbhd2G_vec)

/-- **The model of `grid-fsync-perpetual-chirality-phi2`.** -/
def assemblePerpChiralityPhi2 : Model where
  assumptions := Claims.exploration_luminous.assumptions_grid_fsync_perpetual_chirality_phi2
  World := PGridWorld
  Algo := GridAlgoR2
  goal alg w := PerpR2 alg w.1.1 w.1.2
  Solves alg w := PerpR2 alg w.1.1 w.1.2
  team _ := 0
  size w := w.1.1 * w.1.2
  edges w := w.1.1 * (w.1.2 - 1) + w.1.2 * (w.1.1 - 1)
  degree _ := 4
  agents alg := alg.robots
  colours alg := alg.colours
  bits _ _ := 0
  time _ _ := 0
  admits alg w := alg.robots ≤ w.1.1 ∧ alg.robots ≤ w.1.2

theorem assemblePerpChiralityPhi2_assumptions :
    assemblePerpChiralityPhi2.assumptions =
      Claims.exploration_luminous.assumptions_grid_fsync_perpetual_chirality_phi2 := rfl

end MobilityMatters.Assemble.LuminousGridPerpetual
