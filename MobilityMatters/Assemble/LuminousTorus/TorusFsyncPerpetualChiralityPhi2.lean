module

public import MobilityMatters.Assemble.LuminousTorus
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The models of `LuminousTorus` for the variant `TorusFsyncPerpetualChiralityPhi2`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousTorus.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousTorus.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousTorus

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization

/-- **The model of `torus-fsync-perpetual-chirality-phi2`** (chirality: the four rotations). -/
def assembleChirality : Model :=
  paperTorusModel Claims.exploration_luminous.assumptions_torus_fsync_perpetual_chirality_phi2
    rotFrames

theorem assembleChirality_assumptions :
    assembleChirality.assumptions =
      Claims.exploration_luminous.assumptions_torus_fsync_perpetual_chirality_phi2 := rfl

end MobilityMatters.Assemble.LuminousTorus
