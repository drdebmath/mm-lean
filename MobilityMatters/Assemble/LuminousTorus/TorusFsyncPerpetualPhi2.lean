module

public import MobilityMatters.Assemble.LuminousTorus
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualPhi2

@[expose] public section

/-!
# The models of `LuminousTorus` for the variant `TorusFsyncPerpetualPhi2`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousTorus.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousTorus.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousTorus

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization

/-- **The model of `torus-fsync-perpetual-phi2`** (no chirality: the eight frames). -/
def assemble : Model :=
  paperTorusModel Claims.exploration_luminous.assumptions_torus_fsync_perpetual_phi2 allFrames

theorem assemble_assumptions :
    assemble.assumptions = Claims.exploration_luminous.assumptions_torus_fsync_perpetual_phi2 :=
  rfl

end MobilityMatters.Assemble.LuminousTorus
