module

public import MobilityMatters.Assemble.LuminousTorusPhi1
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetual

@[expose] public section

/-!
# The models of `LuminousTorusPhi1` for the variant `TorusFsyncPerpetual`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousTorusPhi1.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousTorusPhi1.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousTorusPhi1

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot Pos shift TCell TBot
  TConfig countT contentT occT wcell TMove cellsLt TorusWorld)

/-- **The model of `torus-fsync-perpetual`** (`φ = 1`, no chirality: the eight frames). -/
def assemble : Model :=
  paperTorusModel Claims.exploration_luminous.assumptions_torus_fsync_perpetual allFrames

theorem assemble_assumptions :
    assemble.assumptions = Claims.exploration_luminous.assumptions_torus_fsync_perpetual :=
  rfl

end MobilityMatters.Assemble.LuminousTorusPhi1
