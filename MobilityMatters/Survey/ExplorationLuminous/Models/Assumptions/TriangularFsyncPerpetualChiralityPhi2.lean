module

public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetualChiralityPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TriangularFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The checks of the model of the variant `triangular_fsync_perpetual_chirality_phi2` of the family `exploration-luminous` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **assumptions** of the model of the variant "Triangular grids, FSYNC,
perpetual, chirality, $\\varphi = 2$" of the family `exploration-luminous` are
the ones the survey records for it. -/
theorem model_triangular_fsync_perpetual_chirality_phi2_assumptions :
    model_triangular_fsync_perpetual_chirality_phi2.assumptions = Claims.exploration_luminous.assumptions_triangular_fsync_perpetual_chirality_phi2 := by
  decide

end MobilityMatters.Survey.ExplorationLuminous.Models
