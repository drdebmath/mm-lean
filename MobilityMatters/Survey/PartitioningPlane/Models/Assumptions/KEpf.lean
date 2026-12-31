module

public import MobilityMatters.Survey.PartitioningPlane.Models.KEpf
public import MobilityMatters.Formalization.Claims.PartitioningPlane.KEpf

@[expose] public section

/-!
# The checks of the model of the variant `k_epf` of the family `partitioning-plane` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.PartitioningPlane.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **assumptions** of the model of the variant "Exactly $n/k$ robots at
each fixed point" of the family `partitioning-plane` are the ones the survey
records for it. -/
theorem model_k_epf_assumptions :
    model_k_epf.assumptions = Claims.partitioning_plane.assumptions_k_epf := by
  decide

end MobilityMatters.Survey.PartitioningPlane.Models
