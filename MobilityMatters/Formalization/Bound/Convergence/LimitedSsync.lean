module

public import MobilityMatters.Survey.Convergence.LimitedSsyncModel

@[expose] public section

/-!
# The rows of the variant `limited_ssync` of the family `convergence`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.convergence

open MobilityMatters.Formalization
open MobilityMatters.Survey.Convergence.LimitedSsyncModel

/-- `obligation_Ando1999Convergence_limited_ssync_0` at the variant's model `model_limited_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Ando1999Convergence_limited_ssync_0_at_model : Prop :=
  obligation_Ando1999Convergence_limited_ssync_0 (M := model_limited_ssync) (hassumptions := model_limited_ssync_assumptions)

theorem obligation_Ando1999Convergence_limited_ssync_0_at_model_iff : obligation_Ando1999Convergence_limited_ssync_0_at_model ↔
    obligation_Ando1999Convergence_limited_ssync_0 (M := model_limited_ssync) (hassumptions := model_limited_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited_ssync` at the variant's model `model_limited_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_ssync_at_model : Prop :=
  obligation_optimal_colours_limited_ssync (M := model_limited_ssync) (hassumptions := model_limited_ssync_assumptions)

theorem obligation_optimal_colours_limited_ssync_at_model_iff : obligation_optimal_colours_limited_ssync_at_model ↔
    obligation_optimal_colours_limited_ssync (M := model_limited_ssync) (hassumptions := model_limited_ssync_assumptions) :=
  Iff.rfl

end Claims.convergence
