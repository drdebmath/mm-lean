module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedFsync
public import MobilityMatters.Assemble.Plane.InitialDiameter

@[expose] public section

/-!
# The rows of the variant `limited_fsync` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Degener2011Tight_limited_fsync_0` at the variant's model `model_limited_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Degener2011Tight_limited_fsync_0_at_model : Prop :=
  obligation_Degener2011Tight_limited_fsync_0 (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions)

theorem obligation_Degener2011Tight_limited_fsync_0_at_model_iff : obligation_Degener2011Tight_limited_fsync_0_at_model ↔
    obligation_Degener2011Tight_limited_fsync_0 (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions) :=
  Iff.rfl

/-- `obligation_Castenow2022Unifying_limited_fsync_1` at the variant's model `model_limited_fsync`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Castenow2022Unifying_limited_fsync_1_at_model : Prop :=
  obligation_Castenow2022Unifying_limited_fsync_1 (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions)
    (delta0 := fun w => ⌈MobilityMatters.Assemble.Plane.worldDelta0 w.1⌉₊)

theorem obligation_Castenow2022Unifying_limited_fsync_1_at_model_iff : obligation_Castenow2022Unifying_limited_fsync_1_at_model ↔
    obligation_Castenow2022Unifying_limited_fsync_1 (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions)
    (delta0 := fun w => ⌈MobilityMatters.Assemble.Plane.worldDelta0 w.1⌉₊) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited_fsync` at the variant's model `model_limited_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_fsync_at_model : Prop :=
  obligation_optimal_colours_limited_fsync (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions)

theorem obligation_optimal_colours_limited_fsync_at_model_iff : obligation_optimal_colours_limited_fsync_at_model ↔
    obligation_optimal_colours_limited_fsync (M := model_limited_fsync) (hassumptions := model_limited_fsync_assumptions) :=
  Iff.rfl

end Claims.gathering
