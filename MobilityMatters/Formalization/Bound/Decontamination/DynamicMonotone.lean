module

public import MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

@[expose] public section

/-!
# The rows of the variant `dynamic_monotone` of the family `decontamination`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.decontamination

open MobilityMatters.Formalization
open MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

/-- `obligation_lb_Bar2026Monotone_dynamic_monotone_0` at the variant's model `model_dynamic_monotone`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bar2026Monotone_dynamic_monotone_0_at_model : Prop :=
  obligation_lb_Bar2026Monotone_dynamic_monotone_0 (M := model_dynamic_monotone) (hassumptions := model_dynamic_monotone_assumptions)
    (Site := MobilityMatters.Survey.Decontamination.DynamicMonotoneMany.Site)
    (on := fun _ S k w => ∃ (hk : 1 ≤ k) (lab : Fin k → ℕ), w.inst = S.inst k hk lab)
    (reappears := MobilityMatters.Survey.Decontamination.DynamicMonotoneModel.FTEA)

theorem obligation_lb_Bar2026Monotone_dynamic_monotone_0_at_model_iff : obligation_lb_Bar2026Monotone_dynamic_monotone_0_at_model ↔
    obligation_lb_Bar2026Monotone_dynamic_monotone_0 (M := model_dynamic_monotone) (hassumptions := model_dynamic_monotone_assumptions)
    (Site := MobilityMatters.Survey.Decontamination.DynamicMonotoneMany.Site)
    (on := fun _ S k w => ∃ (hk : 1 ≤ k) (lab : Fin k → ℕ), w.inst = S.inst k hk lab)
    (reappears := MobilityMatters.Survey.Decontamination.DynamicMonotoneModel.FTEA) :=
  Iff.rfl

/-- `obligation_lb_Bar2026Monotone_dynamic_monotone_1` at the variant's model `model_dynamic_monotone`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bar2026Monotone_dynamic_monotone_1_at_model : Prop :=
  obligation_lb_Bar2026Monotone_dynamic_monotone_1 (M := model_dynamic_monotone) (hassumptions := model_dynamic_monotone_assumptions)

theorem obligation_lb_Bar2026Monotone_dynamic_monotone_1_at_model_iff : obligation_lb_Bar2026Monotone_dynamic_monotone_1_at_model ↔
    obligation_lb_Bar2026Monotone_dynamic_monotone_1 (M := model_dynamic_monotone) (hassumptions := model_dynamic_monotone_assumptions) :=
  Iff.rfl

end Claims.decontamination
