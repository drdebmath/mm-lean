module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.AsyncWeak

@[expose] public section

/-!
# The rows of the variant `async_weak` of the family `gathering`, bound to its model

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

/-- `obligation_Cieliebak2012Gathering_async_weak_0` at the variant's model `model_async_weak`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cieliebak2012Gathering_async_weak_0_at_model : Prop :=
  obligation_Cieliebak2012Gathering_async_weak_0 (M := model_async_weak) (hassumptions := model_async_weak_assumptions)

theorem obligation_Cieliebak2012Gathering_async_weak_0_at_model_iff : obligation_Cieliebak2012Gathering_async_weak_0_at_model ↔
    obligation_Cieliebak2012Gathering_async_weak_0 (M := model_async_weak) (hassumptions := model_async_weak_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_async_weak` at the variant's model `model_async_weak`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_weak_at_model : Prop :=
  obligation_optimal_colours_async_weak (M := model_async_weak) (hassumptions := model_async_weak_assumptions)

theorem obligation_optimal_colours_async_weak_at_model_iff : obligation_optimal_colours_async_weak_at_model ↔
    obligation_optimal_colours_async_weak (M := model_async_weak) (hassumptions := model_async_weak_assumptions) :=
  Iff.rfl

end Claims.gathering
