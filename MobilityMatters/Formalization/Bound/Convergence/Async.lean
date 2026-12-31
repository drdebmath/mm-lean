module

public import MobilityMatters.Survey.Convergence.Models.Assumptions.Async

@[expose] public section

/-!
# The rows of the variant `async` of the family `convergence`, bound to its model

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
open MobilityMatters.Survey.Convergence.Models

/-- `obligation_Cohen2005Gravitational_async_0` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cohen2005Gravitational_async_0_at_model : Prop :=
  obligation_Cohen2005Gravitational_async_0 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Cohen2005Gravitational_async_0_at_model_iff : obligation_Cohen2005Gravitational_async_0_at_model ↔
    obligation_Cohen2005Gravitational_async_0 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_async` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_at_model : Prop :=
  obligation_optimal_colours_async (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_optimal_colours_async_at_model_iff : obligation_optimal_colours_async_at_model ↔
    obligation_optimal_colours_async (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

end Claims.convergence
