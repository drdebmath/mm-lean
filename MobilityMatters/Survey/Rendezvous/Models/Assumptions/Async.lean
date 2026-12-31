module

public import MobilityMatters.Survey.Rendezvous.Models.Async
public import MobilityMatters.Formalization.Claims.Rendezvous.Async

@[expose] public section

/-!
# The checks of the model of the variant `async` of the family `rendezvous` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

theorem model_async_bounded_labels_assumptions :
    model_async_bounded_labels.assumptions = Claims.rendezvous.assumptions_async := by
  decide

theorem model_async_known_bound_assumptions :
    model_async_known_bound.assumptions = Claims.rendezvous.assumptions_async_known_bound := rfl

/-- The **assumptions** of the model of the variant "Asynchronous labelled
agents" of the family `rendezvous` are the ones the survey records for it. -/
theorem model_async_assumptions :
    model_async.assumptions = Claims.rendezvous.assumptions_async := by
  decide

end MobilityMatters.Survey.Rendezvous.Models
