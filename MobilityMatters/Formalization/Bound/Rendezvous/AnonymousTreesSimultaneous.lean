module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.AnonymousTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.CoverageModels

@[expose] public section

/-!
# The rows of the variant `anonymous_trees_simultaneous` of the family `rendezvous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.rendezvous

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-- `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0` at the reviewed model `model_anonymous_trees_simultaneous_feasible`: a proof counts for the row only with this statement (`accept.py`).  Read on the starts that are not perfectly symmetrizable ([Fraigniaud2013Delays] Definition 1.2, Fact 1.1).  The memory bound is NOT STATED. -/
def obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_at_model : Prop :=
  obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0 (M := model_anonymous_trees_simultaneous_feasible) (hassumptions := model_anonymous_trees_simultaneous_feasible_assumptions)

theorem obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_at_model_iff : obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_at_model ↔
    obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0 (M := model_anonymous_trees_simultaneous_feasible) (hassumptions := model_anonymous_trees_simultaneous_feasible_assumptions) :=
  Iff.rfl

end Claims.rendezvous
