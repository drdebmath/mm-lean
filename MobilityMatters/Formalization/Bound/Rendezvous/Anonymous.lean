module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Anonymous
public import MobilityMatters.Survey.Rendezvous.FeasibleStarts

@[expose] public section

/-!
# The rows of the variant `anonymous` of the family `rendezvous`, bound to its model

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

/-- `obligation_Czyzowicz2012Forget_anonymous_0` at the reviewed model `model_anonymous_nonsym`: a proof counts for the row only with this statement (`accept.py`).  Read on the nonsymmetric starts ([Czyzowicz2012Forget] p.3, Lemma 1) and every delay; a two-agent row (`SymmetricStarts` is about agents 0 and 1). -/
def obligation_Czyzowicz2012Forget_anonymous_0_at_model : Prop :=
  obligation_Czyzowicz2012Forget_anonymous_0 (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions)

theorem obligation_Czyzowicz2012Forget_anonymous_0_at_model_iff : obligation_Czyzowicz2012Forget_anonymous_0_at_model ↔
    obligation_Czyzowicz2012Forget_anonymous_0 (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions) :=
  Iff.rfl

/-- `obligation_Pelc2019Time_anonymous_1` at the reviewed model `model_anonymous_feasible`: a proof counts for the row only with this statement (`accept.py`).  Read on the runs whose delay between the agents is feasible ([Pelc2019Time] Corollary 3.1: nonsymmetric starts, or delay at least Shrink).  The time bound (n+tau)^{O(n+tau)} is NOT STATED. -/
def obligation_Pelc2019Time_anonymous_1_at_model : Prop :=
  obligation_Pelc2019Time_anonymous_1 (M := model_anonymous_feasible) (hassumptions := model_anonymous_feasible_assumptions)

theorem obligation_Pelc2019Time_anonymous_1_at_model_iff : obligation_Pelc2019Time_anonymous_1_at_model ↔
    obligation_Pelc2019Time_anonymous_1 (M := model_anonymous_feasible) (hassumptions := model_anonymous_feasible_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2012Forget_anonymous_0` at the reviewed model `model_anonymous_nonsym`: a proof counts for the row only with this statement (`accept.py`).  Read on the nonsymmetric starts ([Czyzowicz2012Forget] p.3, Lemma 1) and every delay; a two-agent row (`SymmetricStarts` is about agents 0 and 1).  The source's 'even with simultaneous start' is NOT FORMALISED (ruling Q2). -/
def obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model : Prop :=
  obligation_lb_Czyzowicz2012Forget_anonymous_0 (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions)

theorem obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model_iff : obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model ↔
    obligation_lb_Czyzowicz2012Forget_anonymous_0 (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_anonymous` at the reviewed model `model_anonymous_nonsym`: a proof counts for the row only with this statement (`accept.py`).  Read on the nonsymmetric starts ([Czyzowicz2012Forget] p.3, Lemma 1) and every delay; a two-agent row (`SymmetricStarts` is about agents 0 and 1). -/
def obligation_optimal_memory_anonymous_at_model : Prop :=
  obligation_optimal_memory_anonymous (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions)

theorem obligation_optimal_memory_anonymous_at_model_iff : obligation_optimal_memory_anonymous_at_model ↔
    obligation_optimal_memory_anonymous (M := model_anonymous_nonsym) (hassumptions := model_anonymous_nonsym_assumptions) :=
  Iff.rfl

end Claims.rendezvous
