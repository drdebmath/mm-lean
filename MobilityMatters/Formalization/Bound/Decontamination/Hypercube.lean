module

public import MobilityMatters.Survey.Decontamination.HypercubeModel

@[expose] public section

/-!
# The rows of the variant `hypercube` of the family `decontamination`, bound to its model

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
open MobilityMatters.Survey.Decontamination.Models

/-- `obligation_Flocchini2008Hypercubes_hypercube_0` at the variant's model `model_hypercube`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2008Hypercubes_hypercube_0_at_model : Prop :=
  obligation_Flocchini2008Hypercubes_hypercube_0 (M := model_hypercube) (hassumptions := model_hypercube_assumptions)

theorem obligation_Flocchini2008Hypercubes_hypercube_0_at_model_iff : obligation_Flocchini2008Hypercubes_hypercube_0_at_model ↔
    obligation_Flocchini2008Hypercubes_hypercube_0 (M := model_hypercube) (hassumptions := model_hypercube_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Flocchini2008Hypercubes_hypercube_0` at the variant's model `model_hypercube`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model : Prop :=
  obligation_lb_Flocchini2008Hypercubes_hypercube_0 (M := model_hypercube) (hassumptions := model_hypercube_assumptions)
    (programs := fun _ => True)

theorem obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model_iff : obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model ↔
    obligation_lb_Flocchini2008Hypercubes_hypercube_0 (M := model_hypercube) (hassumptions := model_hypercube_assumptions)
    (programs := fun _ => True) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model` has a solver in `model_hypercube` (one program that solves every instance whose team is at least the bound up to a constant; no program solves every admitted instance, since small teams fail). -/
def obligation_lb_Flocchini2008Hypercubes_hypercube_0_at_model_programs_met : Prop :=
  ∃ (A : ℕ) (alg : model_hypercube.Algo), ∀ w : model_hypercube.World,
    A * (model_hypercube.size w / Nat.sqrt (Nat.log2 (model_hypercube.size w))) + A ≤
      model_hypercube.teamAt alg w → model_hypercube.Solves alg w

end Claims.decontamination
