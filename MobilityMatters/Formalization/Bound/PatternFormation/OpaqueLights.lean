module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLights
public import MobilityMatters.Assemble.Plane.Symmetry

@[expose] public section

/-!
# The rows of the variant `opaque_lights` of the family `pattern-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternFormation.Models

/-- `obligation_Bose2021Opaque_opaque_lights_0` at the variant's model `model_opaque_lights`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bose2021Opaque_opaque_lights_0_at_model : Prop :=
  obligation_Bose2021Opaque_opaque_lights_0 (M := model_opaque_lights) (hassumptions := model_opaque_lights_assumptions)
    (instances := fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2)

theorem obligation_Bose2021Opaque_opaque_lights_0_at_model_iff : obligation_Bose2021Opaque_opaque_lights_0_at_model ↔
    obligation_Bose2021Opaque_opaque_lights_0 (M := model_opaque_lights) (hassumptions := model_opaque_lights_assumptions)
    (instances := fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2) :=
  Iff.rfl

/-- The class of instances of `obligation_Bose2021Opaque_opaque_lights_0_at_model` has a member that `model_opaque_lights` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Bose2021Opaque_opaque_lights_0_at_model_inhabited : Prop :=
  ∃ alg : model_opaque_lights.Algo, ∃ w : model_opaque_lights.World, model_opaque_lights.admits alg w ∧ (fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2) w

end Claims.pattern_formation
