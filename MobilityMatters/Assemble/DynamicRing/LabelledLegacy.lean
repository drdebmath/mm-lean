module

public import MobilityMatters.Assemble.DynamicRing.Labelled
public import MobilityMatters.Assemble.DynamicRing.Ring

@[expose] public section

/-!
# Comparison of `Assemble.DynamicRing.Labelled` with `Assemble.DynamicRing.assemble`

Split from `MobilityMatters/Assemble/DynamicRing/Labelled.lean` during hub task #384 coordinator
step 2b (3 Dec 2026), keeping the exact same namespace and theorem names, so that the generated
claims file `Formalization/Claims/DynamicExploration/Ring.lean` can import `Labelled.lean` without
an import cycle through `Assemble/DynamicRing/Ring.lean`.
-/

namespace MobilityMatters.Assemble.DynamicRing.Labelled

open MobilityMatters.Assemble.DynamicRing

/-- **The legacy reading of the general engine is the existing model** `assemble State`. -/
theorem legacyModel_eq (State : Type) : legacyModel State = assemble State := by
  unfold legacyModel
  rw [legacyGoal_eq, legacyTime_eq, legacyBounded_eq]
  rfl

/-- The generic model leaves the framework bound at zero, even with legacy movement switches.
The old model exposes the positive ring-size bound in that field. -/
theorem lmodel_legacy_ne_assemble (State Msg : Type) :
    lmodel Reading.legacy State Msg ≠ assemble State := by
  intro heq
  have hall : ∀ w : (lmodel Reading.legacy State Msg).World,
      (lmodel Reading.legacy State Msg).knownBound w = 0 := fun _ => rfl
  rw [heq] at hall
  let w := (triWorld Reading.legacy id (fun _ => false)).base
  have h := hall w
  change 3 = 0 at h
  contradiction

#print axioms legacyModel_eq
#print axioms lmodel_legacy_ne_assemble

end MobilityMatters.Assemble.DynamicRing.Labelled
