module

public import MobilityMatters.Survey.TreasureHunt.Models.Dynamic
public import MobilityMatters.Assemble.GraphAgents.DynamicTreasure

@[expose] public section

/-!
# Sanity facts of the treasure-hunt / `dynamic` model (hub task 1177)

`model_dynamic` is `composeUDynGoal … (dynamicsReading .oneInterval) parts_dynamic
DynGoal.treasureHuntAny` since the coordinator 2b of hub task 1177. The builder-level facts
`treasureHuntAny_met`/`treasureHuntAny_not_all` (`Assemble/GraphAgents/DynamicTreasure.lean`) take
the admission as a hypothesis; here it is discharged for the generated parts: on the ring `C_3`
with one agent at node 0, the idle program finds a treasure at node 0 and does not find one at
node 1. Written by the #1177 contributor (staged), to be added at the coordinator 2b.
-/

namespace MobilityMatters.Survey.TreasureHunt.DynamicSanity

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.TreasureHunt.Models

theorem ringTreasureAdmitted (t : Fin 3) :
    parts_dynamic.instanceOk axes_dynamic (ringTreasure t) :=
  ⟨(ringTreasure t).hteam, trivial, fun _ => Nat.one_pos, ⟨le_rfl, le_rfl, fun _ => rfl⟩,
    trivial, ringTreasure_connected t, fun _ => ringTreasure_connected t, fun _ _ _ h => h.symm,
    (ringTreasure t).hteam, ComposeFacts.finite_ok _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

theorem model_dynamic_met :
    ∃ u : model_dynamic.Algo, ∃ w : model_dynamic.World,
      model_dynamic.admits u w ∧ model_dynamic.Solves u w :=
  treasureHuntAny_met axes_dynamic familyGoal parts_dynamic (ringTreasureAdmitted 0)

theorem model_dynamic_not_all :
    ∃ u : model_dynamic.Algo, ∃ w : model_dynamic.World,
      model_dynamic.admits u w ∧ ¬ model_dynamic.Solves u w :=
  treasureHuntAny_not_all axes_dynamic familyGoal parts_dynamic rfl (ringTreasureAdmitted 1)

#print axioms model_dynamic_met
#print axioms model_dynamic_not_all

end MobilityMatters.Survey.TreasureHunt.DynamicSanity
