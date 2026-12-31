module

public import MobilityMatters.Formalization.Bound.CollisionFreeExploration.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Proofs

@[expose] public section

/-!
# Non-vacuity witnesses of two held `collision-free-exploration` rows (repair 3; hub task 971)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member in the variant's model: the generated
statement `Claims.collision_free_exploration.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/CollisionFreeExploration/TwoPresence.lean`). Since Lean
64e4ee14 the statement asks for an instance the model admits for some program
(`∃ alg w, model_two_presence.admits alg w ∧ class w`). For both rows the class is the
simultaneous starts (`∀ i, w.1.wake i = 0`) of `model_two_presence`.

The witness is `Proofs.tpEasy`: the path of three nodes with one agent on an end and the other on
the middle node, both woken in round `0`; it is well formed for `axes_two_presence`
(`Proofs.p3Inst_wf`). The program is the admissible algorithm of `Proofs.twoPresence_solvable`
(`degRule`, which even solves this instance); `model_two_presence` admits every well-formed
instance for every admissible program (`admits` is `True` in `Assemble.CollisionFree.assemble`).

| Row (`Claims.collision_free_exploration.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_lb_Das2025Collisionfree_two_presence_0_at_model_inhabited` | same | PROVED |
| `obligation_optimal_time_two_presence_at_model_inhabited` | same | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.BoundWitnesses

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Proofs

/-- The simultaneous start on the path of three nodes, as a world of `model_two_presence`. -/
noncomputable def tpEasyWorld : model_two_presence.World :=
  ⟨tpEasy, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩

/-- Both agents of `tpEasyWorld` are woken in round `0`: `fin_cases` on the two agents, each wake time is `0` by `rfl`. This is the simultaneous-start side condition used by `simultaneous_admitted`. -/
theorem tpEasyWorld_wake0 : ∀ i, tpEasyWorld.1.wake i = 0 := by
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

/-- An admissible program admits the simultaneous start `tpEasyWorld`. -/
theorem simultaneous_admitted :
    ∃ alg : model_two_presence.Algo, ∃ w : model_two_presence.World,
      model_two_presence.admits alg w ∧ ∀ i, w.1.wake i = 0 := by
  obtain ⟨alg, -, -⟩ := twoPresence_solvable
  exact ⟨alg, tpEasyWorld, trivial, tpEasyWorld_wake0⟩

/-- Non-vacuity of the generated row `Claims.collision_free_exploration.obligation_lb_Das2025Collisionfree_two_presence_0_at_model_inhabited`: `model_two_presence` has an instance with simultaneous starts that some program admits. Proved by `simultaneous_admitted`. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_0_at_model_inhabited :
    Claims.collision_free_exploration.obligation_lb_Das2025Collisionfree_two_presence_0_at_model_inhabited :=
  simultaneous_admitted

/-- Non-vacuity of the generated row `Claims.collision_free_exploration.obligation_optimal_time_two_presence_at_model_inhabited`: `model_two_presence` has an instance with simultaneous starts that some program admits. Proved by `simultaneous_admitted`. -/
theorem obligation_optimal_time_two_presence_at_model_inhabited :
    Claims.collision_free_exploration.obligation_optimal_time_two_presence_at_model_inhabited :=
  simultaneous_admitted

end MobilityMatters.Survey.CollisionFreeExploration.BoundWitnesses
