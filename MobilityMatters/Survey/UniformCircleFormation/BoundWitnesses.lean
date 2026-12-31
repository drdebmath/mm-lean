module

public import MobilityMatters.Formalization.Bound.UniformCircleFormation.Async
public import MobilityMatters.Survey.UniformCircleFormation.ColocatedRow

@[expose] public section

/-!
# Non-vacuity witness of a held `uniform-circle-formation` row (repair 3; hub task 971)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member in the variant's model: the generated
statement `Claims.uniform_circle_formation.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/UniformCircleFormation/Async.lean`). Since Lean 64e4ee14
the statement asks for an instance the model admits for some program
(`∃ alg w, model_async_anyStart.admits alg w ∧ class w`). For the row below the class is
`colocatedStart` (two robots start on one point) of the reviewed start sibling
`model_async_anyStart`.

The witness is the one of `ColocatedRow.colocated_inhabited`: the idle program
`ColocatedRow.idleUniform` on `ColocatedRow.colocatedWorld 3`, three robots on one point
(`ColocatedRow.colocatedWorld_mem`), admitted by `composeT_admits`.

| Row (`Claims.uniform_circle_formation.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_lb_Flocchini2017Uniform_async_0_at_model_inhabited` | same | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.BoundWitnesses

theorem obligation_lb_Flocchini2017Uniform_async_0_at_model_inhabited :
    Claims.uniform_circle_formation.obligation_lb_Flocchini2017Uniform_async_0_at_model_inhabited := by
  obtain ⟨u, _, w, hcov, hw⟩ := ColocatedRow.colocated_inhabited
  exact ⟨u, w, hcov.1, hw⟩

end MobilityMatters.Survey.UniformCircleFormation.BoundWitnesses
