module

public import MobilityMatters.Formalization.Bound.KGrouping.NoCompass
public import MobilityMatters.Survey.KGrouping.NoCompassRows

@[expose] public section

/-!
# Non-vacuity witnesses of two held `k-grouping` rows (repair 3; hub task 971)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member in the variant's model: the generated
statement `Claims.k_grouping.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/KGrouping/NoCompass.lean`). Since Lean 64e4ee14 the
statement asks for an instance the model admits for some program
(`∃ alg w, model_no_compass.admits alg w ∧ class w`, which is
`QuestionOn.Inhabited model_no_compass class`). For both rows the class is
`NoCompassRows.instances` of `model_no_compass`.

The witness is `NoCompassRows.instances_inhabited`: the idle program `idleU` on four robots on the
square with two groups, admitted by `composeT_admits`.

| Row (`Claims.k_grouping.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_lb_Efrima2009Partition_no_compass_0_at_model_inhabited` | same | PROVED |
| `obligation_optimal_time_no_compass_at_model_inhabited` | same | PROVED |
-/

namespace MobilityMatters.Survey.KGrouping.BoundWitnesses

/-- The class `NoCompassRows.instances` (injective start, `1 < k < n`, `k ∣ n`) has a member that
`model_no_compass` admits for some program, written out as the existential of
`QuestionOn.Inhabited`; the witness is `NoCompassRows.instances_inhabited` (the idle program on
four robots on the square, two groups). Both row witnesses below are this term. -/
theorem instances_nonempty :
    ∃ alg : Models.model_no_compass.Algo, ∃ w : Models.model_no_compass.World,
      Models.model_no_compass.admits alg w ∧ NoCompassRows.instances w :=
  NoCompassRows.instances_inhabited

/-- The non-vacuity obligation of the lower-bound row ([Efrima2009Partition] Prop. 3.3) over
`model_no_compass`: its class `NoCompassRows.instances` has an admitted member, by
`instances_nonempty`. -/
theorem obligation_lb_Efrima2009Partition_no_compass_0_at_model_inhabited :
    Claims.k_grouping.obligation_lb_Efrima2009Partition_no_compass_0_at_model_inhabited :=
  instances_nonempty

/-- The non-vacuity obligation of the optimality row "impossible" over `model_no_compass`: the
same class `NoCompassRows.instances` has an admitted member, by `instances_nonempty`. -/
theorem obligation_optimal_time_no_compass_at_model_inhabited :
    Claims.k_grouping.obligation_optimal_time_no_compass_at_model_inhabited :=
  instances_nonempty

end MobilityMatters.Survey.KGrouping.BoundWitnesses
