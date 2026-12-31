module

public import MobilityMatters.Formalization.Bound.Gathering.Crash
public import MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible

@[expose] public section

/-!
# Non-vacuity witness of a held `gathering` row (repair 3; hub task 971)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member in the variant's model: the generated
statement `Claims.gathering.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/Gathering/Crash.lean`). Since Lean 64e4ee14 the statement
asks for an instance the model admits for some program
(`∃ alg w, model_crash.admits alg w ∧ class w`). For the row below the class is the non-legal
starts of [Pattanayak2019Crash] (at least two start points holding at least two robots each) in
`model_crash`.

The witness is the one of `CrashMultiplicityImpossible.obligation_lb_Pattanayak2019Crash_crash_0_inhabited`:
the idle program `idleUniform` on `world4`, four robots, two at `(0, 0)` and two at `(1, 0)`
(`nonLegalStart_world4`), admitted by `composeT_admits`.

| Row (`Claims.gathering.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_lb_Pattanayak2019Crash_crash_0_at_model_inhabited` | same | PROVED |

Closure: the generated statement file alone has an import closure of 62 counted files (it imports
`Survey/Gathering/FaultContracts.lean`); this file adds one (63, allowlisted).
-/

namespace MobilityMatters.Survey.Gathering.BoundWitnesses

open MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible

theorem obligation_lb_Pattanayak2019Crash_crash_0_at_model_inhabited :
    Claims.gathering.obligation_lb_Pattanayak2019Crash_crash_0_at_model_inhabited := by
  obtain ⟨u, _, w, hcov, hw⟩ := obligation_lb_Pattanayak2019Crash_crash_0_inhabited
  refine ⟨u, w, hcov.1, ?_⟩
  unfold nonLegalStart at hw
  beta_reduce
  exact hw

end MobilityMatters.Survey.Gathering.BoundWitnesses
