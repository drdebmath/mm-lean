module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Global
public import MobilityMatters.Survey.Dispersion.GlobalLinearTime
public import MobilityMatters.Survey.Dispersion.RingTimeLowerGlobal
public import MobilityMatters.Survey.Dispersion.RowLemmas

@[expose] public section

/-!
# The rows of the variant `global` of `dispersion` (hub tasks 420, 362)

Over the generated model `model_global` (`composeTCounted`, identifiers charged `⌈log₂ k⌉` bits).
Until 26 Nov 2026 the engine read `communication = global` as local (GA-global) and the rows
`global_1`, `global_0` and `optimal_time_global` were proved here CONDITIONAL on a synchronous
linear-time certificate, transported from `model_base` (`GlobalLinearTime.claimT_global_of_base`).
Hub task 362 gives `global` its own view, `model_global` is no longer `model_base` up to its
assumption list (`GlobalLinearTime.parts_global_ne_base`), and the transport and the three conditional
rows are withdrawn: they are **STATED ONLY** until re-proved over the global step (follow-up).

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2025Almost] Thm 8.1 p. 21, row `global_1` | — | STATED ONLY (hub task 362: the conditional reduction `obligation_Kshemkalyani2025Almost_global_1_of_syncLinearCert` was withdrawn with the transport) |
| [Kshemkalyani2022GlobalJ] Thm 1.1(a) p. 2, row `global_0` | — | STATED ONLY (as above) |
| survey optimality (time) | — | STATED ONLY (as above; the lower half `lb_global_0` is STATED ONLY too, `RingTimeLowerGlobal`) |
-/

namespace MobilityMatters.Survey.Dispersion.RowsGlobal

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RowLemmas

/-- The facts of an admitted instance of `model_global`: connected, `1 ≤ k ≤ n`. -/
theorem admitted_facts {alg : model_global.Algo} {w : model_global.World}
    (hw : model_global.admits alg w) :
    w.H.Connected ∧ 1 ≤ w.team ∧ w.team ≤ w.n := by
  have hw' : (partsOf axes_global familyGoal).instanceOk axes_global w :=
    (composeU_admits _ _ _ _ _ _).1 hw
  exact ⟨hw'.2.2.2.2.2.2.1 trivial, w.hteam, hw'.1.2⟩

end MobilityMatters.Survey.Dispersion.RowsGlobal
