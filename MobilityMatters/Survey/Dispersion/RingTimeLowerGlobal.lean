module

public import MobilityMatters.Survey.Dispersion.RingTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Global
public import MobilityMatters.Survey.Dispersion.RingTimeLowerGlobalRun

@[expose] public section

/-!
# Dispersion needs `Ω(k)` rounds, with global communication too

The locality argument of `RingTimeLower.time_lower` (an agent moves at most one edge per
round, so after `t` synchronous rounds at most `2t + 1` nodes of a ring are occupied by `k`
agents that started on one node) does not depend on what the agents communicate.  It
applies as it is to the generated models of the variants `global` ([Kshemkalyani2022GlobalJ])
and `dynamic_global` ([Kshemkalyani2020Dynamic]): both are synchronous and fault-free, without
node memory.

Fidelity (before 11 Nov 2026): the engine assembled the communication values `none` and `local` only, and the
dynamics `static` only (`Assemble/GraphAgents.lean`, "The axes that are not assembled yet"),
so these models read `global` communication and the `1-interval` dynamics as recorded but
not yet restricting.  The bound proved here is the one the papers state, and its argument
uses neither.

Since 6 Nov 2026 the generated models have the team in the instance (`UniformTime`): the
obligations are `NeedsOmegaTimeT`, lifted from the uniform constant of
`RingTimeLower.time_lower_uniform`; their non-vacuity (a uniform dispersion program) is pending.

Since hub task 362 (GA-global) `model_global` reads global communication with the global view: its
admitted runs follow the global step, not the co-located run `time_lower_uniform` reads.  The row
is re-proved over the global synchronous run (`GlobalSync.canonG`, hub task 1526) from
`RingTimeLowerGlobalRun.time_uniformTimeLower_global` (subtask of hub task 1526).

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2022GlobalJ] Thm 2.1 (`Ω(k)`), generated model of `global` | `obligation_lb_Kshemkalyani2022GlobalJ_global_0_generated` | PROVED over the global run (generated lower bound; non-vacuity witness pending, #362 F2) |
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLowerGlobal

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models MobilityMatters.Survey.Dispersion.RingTimeLower

/-- **Kshemkalyani–Kaur–Sharma (global communication): dispersion needs `Ω(k)` rounds, in the
generated model of `global`**, over the global synchronous run (hub task 1526: the proof of
26 Nov 2026 and before read the co-located run and was withdrawn by #362; the locality argument is
re-run over the global run in `RingTimeLowerGlobalRun.time_uniformTimeLower_global`).  The row's
non-vacuity witness (a dispersion solver on the global view, #362 F2) is not available, so the row
is booked only as this generated lower bound. -/
theorem obligation_lb_Kshemkalyani2022GlobalJ_global_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2022GlobalJ_global_0 model_global
      model_global_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_global_eq (fun k => k) UniformTime.grow_id
    RingTimeLowerGlobalRun.time_uniformTimeLower_global

/- Row `lb_Kshemkalyani2020Dynamic_dynamic_global_0`: since 11 Nov 2026 `model_dynamic_global` is
the capability model (`assembleCap`: global communication, 1-hop visibility, present-edge
sensing), and the row is proved there by the same locality argument:
`DynGlobalRows.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous`. -/


end MobilityMatters.Survey.Dispersion.RingTimeLowerGlobal
