module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Global
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.LinearTimeCore

@[expose] public section

/-!
# `model_global` is no longer `model_base` (hub task 362, GA-global; earlier hub tasks 420, 502)

Until 26 Nov 2026 the engine read `communication = global` as local (engine finding GA-global, hub
task 208), `model_global` equalled `model_base` up to its assumption list, and this file transferred
every `ClaimT` of `model_base` to `model_global` (`claimT_global_of_base`), which gave the
conditional reduction of row `global_1` ([Kshemkalyani2025Almost] Thm 8.1 p. 21) to a synchronous
linear-time certificate.  Hub task 362 gives `global` its own view (`Communication.Global.meaning.glob
= true`: the runs follow the step in which every agent reads every other agent's memory,
[Kshemkalyani2022GlobalJ] §2 p.4), so the parts differ (`parts_global_ne_base`) and the transfer is
withdrawn: a local program does not in general run the same way under the global view.  The rows
`global_0`, `global_1` and `optimal_time_global` are STATED ONLY (their conditional reductions are
withdrawn with the transfer; re-proving them over the global step is a follow-up).

What stays: the claim of the base parts read at the global axes (`claimT_composed_global_of_base`,
the readings use the axes only through `crashes` and `labelSpace`), and the facts that the global
model has its own view and admits runs (`global_idle_execOk`: the idle run, a silent program, follows
the global step).
-/

namespace MobilityMatters.Survey.Dispersion.GlobalLinearTime

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- The communication of `global` reads the global view, the one of `local` the co-located view. -/
theorem comm_meaning_glob :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning.glob = true ∧
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning.glob =
        false :=
  ⟨rfl, rfl⟩

/-- **The parts of `global` are not the parts of `base`** (hub task 362): they differ in the view. -/
theorem parts_global_ne_base : parts_global ≠ parts_base := by
  intro h
  have h1 := congrArg (fun X : Parts => X.communication.glob) h
  exact absurd h1 (by decide)

/-- **The global model admits runs** (hub task 362, non-vacuity of the global step): on every
instance the idle run (the idle program is silent, so it follows the global step too) is an
admitted run of `model_global`'s parts. -/
theorem global_idle_execOk (w : GraphAgentInstance) :
    parts_global.execOk axes_global w rfl (parts_global.idleExecution w).toRelaxed :=
  ⟨Parts.idleExecution_noFaults_viewAs parts_global w true, fun _ t v => rfl, fun _ => rfl,
    fun hb => by cases hb⟩

/-- A claim over the base parts transfers to the global axes: the readings use the axes only
through `crashes` and `labelSpace`, which agree; only the assumption list differs. -/
theorem claimT_composed_global_of_base {a c b t : Bound GraphAgentInstance}
    (X : Parts) (hX : X = parts_base)
    (h : ClaimT model_base a c b t) :
    ClaimT (composeTCounted axes_global familyGoal false X) a c b t := by
  subst hX
  have h1 : (composeTCounted axes_global familyGoal false parts_base).admits =
      model_base.admits := rfl
  have h2 : (composeTCounted axes_global familyGoal false parts_base).teamAt =
      model_base.teamAt := rfl
  have h3 : (composeTCounted axes_global familyGoal false parts_base).coloursAt =
      model_base.coloursAt := rfl
  have h4 : (composeTCounted axes_global familyGoal false parts_base).bits =
      model_base.bits := rfl
  have h5 : (composeTCounted axes_global familyGoal false parts_base).time =
      model_base.time := rfl
  have h6 : (composeTCounted axes_global familyGoal false parts_base).timeBounded =
      model_base.timeBounded := rfl
  have h7 : (composeTCounted axes_global familyGoal false parts_base).Solves =
      model_base.Solves := rfl
  unfold ClaimT MeetsOn Covers TimeHoldsOn at h ⊢
  rw [h1, h2, h3, h4, h5, h6, h7]
  obtain ⟨alg, C, hex, hc, hb, ht, hs⟩ := h
  refine ⟨alg, C, hex, hc, hb, ?_, fun w hw => hs w hw⟩
  cases t <;> assumption

end MobilityMatters.Survey.Dispersion.GlobalLinearTime
