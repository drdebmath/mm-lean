module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Survey.UniformCircleFormation.Models.Ssync
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Uniform circle formation: an ASYNC solution is an SSYNC solution

Stub of a subtask of hub task #936.  `model_async` and `model_ssync` differ only in the
scheduler axis (`async` event runs versus `ssync` round runs; same frames, non-rigid `δ = 1`,
multiplicity, goal and instances).  Every fair SSYNC round execution is a fair ASYNC event run
(`Assemble/PlaneEventModel.lean`, `roundRun`, `round_solves_of_event_ok`; the gathering analogue
is `Parts.gathers_of_event` in `Assemble/Plane/ComposeFacts.lean`), so a program that solves
uniform circle formation on every team `n ≥ 3` under ASYNC, without colours, gives one that
solves it under SSYNC.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SsyncFromAsync

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-!
## Status (hub task #1716)

| Statement | Lean name | Status |
|---|---|---|
| An ASYNC solution (event runs) meets the goal on every fault-free SSYNC round run of the same program | `goal_of_events` | PROVED |
| A 0-colour ASYNC claim on every team `n ≥ 3` gives the SSYNC claim | `ssync_claim_of_async` | PROVED |

A model-level transfer, not a source theorem: the SSYNC round run of the program, embedded as the
event run `WExecution.run` (each round's activated robots look, compute and move in turn), is a
fair, fault-free event run with the same initial configuration and frames, so the ASYNC solution
forms the polygon there; the event run shows the configuration of round `t` at the event `3 k t`
(`WExecution.run_seen`), so the polygon formed from event `T` on is formed from round `T` on.
The program is the same, re-indexed by the SSYNC axes (`toSsync`): the views, the system and the
admissibility read no scheduler field.  Colours are `0` in both models (oblivious memory); the
admitted instances (`Covers`) are the same.
-/

open MobilityMatters.Assemble.Plane in
/-- The ASYNC program read under the SSYNC axes (the views do not read the scheduler). -/
def toSsync {k : ℕ} (p : PlaneProgram axes_async k) : PlaneProgram axes_ssync k where
  c := p.c
  init := p.init
  initLight := p.initLight
  compute := p.compute
  keep := p.keep
  halt := p.halt

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose in
/-- A uniform ASYNC program of `model_async` as a uniform program of `model_ssync`. -/
def toSsyncAlgo (u : UniformAlgo (parts_async.readings axes_async goal_async) goal_async) :
    UniformAlgo (parts_ssync.readings axes_ssync goal_ssync) goal_ssync :=
  ⟨toSsync u.1, fun k hk => u.2 k hk⟩

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose in
/-- On an allowed team the uniform run is the program of that team. -/
theorem uniformRun_of_ok {axes : PlaneAxes} {goal : PlaneGoal} (R : Readings axes)
    (hidle : R.AdmitsIdle goal) (u : UniformAlgo R goal) (k : ℕ) (hk : TeamOk goal.team k) :
    uniformRun axes goal R hidle u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
  MobilityMatters.Assemble.Plane.Compose in
/-- **The core transfer**: an event-level ASYNC solution of a program meets the goal on every
fault-free SSYNC round run of the same program read under the SSYNC axes. -/
theorem goal_of_events {k : ℕ} (prog : PlaneProgram axes_async k) (w : PlaneWorld) (hk : 0 < k)
    (hs : (parts_async.events axes_async).solves k prog w) (h : w.1 = k)
    (e : PlaneRun axes_ssync ((toSsync prog).at w.2.pattern))
    (h0 : e.conf 0 = PlaneInstance.initialConf axes_ssync ((toSsync prog).at w.2.pattern) h w.2)
    (hsched : IsSSync e.sched)
    (hfr : (parts_ssync.readings axes_ssync goal_ssync).frames k _ e) (hnf : NoFaults e) :
    Survey.UniformCircleFormation.Goal (fun t i => (e.conf t i).1.1) := by
  let alg : PlaneAlgo axes_async k := prog.at w.2.pattern
  let ex : Execution (PlaneAlgo.system axes_async alg) (PlaneAlgo.algorithm axes_async alg) :=
    NoFaults.toExecution e hnf
  let wx := ex.toW (planePaths_plain (PlaneAlgo.noKeep_of_axes alg rfl))
  have h0' : wx.conf 0 = PlaneInstance.initialConf axes_async alg h w.2 := h0
  have hfr' : parts_async.framesOkRun axes_async alg wx.adv :=
    fun m i => parts_ssync.frames_allowed hfr m i
  have hadm := parts_async.eventAdmitted_wrun hk rfl (PlaneAlgo.noHalt_of_axes alg rfl) wx h0'
    hsched.2 hfr'
  have hev : Survey.UniformCircleFormation.Goal (PlaneEventRun.posAt (axes := axes_async) wx.run) :=
    hs h _ _ hadm
  have hseen : ∀ t i, PlaneEventRun.posAt (axes := axes_async) wx.run (3 * k * t) i =
      (e.conf t i).1.1 := fun t i => congrArg Prod.fst (congrFun (wx.run_seen hk t) i)
  obtain ⟨T, o, r, θ, σ, hr, hv, hst⟩ := hev
  have hT : ∀ t ≥ T, (fun i => (e.conf t i).1.1) =
      PlaneEventRun.posAt (axes := axes_async) wx.run T := by
    intro t ht
    funext i
    rw [← hseen, hst (3 * k * t) (le_trans ht (Nat.le_mul_of_pos_left t (by omega)))]
  refine ⟨T, o, r, θ, σ, hr, fun i => ?_, fun t ht => ?_⟩
  · rw [← hv i]
    exact congrFun (hT T le_rfl) (σ i)
  · exact (hT t ht).trans (hT T le_rfl).symm

open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose in
/-- The admitted instances of the SSYNC reading are those of the ASYNC reading. -/
theorem covers_ssync_of_async (u : model_async.Algo) (C : ℕ) (w : model_async.World)
    (hw : Covers model_async (Bound.atLeast (fun _ => 3)) C u w) :
    Covers model_ssync (Bound.atLeast (fun _ => 3)) C (toSsyncAlgo u) w :=
  ⟨composeT_admits (axes := axes_ssync) (goal := goal_ssync) parts_ssync rfl _ w, hw.2⟩

/-- **ASYNC to SSYNC.** A colourless program meeting uniform circle formation in finite time on
every team `n ≥ 3` of the generated ASYNC model yields one for the generated SSYNC model. -/
theorem ssync_claim_of_async
    (h : ClaimT model_async (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0))
      .finite .finite) :
    ClaimT model_ssync (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0))
      .finite .finite := by
  obtain ⟨u, C, ⟨w0, hw0⟩, -, -, -, hsol⟩ := h
  refine ⟨toSsyncAlgo u, C, ⟨w0, covers_ssync_of_async u C w0 hw0⟩,
    fun _ _ => le_refl 0, trivial, trivial, fun w hw => ?_⟩
  have hw' : Covers model_async (Bound.atLeast (fun _ => 3)) C u w :=
    ⟨Assemble.Plane.Compose.composeT_admits (axes := axes_async) (goal := goal_async)
      parts_async rfl _ w, hw.2⟩
  have hs := hsol w hw'
  have hok : Assemble.Plane.TeamOk goal_async.team w.1.1 := w.2.1
  have hk : 0 < w.1.1 := Assemble.Plane.Compose.teamOk_pos hok
  change (Assemble.Plane.Compose.compose axes_async goal_async parts_async).Solves
    (Assemble.Plane.Compose.uniformRun axes_async goal_async
      (parts_async.readings axes_async goal_async) (parts_async.admitsIdle axes_async goal_async rfl)
      u () w.1.1) w at hs
  change (Assemble.Plane.Compose.compose axes_ssync goal_ssync parts_ssync).Solves
    (Assemble.Plane.Compose.uniformRun axes_ssync goal_ssync
      (parts_ssync.readings axes_ssync goal_ssync) (parts_ssync.admitsIdle axes_ssync goal_ssync rfl)
      (toSsyncAlgo u) () w.1.1) w
  have hs1 := Eq.mp (congrArg (fun a => (Assemble.Plane.Compose.compose axes_async goal_async
    parts_async).Solves a w) (uniformRun_of_ok (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) u w.1.1 hok)) hs
  refine Eq.mpr (congrArg (fun a => (Assemble.Plane.Compose.compose axes_ssync goal_ssync
    parts_ssync).Solves a w) (uniformRun_of_ok (parts_ssync.readings axes_ssync goal_ssync)
      (parts_ssync.admitsIdle axes_ssync goal_ssync rfl) (toSsyncAlgo u) w.1.1 hok)) ?_
  obtain ⟨-, hs2⟩ := hs1
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)] at hs2
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun hev =>
    Assemble.Plane.Assumptions.Model.Scheduler.Ssync.eventGuard_iff.mp hev.1)]
  intro h e h0 hsched hfr hnf
  exact goal_of_events (u.1.run w.1.1) w.1 hk hs2 h e h0 hsched hfr hnf

end MobilityMatters.Survey.UniformCircleFormation.SsyncFromAsync
