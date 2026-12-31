module

public import MobilityMatters.Survey.MutualVisibility.Models.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Sharma2015Optimal.Solver

@[expose] public section

/-!
# Mutual visibility, Lights SSYNC rigid: a two-colour solver ([DiLuna2017Mutual])

Stub of hub task #918 (split).  Status: PROVED (hub task #1917, via the rigid-from-non-rigid
transfer of the accepted #1723 solver; not a direct formalisation of Algorithm Shrink).

The algorithmic core of [DiLuna2017Mutual] Theorem 1.1(b), PDF p. 5 (Algorithm Shrink, §2.1
p. 8) in the uniform model `model_lights`: one team-free program (`model_lights.Algo`) that
uses at most two colours and meets the goal (collision-free, eventually every pair mutually
visible, positions stationary from some round on: `StoppedFrom`) on every admitted instance
(every team n >= 2, injective start, every admitted fair SSYNC run, frames re-chosen per Look,
rigid moves).  The goal reads weak termination (finding PE-weak-termination, engine task #1405):
the source's irrevocable halt is not in the round engine, so the program must keep every robot
still once the configuration is final (terminal-view stability).  The rows
`obligation_DiLuna2017Mutual_lights_0_at_model` and `obligation_optimal_colours_lights_upper_at_model`
follow from it (task #918, `Rows/LightsRemaining.lean`).

**Proved here (hub task #1917, 28 Nov 2026): rigid from non-rigid.**  `model_lights` and
`model_lights_ssync_nonrigid` differ only in the movement axis (`rigid` against `nonRigid 1`), and a
rigid move is the non-rigid move with full travel (`stopPoint p D 1 δ = D`).  So every admitted rigid
run is, with the same configurations and schedule and the adversary's travel set to `1`, an admitted
non-rigid run of the same program (`step_eq`), and `two_colour_solver_of_nonrigid` turns any
two-colour solver of `model_lights_ssync_nonrigid` (the stub of hub task #1723,
[Sharma2015Optimal] Theorem 3(a)/6) into one of `model_lights`.  `two_colour_solver_exists` is
`two_colour_solver_of_nonrigid` applied to #1723's accepted theorem
`LightsSsyncNonrigid.Sharma2015Optimal.Solver.two_colour_solver_exists` (program
`lightsPerpendicularProgram`, the #920 one-state perpendicular program with a constant light, so in
fact one colour).  The program is not the source's Shrink, but the statement (at most two colours,
the model_lights goal on every admitted instance) is exactly the stub's.

| Source | Lean | Status |
|---|---|---|
| [DiLuna2017Mutual] Thm 1.1(b), 2 colours, rigid SSYNC | `two_colour_solver_exists` | PROVED (via transfer, program from [Sharma2015Optimal]) |
| rigid run = non-rigid run, travel 1 | `two_colour_solver_of_nonrigid` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Lights.DiLuna2017Mutual.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- A non-rigid team-free program read as a rigid one (same fields). -/
def toRigid (u : PlaneUniformProgram axes_lights_ssync_nonrigid) :
    PlaneUniformProgram axes_lights where
  c := u.c
  init := u.init
  initLight := u.initLight
  compute := u.compute
  keep := u.keep
  halt := u.halt

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- A rigid algorithm read as a non-rigid one. -/
def algToN {k : ℕ} (a : PlaneAlgo axes_lights k) : PlaneAlgo axes_lights_ssync_nonrigid k where
  c := a.c
  init := a.init
  initLight := a.initLight
  compute := a.compute
  keep := a.keep
  halt := a.halt

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The rigid adversary's choice with full travel. -/
def advN {k : ℕ} (a : PlaneAdv k) : PlaneAdv k := ⟨a.frames, fun _ => 1⟩

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
@[simp] theorem advN_frames {k : ℕ} (a : PlaneAdv k) : (advN a).frames = a.frames := rfl

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
@[simp] theorem advN_travel {k : ℕ} (a : PlaneAdv k) (i : Fin k) : (advN a).travel i = 1 := rfl

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
@[simp] theorem sightLook_advN {k : ℕ} (d : Multiplicity) (vis : Visibility) (a : LightAccess)
    (c : ℕ) (sight : Config k → Fin k → Fin k → Prop) (adv : PlaneAdv k) :
    sightLook k d vis a c sight (advN adv) = sightLook k d vis a c sight adv := by
  cases a <;> rfl

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- One round of the non-rigid system (program `algToN alg`, travel set to `1` by `advN adv`) equals one round of the rigid system under `alg` with the same activated set `s`, adversary `adv` and configuration `c`: a rigid move is the non-rigid move with full travel. -/
theorem step_eq {k : ℕ} (alg : PlaneAlgo axes_lights k) (s : Set (Fin k)) (adv : PlaneAdv k)
    (c : Configuration (PlaneAlgo.system axes_lights alg) (planeState axes_lights.memory)) :
    step (PlaneAlgo.system axes_lights_ssync_nonrigid (algToN alg))
        (PlaneAlgo.algorithm axes_lights_ssync_nonrigid (algToN alg)) s (advN adv) c =
      step (PlaneAlgo.system axes_lights alg) (PlaneAlgo.algorithm axes_lights alg) s adv c := by
  funext i
  by_cases hi : i ∈ s
  · simp [step, hi, PlaneAlgo.system, PlaneAlgo.algorithm, planeMove, stopPoint, algToN,
      axes_lights, axes_lights_ssync_nonrigid, PlaneMovement.movement]
  · simp only [step, hi, ite_false]
    rfl

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- When the team size `k` is admitted by the goal (`TeamOk goal.team k`), the team size of `Compose.uniformRun` at `k` is `k`. -/
theorem uniformRun_fst {axes : PlaneAxes} {goal : PlaneGoal} {R : Compose.Readings axes}
    {hidle : R.AdmitsIdle goal} {u : Compose.UniformAlgo R goal} {k : ℕ} (hk : TeamOk goal.team k) :
    (Compose.uniformRun axes goal R hidle u () k).1 = k := by
  unfold Compose.uniformRun
  simp [hk]

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- When `k` is an admitted team size, `Compose.uniformRun` at `k` is the triple of `k`, the program run `u.1.run k` and its proof `u.2 k hk`. -/
theorem uniformRun_eq {axes : PlaneAxes} {goal : PlaneGoal} {R : Compose.Readings axes}
    {hidle : R.AdmitsIdle goal} {u : Compose.UniformAlgo R goal} {k : ℕ} (hk : TeamOk goal.team k) :
    Compose.uniformRun axes goal R hidle u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  unfold Compose.uniformRun
  exact dif_pos hk

open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- **Rigid from non-rigid** (hub task #1917): a two-colour solver of the non-rigid SSYNC model
(`movement = nonRigid 1`, otherwise the same axes, goal and parts) is a two-colour solver of the
rigid SSYNC model: each rigid run is the non-rigid run with full travel. -/
theorem two_colour_solver_of_nonrigid
    (h : ∃ u : model_lights_ssync_nonrigid.Algo, ∀ w : model_lights_ssync_nonrigid.World,
      model_lights_ssync_nonrigid.admits u w →
        model_lights_ssync_nonrigid.coloursAt u w ≤ 2 ∧ model_lights_ssync_nonrigid.Solves u w) :
    ∃ u : model_lights.Algo, ∀ w : model_lights.World,
      model_lights.admits u w →
        model_lights.coloursAt u w ≤ 2 ∧ model_lights.Solves u w := by
  obtain ⟨⟨u, hu⟩, H⟩ := h
  refine ⟨⟨toRigid u, fun k hk => ⟨lightConstraint_both _, (hu k hk).2.1, hk⟩⟩, ?_⟩
  rintro ⟨w, hw⟩ _
  have hTk : TeamOk goal_lights.team w.1 := hw.1
  have hwN : (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
      goal_lights_ssync_nonrigid).wellFormed w := hw
  have hadm : model_lights_ssync_nonrigid.admits ⟨u, hu⟩ ⟨w, hwN⟩ := uniformRun_fst hTk
  obtain ⟨hc, hS⟩ := H ⟨w, hwN⟩ hadm
  have hevR : ¬ (parts_lights.readings axes_lights goal_lights).events := by
    simp [Compose.Parts.readings, parts_lights,
      MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.eventGuard_iff]
  have hevN : ¬ (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
      goal_lights_ssync_nonrigid).events := by
    simp [Compose.Parts.readings, parts_lights_ssync_nonrigid,
      MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.eventGuard_iff]
  have hc' : (Compose.modelOf axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid)).colours
      (Compose.uniformRun _ _ _ _ ⟨u, hu⟩ () w.1) ≤ 2 := hc
  have hS' : (Compose.modelOf axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid)).Solves
      (Compose.uniformRun _ _ _ _ ⟨u, hu⟩ () w.1) ⟨w, hwN⟩ := hS
  have hTkN : TeamOk goal_lights_ssync_nonrigid.team w.1 := hTk
  rw [uniformRun_eq hTkN] at hc' hS'
  refine ⟨?_, ?_⟩
  · show (Compose.modelOf axes_lights goal_lights
      (parts_lights.readings axes_lights goal_lights)).colours
      (Compose.uniformRun _ _ _ _ _ () w.1) ≤ 2
    rw [uniformRun_eq hTk]
    exact hc'
  · show (Compose.modelOf axes_lights goal_lights
      (parts_lights.readings axes_lights goal_lights)).Solves
      (Compose.uniformRun _ _ _ _ _ () w.1) ⟨w, hw⟩
    rw [uniformRun_eq hTk]
    obtain ⟨h1, h2⟩ := hS'
    refine ⟨h1, ?_⟩
    rw [if_neg hevN] at h2
    show if (parts_lights.readings axes_lights goal_lights).events then _ else _
    rw [if_neg hevR]
    intro h e h0 hs hf hfa
    let e' : PlaneRun axes_lights_ssync_nonrigid ((u.run w.1).at w.2.pattern) :=
      { conf := e.conf, sched := e.sched, adv := fun t => advN (e.adv t) }
    refine h2 h e' h0 hs hf ?_
    intro t i
    exact (hfa t i).trans (congrFun (step_eq _ _ _ _) i).symm

/-- **A two-colour solver** ([DiLuna2017Mutual] Theorem 1.1(b) p. 5, Algorithm Shrink): one
uniform program with at most two colours that meets the goal of `model_lights` on every admitted
instance. -/
theorem two_colour_solver_exists :
    ∃ u : model_lights.Algo, ∀ w : model_lights.World,
      model_lights.admits u w →
        model_lights.coloursAt u w ≤ 2 ∧ model_lights.Solves u w :=
  two_colour_solver_of_nonrigid
    LightsSsyncNonrigid.Sharma2015Optimal.Solver.two_colour_solver_exists

end MobilityMatters.Survey.MutualVisibility.Lights.DiLuna2017Mutual.Solver
