module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.Solver
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Mutual visibility, Lights SSYNC non-rigid: a two-colour solver ([Sharma2015Optimal])

Hub task #1723 (part of #1706 / #919).  `two_colour_solver_exists`: PROVED.

The algorithmic core of [Sharma2015Optimal] Theorem 3(a) p. 198 and Theorem 6 p. 207
(Algorithm 1 p. 202, sects. 3-4 pp. 203-207) in the uniform model `model_lights_ssync_nonrigid`:
one team-free program (`model_lights_ssync_nonrigid.Algo`) that uses at most two colours and
meets the goal (collision-free, eventually every pair mutually visible, positions stationary from
some round on: `StoppedFrom`) on every admitted instance (every team n >= 2, injective start,
every admitted fair SSYNC run, frames re-chosen per Look including reflections, non-rigid moves
with delta = 1).  The row `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_at_model`
follows from it (task #1706).

**Route (coordinator ruling, 28 Nov 2026).**  The program is not Sharma's Algorithm 1: it is the
accepted one-state perpendicular program of hub task #920 / #1860 (Lean 1d672d017,
`Rows/FstaSsync/`), ported to the lights model with a constant light.  The models
`model_fsta_ssync` and `model_lights_ssync_nonrigid` differ only in the memory axis: FSTA
(`access = own`) against lights (`access = both`); the state type, the colour reading (the
palette size `c`), the SSYNC scheduler, the non-rigid movement, the frames, the opaque sight and
the goal are the same.  The `both` Look has the same `own` and `seen` fields as the `own` Look (only
`othersLights` differs, and the program does not read it), so the positional rounds of the ported
program are the `PerpendicularRound`s of #920, and its geometric dynamics
(`perpendicular_trajectory_goal`) and local rule facts (`chosenMove_spec`, `localMove_toGlobal`,
`localMove_truncate`, `localMove_insert_self`) are reused by import.  One colour, so at most two.

| Source | Lean declaration | Status |
| --- | --- | --- |
| #920 program, lights port | `lightsPerpendicularProgram` | definition (`c = 1`, constant light) |
| #920 program, lights port | `lightsPerpendicularProgram_admissible` | PROVED |
| #920 program, lights port | `lightsPerpendicularProgram_colours` | PROVED (one colour) |
| #920 run bridge, lights port | `lightsPerpendicularProgram_solves` | PROVED |
| [Sharma2015Optimal] Thm 3(a), Thm 6 (upper bound, existence) | `two_colour_solver_exists` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Sharma2015Optimal.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The #920 perpendicular program in the lights model: one colour (light `0`, never changed),
one constant internal state, destination `move` of the seen positions and the own position, both
in the robot's local frame. -/
noncomputable def lightsPerpendicularProgram (move : Set P → P → P) :
    PlaneUniformProgram axes_lights_ssync_nonrigid where
  c := 1
  init := fun _ => false
  initLight := ⟨0, by decide⟩
  compute := fun _ snap =>
    let v : LightView .none (Fin 1) 0 := snap
    (fun _ => false, ⟨0, by decide⟩, move (v.seen : Set P) v.own)

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The program is admitted on every team of the model. -/
theorem lightsPerpendicularProgram_admissible (move : Set P → P → P) :
    ∀ k, TeamOk goal_lights_ssync_nonrigid.team k →
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid).admissible k ((lightsPerpendicularProgram move).run k) := by
  exact Compose.Parts.uniform_admissible parts_lights_ssync_nonrigid axes_lights_ssync_nonrigid
    goal_lights_ssync_nonrigid rfl (lightsPerpendicularProgram move)

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- It uses at most two colours (it uses one). -/
theorem lightsPerpendicularProgram_colours (move : Set P → P → P)
    (w : model_lights_ssync_nonrigid.World) :
    model_lights_ssync_nonrigid.coloursAt
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ w ≤ 2 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_lights_ssync_nonrigid.team k := hwf.1
  have hrun : Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
      (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid rfl)
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ () k =
      ⟨k, (lightsPerpendicularProgram move).run k,
        lightsPerpendicularProgram_admissible move k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  show (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
      goal_lights_ssync_nonrigid).colours
      (Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
        (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
          goal_lights_ssync_nonrigid)
        (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
          goal_lights_ssync_nonrigid rfl)
        ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ () k).2.1.c
      ≤ 2
  rw [hrun]
  show (lightsPerpendicularProgram move).c ≤ 2
  show (1 : ℕ) ≤ 2
  norm_num

open MobilityMatters.Plane MobilityMatters.Schedule MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver in
/-- **Run bridge** (the #1910 argument in the lights model): every admitted run of the program is
a run of `PerpendicularRound`s, so the #920 dynamics give the goal. -/
theorem lightsPerpendicularProgram_solves (move : Set P → P → P)
    (hmove : ∀ (V : Set P) (p : P), V.Finite → LocalMove V p (move V p))
    (w : model_lights_ssync_nonrigid.World)
    (hw : model_lights_ssync_nonrigid.admits
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ w) :
    model_lights_ssync_nonrigid.Solves
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ w := by
  rcases w with ⟨⟨k, inst⟩, hwf⟩
  have hT : TeamOk goal_lights_ssync_nonrigid.team k := hwf.1
  have hinj : Function.Injective inst.start := hwf.2.2
  have hne : ¬ (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
      goal_lights_ssync_nonrigid).events :=
    fun h => Assumptions.Model.Scheduler.Ssync.eventGuard_iff.1 h.1
  have hrun : Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
      (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid rfl)
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ () k =
      ⟨k, (lightsPerpendicularProgram move).run k,
        lightsPerpendicularProgram_admissible move k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  show (Compose.modelOf axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid)).Solves
    (Compose.uniformRun axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid
      (parts_lights_ssync_nonrigid.readings axes_lights_ssync_nonrigid goal_lights_ssync_nonrigid)
      (parts_lights_ssync_nonrigid.admitsIdle axes_lights_ssync_nonrigid
        goal_lights_ssync_nonrigid rfl)
      ⟨lightsPerpendicularProgram move, lightsPerpendicularProgram_admissible move⟩ () k)
      ⟨⟨k, inst⟩, hwf⟩
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right hne]
  intro h e he0 hs _hf hfa
  apply perpendicular_trajectory_goal (fun t i => (e.conf t i).1.1) e.sched hs.2
  · intro i j hij
    have hi := congrArg (fun c => (c i).1.1) he0
    have hj := congrArg (fun c => (c j).1.1) he0
    simp only [PlaneInstance.initialConf] at hi hj
    have := hinj (hi.symm.trans (hij.trans hj))
    exact Fin.cast_injective _ this
  · intro t _ht
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hst := congrArg (fun c => c.1.1) (hfa t i)
      rw [MobilityMatters.Common.step_active_position _ _ _ _ _ hi] at hst
      set F := (e.adv t).frames i with hF
      set c : Config k := fun j => (e.conf t j).1.1 with hc
      change (e.conf (t + 1) i).1.1 = stopPoint (c i) (F.toGlobal (move
        ((Multiset.toFinset (sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j)
          F c i) : Finset P) : Set P) (F.toLocal (c i)))) ((e.adv t).travel i) 1 at hst
      have hfin : (F.toLocal '' insert (c i) (opaqueViewPoints c i)).Finite := by
        rw [← sightPositions_coe]
        exact Finset.finite_toSet _
      rw [sightPositions_coe] at hst
      obtain ⟨θ, hθ, hθ1, hθe⟩ := stopPoint_eq_add' (c i)
        (F.toGlobal (move (F.toLocal '' insert (c i) (opaqueViewPoints c i)) (F.toLocal (c i))))
        ((e.adv t).travel i) 1 one_pos
      show LocalMove (opaqueViewPoints c i) (c i) ((e.conf (t + 1) i).1.1)
      rw [hst, hθe]
      refine localMove_truncate ?_ hθ hθ1
      rw [← localMove_insert_self]
      exact localMove_toGlobal (hmove _ _ hfin)
    · have hst := hfa t i
      exact congrArg (fun c => c.1.1)
        (hst.trans (MobilityMatters.Common.step_inactive _ _ _ _ _ hi))

/-- **A two-colour solver** ([Sharma2015Optimal] Theorem 3(a) p. 198, Theorem 6 p. 207,
Algorithm 1 p. 202): one uniform program with at most two colours that meets the goal of
`model_lights_ssync_nonrigid` on every admitted instance. -/
theorem two_colour_solver_exists :
    ∃ u : model_lights_ssync_nonrigid.Algo, ∀ w : model_lights_ssync_nonrigid.World,
      model_lights_ssync_nonrigid.admits u w →
        model_lights_ssync_nonrigid.coloursAt u w ≤ 2 ∧ model_lights_ssync_nonrigid.Solves u w := by
  exact ⟨⟨lightsPerpendicularProgram FstaSsync.Solver.chosenMove,
      lightsPerpendicularProgram_admissible FstaSsync.Solver.chosenMove⟩, fun w hw =>
    ⟨lightsPerpendicularProgram_colours FstaSsync.Solver.chosenMove w,
      lightsPerpendicularProgram_solves FstaSsync.Solver.chosenMove
        FstaSsync.Solver.chosenMove_spec w hw⟩⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Sharma2015Optimal.Solver
