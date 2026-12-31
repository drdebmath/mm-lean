module

public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Survey.Gathering.HeribanTwoLights

@[expose] public section

/-!
# Heriban's two-light rendezvous under true ASYNC (prototype example)

Algorithm 1 of [Heriban2018Optimally] (`HeribanTwoLights.planeAlgorithm`, the program of row 33
of `verify/survey/gathering.md`) run in the event model of `Assemble/PlaneEventModel.lean` (typed for the plane in `Assemble/Plane/EventCore.lean`): separate
*Look*, *Compute*, *Move* events, robots seen while they move, stale snapshots.

This file gives the event-level semantics of the program in global coordinates (`compute_eq`):
a *Compute* sets the colour and the target that Heriban's rule (`HeribanTwoLights.rule`) gives
on the **snapshot** -- not on the current configuration.
-/

namespace MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.HeribanTwoLights
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-- The plane system of Heriban's program (full lights, two colours, non-rigid with `δ = 1`). -/
noncomputable abbrev Sys := PlaneAlgo.system axes_two_lights planeAlgorithm
/-- The engine's algorithm of Heriban's program. -/
noncomputable abbrev Alg := PlaneAlgo.algorithm axes_two_lights planeAlgorithm
/-- The segments of the plane. -/
noncomputable abbrev Pth := planePaths axes_two_lights planeAlgorithm
/-- A state of an event run. -/
abbrev St := EState Sys (planeState axes_two_lights.memory)
/-- An event run. -/
abbrev Run := ERun Sys Alg Pth

/-- The position of robot `i`. -/
def pos (s : St) (i : Fin 2) : P := (s.conf i).1.1
/-- The colour of robot `i`. -/
def col (s : St) (i : Fin 2) : Fin 2 := (s.conf i).1.2

/-- The outcome of Heriban's rule for robot `i` on the snapshot `cf`: the new colour and the
destination, in global coordinates. -/
noncomputable def outcome (cf : Fin 2 → P × Fin 2) (i : Fin 2) : Fin 2 × P :=
  rule (cf i).1 (cf (other i)).1 (cf i).2 (cf (other i)).2

/-- **The *Compute* of Heriban's program in global coordinates**: the new colour is the colour
of the rule on the snapshot, and the target is the stopping point (on the way to the rule's
destination) that the adversary chose at the *Look*. -/
theorem compute_eq (a : PlaneAdv 2) (cf : Fin 2 → P × Fin 2) (st : planeState axes_two_lights.memory)
    (i : Fin 2) :
    (Alg.compute st (Sys.look a cf i)).2.1 = (outcome cf i).1 ∧
    Sys.move a cf i (Alg.compute st (Sys.look a cf i)).2.2 =
      stopPoint (cf i).1 (outcome cf i).2 (a.travel i) 1 := by
  have h := native_rule a cf i
  constructor
  · show (localRule (actualView a cf i)).1 = (outcome cf i).1
    have h1 := congrArg (fun x : Fin 2 × P => x.1) h
    simp only at h1
    exact h1
  · show stopPoint (cf i).1 ((a.frames i).toGlobal (localRule (actualView a cf i)).2)
      (a.travel i) 1 = _
    rw [show (a.frames i).toGlobal (localRule (actualView a cf i)).2 = (outcome cf i).2 from
      congrArg Prod.snd h]

/-- The internal state the program writes (it is never read). -/
theorem compute_state (a : PlaneAdv 2) (cf : Fin 2 → P × Fin 2)
    (st : planeState axes_two_lights.memory) (i : Fin 2) :
    (Alg.compute st (Sys.look a cf i)).1 = fun _ => false := rfl

/-! ## The effect of the events, robot by robot -/

theorem run_look_idle (s : St) (adv : Sys.Adv) (i : Fin 2) (h : s.phase i = .idle) :
    s.run Alg Pth adv (.look i) =
      { s with phase := Function.update s.phase i (.looked adv s.seen) } := by
  simp only [EState.run, h]

theorem run_look_not_idle (s : St) (adv : Sys.Adv) (i : Fin 2) (h : s.phase i ≠ .idle) :
    s.run Alg Pth adv (.look i) = s := by
  cases hph : s.phase i <;> simp_all [EState.run]

theorem run_compute_looked (s : St) (adv : Sys.Adv) (i : Fin 2) (a : PlaneAdv 2)
    (cf : Fin 2 → P × Fin 2) (h : s.phase i = .looked a cf) :
    s.run Alg Pth adv (.compute i) =
      { conf := Function.update s.conf i ((pos s i, (outcome cf i).1), fun _ => false)
        phase := Function.update s.phase i
          (.moving (stopPoint (cf i).1 (outcome cf i).2 (a.travel i) 1)) } := by
  simp only [EState.run, h]
  have hc := compute_eq a cf (s.conf i).2 i
  rw [← hc.1, ← hc.2]
  rfl

theorem run_compute_not_looked (s : St) (adv : Sys.Adv) (i : Fin 2)
    (h : ∀ a cf, s.phase i ≠ .looked a cf) : s.run Alg Pth adv (.compute i) = s := by
  cases hph : s.phase i <;> simp_all [EState.run]

theorem run_progress_moving (s : St) (adv : Sys.Adv) (i : Fin 2) (q y : P)
    (h : s.phase i = .moving y) (hq : q ∈ segment ℝ (pos s i) y) :
    s.run Alg Pth adv (.progress i q) =
      { s with conf := Function.update s.conf i ((q, col s i), (s.conf i).2) } := by
  simp only [EState.run, h]
  rw [if_pos (show Pth.on (s.conf i).1.1 y q from hq)]
  rfl

theorem run_progress_other (s : St) (adv : Sys.Adv) (i : Fin 2) (q : P)
    (h : ∀ y, s.phase i = .moving y → q ∉ segment ℝ (pos s i) y) :
    s.run Alg Pth adv (.progress i q) = s := by
  simp only [EState.run]
  split
  · next y hph =>
    have := h y hph
    rw [if_neg (show ¬ Pth.on (s.conf i).1.1 y q from this)]
  · rfl

theorem run_arrive_moving (s : St) (adv : Sys.Adv) (i : Fin 2) (y : P)
    (h : s.phase i = .moving y) :
    s.run Alg Pth adv (.arrive i) =
      { conf := Function.update s.conf i ((y, col s i), (s.conf i).2)
        phase := Function.update s.phase i .idle } := by
  simp only [EState.run, h]
  rfl

theorem run_arrive_not_moving (s : St) (adv : Sys.Adv) (i : Fin 2)
    (h : ∀ y, s.phase i ≠ .moving y) : s.run Alg Pth adv (.arrive i) = s := by
  cases hph : s.phase i <;> simp_all [EState.run]

/-! ## The global transition system

The event model keeps the adversary's frames in the snapshots; Heriban's rule is invariant under
similarities (`HeribanTwoLights.native_rule`), so only the global positions and colours, the
snapshot in global coordinates and the travel the adversary chose matter.  `GS` is that global
state and `gstep` its transition; `abs_run` says that the event model is simulated by it. -/

/-- The global phase of a robot. -/
inductive GPh where
  | idle : GPh
  | looked (τ : ℝ) (cf : Fin 2 → P × Fin 2) : GPh
  | moving (y : P) : GPh

/-- The global state: positions, colours and phases. -/
structure GS where
  pos : Fin 2 → P
  col : Fin 2 → Fin 2
  ph : Fin 2 → GPh

/-- The global effect of an event. -/
noncomputable def gstep (g : GS) (adv : PlaneAdv 2) : Ev 2 P → GS
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked (adv.travel i)
        (fun j => (g.pos j, g.col j))) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked τ cf =>
      { g with col := Function.update g.col i (outcome cf i).1
               ph := Function.update g.ph i
                 (.moving (stopPoint (cf i).1 (outcome cf i).2 τ 1)) }
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y => if q ∈ segment ℝ (g.pos i) y then
        { g with pos := Function.update g.pos i q } else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y => { g with pos := Function.update g.pos i y
                            ph := Function.update g.ph i .idle }
    | _ => g

/-- The global phase of a phase of the event model. -/
def absPh (i : Fin 2) : Phase Sys → GPh
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv 2 from a).travel i) cf
  | .moving y => .moving y

/-- The global state of a state of the event model. -/
def abs (s : St) : GS := ⟨pos s, col s, fun i => absPh i (s.phase i)⟩

theorem pos_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_lights.memory) (ph : Fin 2 → Phase Sys) :
    pos ⟨Function.update s.conf i v, ph⟩ = Function.update (pos s) i (show P from v.1.1) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (pos s) i (show P from v.1.1) j
  simp only [pos] at h2 ⊢
  rw [h1, h2]
  by_cases h : j = i <;> simp [h] <;> rfl

theorem col_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_lights.memory) (ph : Fin 2 → Phase Sys) :
    col ⟨Function.update s.conf i v, ph⟩ = Function.update (col s) i (show Fin 2 from v.1.2) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (col s) i (show Fin 2 from v.1.2) j
  simp only [col] at h2 ⊢
  rw [h1, h2]
  by_cases h : j = i <;> simp [h] <;> rfl

theorem ph_upd (s : St) (i : Fin 2) (x : Phase Sys) :
    (fun j => absPh j (Function.update s.phase i x j)) =
      Function.update (fun j => absPh j (s.phase j)) i (absPh i x) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem abs_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_lights.memory) (x : Phase Sys) :
    abs ⟨Function.update s.conf i v, Function.update s.phase i x⟩ =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 2 from v.1.2),
        Function.update (abs s).ph i (absPh i x)⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd, ph_upd]

theorem abs_upd_conf (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_lights.memory) :
    abs ⟨Function.update s.conf i v, s.phase⟩ =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 2 from v.1.2),
        (abs s).ph⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd]

theorem abs_upd_phase (s : St) (i : Fin 2) (x : Phase Sys) :
    abs ⟨s.conf, Function.update s.phase i x⟩ =
      ⟨pos s, col s, Function.update (abs s).ph i (absPh i x)⟩ := by
  simp only [abs]
  rw [ph_upd]
  rfl

theorem update_same_eq {α : Type*} (f : Fin 2 → α) (i : Fin 2) : Function.update f i (f i) = f := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **The event model of Heriban's program is simulated by the global transition system.** -/
theorem abs_run (s : St) (adv : Sys.Adv) (ev : Ev 2 Sys.Pos) :
    abs (s.run Alg Pth adv ev) = gstep (abs s) adv ev := by
  have hph' : ∀ i, (abs s).ph i = absPh i (s.phase i) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hph : s.phase i with
    | idle =>
      rw [run_look_idle s adv i hph]
      simp only [gstep, hph', hph, absPh]
      rw [abs_upd_phase]
      rfl
    | looked a cf =>
      rw [run_look_not_idle s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]
    | moving y =>
      rw [run_look_not_idle s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]
  · cases hph : s.phase i with
    | looked a cf =>
      rw [run_compute_looked s adv i a cf hph]
      simp only [gstep, hph', hph, absPh]
      rw [abs_upd]
      have hp : Function.update (pos s) i (pos s i) = pos s := update_same_eq _ _
      simp only at hp ⊢
      rw [hp]
      rfl
    | idle =>
      rw [run_compute_not_looked s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]
    | moving y =>
      rw [run_compute_not_looked s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]
  · cases hph : s.phase i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (pos s i) y
      · rw [run_progress_moving s adv i q y hph hq]
        simp only [gstep, hph', hph, absPh]
        split
        · rw [abs_upd_conf]
          have hc : Function.update (col s) i (col s i) = col s := update_same_eq _ _
          simp only at hc ⊢
          rw [hc]
          rfl
        · next hn => exact absurd hq hn
      · rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h'; exact hq)]
        simp only [gstep, hph', hph, absPh]
        split
        · next hp => exact absurd hp hq
        · rfl
    | idle =>
      rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h')]
      simp only [gstep, hph', hph, absPh]
    | looked a cf =>
      rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h')]
      simp only [gstep, hph', hph, absPh]
  · cases hph : s.phase i with
    | moving y =>
      rw [run_arrive_moving s adv i y hph]
      simp only [gstep, hph', hph, absPh]
      rw [abs_upd]
      have hc : Function.update (col s) i (col s i) = col s := update_same_eq _ _
      simp only at hc ⊢
      rw [hc]
      rfl
    | idle =>
      rw [run_arrive_not_moving s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]
    | looked a cf =>
      rw [run_arrive_not_moving s adv i (by simp [hph])]
      simp only [gstep, hph', hph, absPh]

/-- The global state of a run at time `t`. -/
noncomputable def gst (r : Run) (t : ℕ) : GS := abs (r.state t)

theorem gst_succ (r : Run) (t : ℕ) : gst r (t + 1) = gstep (gst r t) (r.adv t) (r.ev t) :=
  abs_run _ _ _

theorem gst_zero (r : Run) : gst r 0 = ⟨fun i => (r.c₀ i).1.1, fun i => (r.c₀ i).1.2,
    fun _ => .idle⟩ := rfl

/-- A completed cycle, read on the global states. -/
theorem completes_iff (r : Run) (t : ℕ) (i : Fin 2) :
    r.Completes t i ↔ r.ev t = .arrive i ∧ ∃ y, (gst r t).ph i = .moving y := by
  unfold ERun.Completes gst abs
  constructor
  · rintro ⟨h1, y, hy⟩
    exact ⟨h1, y, by simp [hy, absPh]⟩
  · rintro ⟨h1, y, hy⟩
    refine ⟨h1, ?_⟩
    cases h : (r.state t).phase i with
    | moving y' => exact ⟨y', rfl⟩
    | idle => simp [h, absPh] at hy
    | looked a cf => simp [h, absPh] at hy

/-- The positions of a run are the global positions. -/
theorem pos_eq (r : Run) (t : ℕ) (i : Fin 2) : r.pos t i = (gst r t).pos i := rfl

/-! ## A stale view separates a gathered pair

In the round model a gathered configuration stays gathered (`HeribanTwoLights.gathered_step`):
both robots look at the gathered configuration and stay.  In the event model this is false.
Robot `0` looks while robot `1` is still at `(2, 0)` and decides to go to the midpoint; robot `1`
then reaches robot `0`; the stale decision of robot `0` separates them.  The run below starts
with both robots black at `(0,0)` and `(2,0)`, with identity frames and full moves; it is gathered
at time `10` and not gathered at time `12`. -/

/-- The identity frames and full travel. -/
noncomputable def idAdv : PlaneAdv 2 := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The start: robot `0` black at the origin, robot `1` black at `(2, 0)`. -/
noncomputable def sepStart : Configuration Sys (planeState axes_two_lights.memory) :=
  fun i => (((if i = 0 then origin else east2 : P), (black : Fin 2)), fun _ => false)

/-- The events of the separating run. -/
def sepEvents : ℕ → Ev 2 P
  | 0 => .look 0
  | 1 => .look 1
  | 2 => .compute 1
  | 3 => .arrive 1
  | 4 => .look 1
  | 5 => .compute 0
  | 6 => .arrive 0
  | 7 => .look 0
  | 8 => .compute 1
  | 9 => .arrive 1
  | 10 => .compute 0
  | 11 => .arrive 0
  | _ => .idle

/-- The separating run. -/
noncomputable def sepRun : Run := ⟨sepStart, sepEvents, fun _ => idAdv⟩

theorem origin_ne_east2 : origin ≠ east2 := by
  intro h
  have := congrArg (fun p : P => p 0) h
  simp [origin, east2] at this

theorem stopPoint_one (p D : P) : stopPoint p D 1 1 = D := by
  simp [stopPoint]

theorem midpoint_ne_origin : Plane.midpoint origin east2 ≠ origin := by
  intro h
  have := congrArg (fun p : P => p 0) h
  simp [Plane.midpoint, origin, east2] at this

theorem sep_gst (t : ℕ) : gst sepRun (t + 1) = gstep (gst sepRun t) idAdv (sepEvents t) :=
  gst_succ sepRun t

/-- **Gathered, then separated.**  In the separating run both robots are at the origin at time
`10`, and at time `12` robot `0` is at the midpoint of `(0,0)` and `(2,0)` while robot `1` is at
the origin. -/
theorem sep_gathered_then_apart :
    sepRun.pos 10 0 = origin ∧ sepRun.pos 10 1 = origin ∧
    sepRun.pos 12 0 = Plane.midpoint origin east2 ∧ sepRun.pos 12 1 = origin := by
  simp only [pos_eq]
  have h0 : gst sepRun 0 = ⟨fun i => if i = 0 then origin else east2, fun _ => black,
      fun _ => .idle⟩ := by
    rw [gst_zero]; rfl
  simp only [sep_gst, h0, sepEvents, gstep, Function.update_apply, outcome, rule, other, white,
    black, idAdv]
  simp [stopPoint, origin_ne_east2, origin_ne_east2.symm]
  exact ⟨rfl, rfl, rfl⟩

end MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync
