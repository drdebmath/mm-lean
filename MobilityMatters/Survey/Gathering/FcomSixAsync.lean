module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Variants.Gathering.TwoFcomRendezvous
public import MobilityMatters.Survey.Gathering.Models.TwoFcomRigid
public import Mathlib.Data.Int.Log

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# NS-FCOM-6-color of Masuzawa et al. in the event model of `two-fcom-rigid`

Source: [Masuzawa2026Disorientation] §6.3, Algorithm 7 and Theorem 10 (VD+FUD, rigid moves,
full ASYNC, FCOM with `Keep`, six colours `I, C₀, C₁, C₂, M, N`, from the designated colour `I`).
Design and invariant: `proof/gathering-fcom-alg2.md`.

This file gives the program (`program`, a `PlaneAlgo axes_two_fcom_rigid 2` that keeps its light
when it sees distance `0` or the colour `M`), its outcome in global coordinates (`compute_eq`:
the rule reads the distance in the robot's own unit, `σ * dist`, the other robot's colour, and
writes a destination that commutes with every frame), and the global transition system
`GS`/`gstep` that simulates the event runs of the model (`abs_run`).
-/

namespace MobilityMatters.Survey.Gathering.FcomSixAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## Colours and distance classes -/

/-- The designated initial colour `I`. -/
def cI : Fin 6 := 0
/-- The guard colour `M` (a committed move). -/
def cM : Fin 6 := 4
/-- The guard colour `N` (a stationary anchor). -/
def cN : Fin 6 := 5
/-- The phase colour `C j`. -/
def cC (j : ZMod 3) : Fin 6 := ⟨ZMod.val j + 1, by have := ZMod.val_lt j; omega⟩

/-- The phase index of a colour (meaningful for the phase colours). -/
def idx (c : Fin 6) : ZMod 3 := ((c.val + 2 : ℕ) : ZMod 3)

theorem idx_cC (j : ZMod 3) : idx (cC j) = j := by fin_cases j <;> rfl

theorem cC_inj {j k : ZMod 3} (h : cC j = cC k) : j = k := by
  rw [← idx_cC j, ← idx_cC k, h]

theorem cC_ne_cI (j : ZMod 3) : cC j ≠ cI := by fin_cases j <;> decide
theorem cC_ne_cM (j : ZMod 3) : cC j ≠ cM := by fin_cases j <;> decide
theorem cC_ne_cN (j : ZMod 3) : cC j ≠ cN := by fin_cases j <;> decide
theorem cM_ne_cI : cM ≠ cI := by decide
theorem cN_ne_cI : cN ≠ cI := by decide
theorem cN_ne_cM : cN ≠ cM := by decide

/-- Every colour is `I`, `M`, `N` or a phase colour. -/
theorem col_cases (c : Fin 6) : c = cI ∨ c = cM ∨ c = cN ∨ c = cC (idx c) := by
  fin_cases c <;> decide

/-- The **distance class** `κ(x) = ⌊log₂ x⌋ mod 3`. -/
noncomputable def kap (x : ℝ) : ZMod 3 := ((Int.log 2 x : ℤ) : ZMod 3)

theorem log_half {x : ℝ} (hx : 0 < x) : Int.log 2 (x / 2) = Int.log 2 x - 1 := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hx2 : 0 < x / 2 := by positivity
  have hlo : ((2 : ℕ) : ℝ) ^ (Int.log 2 x) ≤ x := Int.zpow_log_le_self h2 hx
  have hhi : x < ((2 : ℕ) : ℝ) ^ (Int.log 2 x + 1) := Int.lt_zpow_succ_log_self h2 x
  rw [h2'] at hlo hhi
  rw [zpow_add_one₀ two_ne_zero] at hhi
  have a1 : Int.log 2 x - 1 ≤ Int.log 2 (x / 2) := by
    rw [← Int.zpow_le_iff_le_log h2 hx2, h2', zpow_sub_one₀ two_ne_zero]
    linarith
  have a2 : Int.log 2 (x / 2) < Int.log 2 x - 1 + 1 := by
    rw [← Int.lt_zpow_iff_log_lt h2 hx2, sub_add_cancel, h2']
    linarith
  omega

/-- **Halving a distance decreases its class by one** (Lemma 1 of the source). -/
theorem kap_half {x : ℝ} (hx : 0 < x) : kap (x / 2) = kap x - 1 := by
  unfold kap
  rw [log_half hx]
  push_cast
  ring

/-! ## The rule -/

/-- The geometric action of the rule. -/
inductive Act where
  | stay : Act
  | half : Act
  | chase : Act
  deriving DecidableEq

/-- **The rule of NS-FCOM-6-color** (Algorithm 7): from the distance `d` measured in the robot's
own unit and the other robot's colour `c`, the colour to write and the action.  The colour is
ignored when the robot keeps its light (`keepR`). -/
noncomputable def rule (d : ℝ) (c : Fin 6) : Fin 6 × Act :=
  if d = 0 then (cM, .stay)
  else if c = cI then (cC (kap d), .stay)
  else if c = cM then (cM, .stay)
  else if c = cN then (cM, .chase)
  else if kap d - idx c = 0 then (cM, .half)
  else if kap d - idx c = 1 then (cM, .chase)
  else (cN, .stay)

/-- The robot **keeps** its light: distance `0`, or the other robot shows `M`. -/
noncomputable def keepR (d : ℝ) (c : Fin 6) : Bool := decide (d = 0) || decide (c = cM)

/-- The destination of an action. -/
noncomputable def toDest (own oth : P) : Act → P
  | .stay => own
  | .half => Plane.midpoint own oth
  | .chase => oth

/-! ## The program -/

/-- The view of an FCOM robot of a two-robot team with six colours. -/
abbrev View6 := planeView .none .others 6 2

/-- The other robot's position and colour in the view. -/
noncomputable def otherSeen (v : View6) : P × Fin 6 :=
  if h : v.othersLights.Nonempty then Classical.choose h else (v.own, cI)

/-- The local distance to the other robot. -/
noncomputable def vdist (v : View6) : ℝ := dist v.own (otherSeen v).1

/-- **NS-FCOM-6-color as a program of `two-fcom-rigid`**: six colours, every robot starts with
`I`; the *Compute* writes the colour of `rule` (or keeps its light, `keep`) and the local
destination of the action. -/
noncomputable def program : PlaneAlgo axes_two_fcom_rigid 2 where
  c := 6
  init := fun _ => false
  initLight := cI
  compute := fun v =>
    (fun _ => false, (rule (vdist v) (otherSeen v).2).1,
      toDest v.own (otherSeen v).1 (rule (vdist v) (otherSeen v).2).2)
  keep := fun v => keepR (vdist v) (otherSeen v).2

theorem program_admissible : LightConstraint parts_two_fcom_rigid.memory.access (PlaneAlgo.system axes_two_fcom_rigid program) ∧
    parts_two_fcom_rigid.algorithm.holds program ∧ TeamOk goal_two_fcom_rigid.team 2 := by
  refine ⟨planeLightSystem_fcom _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · exact rfl

/-! ## The actual view and the outcome in global coordinates -/

/-- The system of the program. -/
noncomputable abbrev Sys := PlaneAlgo.system axes_two_fcom_rigid program
/-- The engine's algorithm of the program. -/
noncomputable abbrev Alg := PlaneAlgo.algorithm axes_two_fcom_rigid program
/-- The segments of the plane, with `Keep`. -/
noncomputable abbrev Pth := planePaths axes_two_fcom_rigid program
/-- A state of an event run. -/
abbrev St := EState Sys (planeState axes_two_fcom_rigid.memory)
/-- An event run. -/
abbrev Run := ERun Sys Alg Pth

/-- A snapshot in global coordinates: positions and colours. -/
abbrev CF := Fin 2 → P × Fin 6

/-- The actual view of robot `i`. -/
noncomputable def actualView (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) : View6 :=
  planeSnapshot.view .others
    ((planeLightSystem 2 .none .unlimited .rigid .others 6).look adv cfg i)

theorem actual_own (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) :
    (actualView adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := rfl

theorem actual_othersLights (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) :
    (actualView adv cfg i).othersLights =
      {((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} := by
  ext q
  change q ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [visibleColoredRobots, Multiset.mem_map, Finset.mem_val, visibleRobots,
    Finset.mem_filter, Finset.mem_univ, Visibility.Sees, SeesUnlimited, and_true, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases eq_or_eq_other i j with rfl | rfl
    · exact absurd rfl hj
    · exact h.symm
  · intro h
    exact ⟨other i, other_ne i, h.symm⟩

theorem otherSeen_actual (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) :
    otherSeen (actualView adv cfg i) =
      ((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2) := by
  have hne : (actualView adv cfg i).othersLights.Nonempty := by
    rw [actual_othersLights]
    exact Finset.singleton_nonempty _
  have hmem : Classical.choose hne ∈
      ({((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} : Finset (P × Fin 6)) :=
    Eq.mp (congrArg (fun s => Classical.choose hne ∈ s) (actual_othersLights adv cfg i))
      (Classical.choose_spec hne)
  unfold otherSeen
  rw [dite_eq_left hne]
  exact Finset.mem_singleton.mp hmem

/-- A frame scales every distance by its unit. -/
theorem dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- The destination of an action commutes with every frame. -/
theorem toGlobal_toDest (F : Frame) (p q : P) (a : Act) :
    F.toGlobal (toDest (F.toLocal p) (F.toLocal q) a) = toDest p q a := by
  cases a
  · exact Frame.toGlobal_toLocal _ _
  · exact Frame.toLocal_toGlobal_midpoint _ _ _
  · exact Frame.toGlobal_toLocal _ _

/-- The distance robot `i` measures on the snapshot `cf` with the unit `σ`. -/
noncomputable def gd (σ : ℝ) (cf : CF) (i : Fin 2) : ℝ := σ * dist (cf i).1 (cf (other i)).1

/-- The destination of robot `i` on the snapshot `cf` with the unit `σ`, in global coordinates. -/
noncomputable def gdest (σ : ℝ) (cf : CF) (i : Fin 2) : P :=
  toDest (cf i).1 (cf (other i)).1 (rule (gd σ cf i) (cf (other i)).2).2

/-- The colour robot `i`, showing `old`, leaves after its *Compute* on the snapshot `cf`. -/
noncomputable def gcol (σ : ℝ) (cf : CF) (i : Fin 2) (old : Fin 6) : Fin 6 :=
  if keepR (gd σ cf i) (cf (other i)).2 then old else (rule (gd σ cf i) (cf (other i)).2).1

theorem vdist_actual (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) :
    vdist (actualView adv cfg i) = gd ((adv.frames i).scale) cfg i := by
  simp only [vdist, otherSeen_actual, actual_own, gd, dist_toLocal]

/-- **The *Compute* of the program in global coordinates**: the light the event model leaves
is `gcol`, and the target of the (rigid) move is `gdest`. -/
theorem compute_eq (a : PlaneAdv 2) (cf : CF) (st : planeState axes_two_fcom_rigid.memory)
    (old : Fin 6) (i : Fin 2) :
    Pth.write (Sys.look a cf i) old (Alg.compute st (Sys.look a cf i)).2.1 =
      gcol ((a.frames i).scale) cf i old ∧
    Sys.move a cf i (Alg.compute st (Sys.look a cf i)).2.2 = gdest ((a.frames i).scale) cf i := by
  have hv : planeSnapshot.view (axes_two_fcom_rigid.memory.access) (Sys.look a cf i) =
      actualView a cf i := rfl
  constructor
  · show (if axes_two_fcom_rigid.keepLight &&
        program.keep (planeSnapshot.view (axes_two_fcom_rigid.memory.access) (Sys.look a cf i))
        then old else (program.compute
          (planeSnapshot.view (axes_two_fcom_rigid.memory.access) (Sys.look a cf i))).2.1) = _
    rw [hv]
    simp only [program, vdist_actual, otherSeen_actual, gcol]
    rfl
  · show (a.frames i).toGlobal (program.compute
        (planeSnapshot.view (axes_two_fcom_rigid.memory.access) (Sys.look a cf i))).2.2 = _
    rw [hv]
    simp only [program, vdist_actual, otherSeen_actual, actual_own, gdest]
    exact toGlobal_toDest _ _ _ _

/-! ## The global transition system -/

/-- The global phase of a robot: waiting, holding a snapshot (with the unit of the frame of its
*Look*), or moving to a target. -/
inductive GPh where
  | idle : GPh
  | looked (σ : ℝ) (cf : CF) : GPh
  | moving (y : P) : GPh

/-- The global state: positions, colours and phases. -/
structure GS where
  pos : Fin 2 → P
  col : Fin 2 → Fin 6
  ph : Fin 2 → GPh

/-- The global effect of an event (rigid moves: the target is the destination). -/
noncomputable def gstep (g : GS) (adv : PlaneAdv 2) : Ev 2 P → GS
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked ((adv.frames i).scale)
        (fun j => (g.pos j, g.col j))) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked σ cf =>
      { g with col := Function.update g.col i (gcol σ cf i (g.col i))
               ph := Function.update g.ph i (.moving (gdest σ cf i)) }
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

/-- The position of robot `i`. -/
def pos (s : St) (i : Fin 2) : P := (s.conf i).1.1
/-- The colour of robot `i`. -/
def col (s : St) (i : Fin 2) : Fin 6 := (s.conf i).1.2

/-- The global phase of a phase of the event model. -/
def absPh (i : Fin 2) : Phase Sys → GPh
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv 2 from a).frames i).scale cf
  | .moving y => .moving y

/-- The global state of a state of the event model. -/
def abs (s : St) : GS := ⟨pos s, col s, fun i => absPh i (s.phase i)⟩

theorem update_same_eq {α : Type*} (f : Fin 2 → α) (i : Fin 2) :
    Function.update f i (f i) = f := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem run_look_idle (s : St) (adv : Sys.Adv) (i : Fin 2) (h : s.phase i = .idle) :
    s.run Alg Pth adv (.look i) =
      { s with phase := Function.update s.phase i (.looked adv s.seen) } := by
  simp only [EState.run, h]

theorem run_look_not_idle (s : St) (adv : Sys.Adv) (i : Fin 2) (h : s.phase i ≠ .idle) :
    s.run Alg Pth adv (.look i) = s := by
  cases hph : s.phase i <;> simp_all [EState.run]

theorem run_compute_looked (s : St) (adv : Sys.Adv) (i : Fin 2) (a : PlaneAdv 2)
    (cf : CF) (h : s.phase i = .looked a cf) :
    s.run Alg Pth adv (.compute i) =
      { conf := Function.update s.conf i
          ((pos s i, gcol ((a.frames i).scale) cf i (col s i)), fun _ => false)
        phase := Function.update s.phase i (.moving (gdest ((a.frames i).scale) cf i)) } := by
  simp only [EState.run, h]
  have hc := compute_eq a cf (s.conf i).2 (s.conf i).1.2 i
  rw [hc.1, hc.2]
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

theorem pos_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom_rigid.memory) (ph : Fin 2 → Phase Sys) :
    pos ⟨Function.update s.conf i v, ph⟩ = Function.update (pos s) i (show P from v.1.1) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (pos s) i (show P from v.1.1) j
  simp only [pos] at h2 ⊢
  rw [h1, h2]
  by_cases h : j = i <;> simp [h] <;> rfl

theorem col_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom_rigid.memory) (ph : Fin 2 → Phase Sys) :
    col ⟨Function.update s.conf i v, ph⟩ = Function.update (col s) i (show Fin 6 from v.1.2) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (col s) i (show Fin 6 from v.1.2) j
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
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom_rigid.memory) (x : Phase Sys) :
    abs ⟨Function.update s.conf i v, Function.update s.phase i x⟩ =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 6 from v.1.2),
        Function.update (abs s).ph i (absPh i x)⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd, ph_upd]

theorem abs_upd_conf (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom_rigid.memory) :
    abs ⟨Function.update s.conf i v, s.phase⟩ =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 6 from v.1.2),
        (abs s).ph⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd]

theorem abs_upd_phase (s : St) (i : Fin 2) (x : Phase Sys) :
    abs ⟨s.conf, Function.update s.phase i x⟩ =
      ⟨pos s, col s, Function.update (abs s).ph i (absPh i x)⟩ := by
  simp only [abs]
  rw [ph_upd]
  rfl

/-- **The event model of the program is simulated by the global transition system.** -/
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

end MobilityMatters.Survey.Gathering.FcomSixAsync
