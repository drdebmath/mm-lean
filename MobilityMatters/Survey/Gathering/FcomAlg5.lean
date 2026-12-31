module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Variants.Gathering.TwoFcomRendezvous
public import MobilityMatters.Survey.Gathering.Models.TwoFcom

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# Algorithm 5 of Flocchini et al. in the event model of `two-fcom`

Source: [Flocchini2016Constant], Algorithm 5 and Theorem 19 (non-rigid ASYNC, δ known, three
externally visible colours `Start`, `Ready`, `Come`, with `terminate` at line 20).  Design and
invariant: `proof/gathering-fcom-alg5.md`.

This file gives the program (`program`, a `PlaneAlgo axes_two_fcom 2` that terminates when it
sees `Come` at distance `0`), its outcome in global coordinates (`compute_eq`: every destination
is `own + λ (other - own)`, which commutes with every frame, and the move stops at
`stopPoint … τ 1`), and the global transition system `GS`/`gstep` with a *terminated* flag that
simulates the admitted event runs (`gst_succ`: a terminated robot has no event).
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## Colours and the rule -/

/-- `Start`. -/
def cS : Fin 3 := 0
/-- `Ready`. -/
def cR : Fin 3 := 1
/-- `Come`. -/
def cC : Fin 3 := 2

theorem col_cases (c : Fin 3) : c = cS ∨ c = cR ∨ c = cC := by fin_cases c <;> decide

/-- The coefficient `λ` of the destination `own + λ (other - own)` (Algorithm 5, `δ = 1`). -/
noncomputable def lam (d : ℝ) (c : Fin 3) : ℝ :=
  if c = cS then (if d = 0 then 0 else if d ≤ 1 then -(1 / (2 * d)) else if 2 < d then 1 / (2 * d)
    else 0)
  else if c = cR then (if 1 < d ∧ d ≤ 2 then 1 / 2 else 0)
  else (if d = 0 then 0 else 1)

/-- The colour Algorithm 5 writes. -/
noncomputable def newCol (d : ℝ) (c : Fin 3) : Fin 3 :=
  if c = cS then (if d = 0 then cC else if d ≤ 1 then cS else if 2 < d then cS else cR)
  else if c = cR then cC
  else (if d = 0 then cC else cR)

/-- Line 20: terminate when the other robot shows `Come` at distance `0`. -/
noncomputable def haltR (d : ℝ) (c : Fin 3) : Bool := decide (c = cC) && decide (d = 0)

/-! ## The program -/

/-- The view of an FCOM robot of a two-robot team with three colours. -/
abbrev View3 := planeView .none .others 3 2

/-- The other robot's position and colour in the view. -/
noncomputable def otherSeen (v : View3) : P × Fin 3 :=
  if h : v.othersLights.Nonempty then Classical.choose h else (v.own, cS)

/-- The local distance to the other robot. -/
noncomputable def vdist (v : View3) : ℝ := dist v.own (otherSeen v).1

/-- **Algorithm 5 as a program of `two-fcom`**: three colours, every robot starts with `Start`;
it terminates when it sees `Come` at distance `0`. -/
noncomputable def program : PlaneAlgo axes_two_fcom 2 where
  c := 3
  init := fun _ => false
  initLight := cS
  compute := fun v =>
    (fun _ => false, newCol (vdist v) (otherSeen v).2,
      v.own + lam (vdist v) (otherSeen v).2 • ((otherSeen v).1 - v.own))
  halt := fun v => haltR (vdist v) (otherSeen v).2

theorem program_admissible : LightConstraint parts_two_fcom.memory.access (PlaneAlgo.system axes_two_fcom program) ∧
    parts_two_fcom.algorithm.holds program ∧ TeamOk goal_two_fcom.team 2 := by
  refine ⟨planeLightSystem_fcom _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · exact rfl

/-! ## The actual view and the outcome in global coordinates -/

/-- The system of the program. -/
noncomputable abbrev Sys := PlaneAlgo.system axes_two_fcom program
/-- The engine's algorithm of the program. -/
noncomputable abbrev Alg := PlaneAlgo.algorithm axes_two_fcom program
/-- The segments of the plane. -/
noncomputable abbrev Pth := planePaths axes_two_fcom program
/-- A state of an event run. -/
abbrev St := EState Sys (planeState axes_two_fcom.memory)
/-- An event run. -/
abbrev Run := ERun Sys Alg Pth

/-- A snapshot in global coordinates: positions and colours. -/
abbrev CF := Fin 2 → P × Fin 3

/-- The actual view of robot `i`. -/
noncomputable def actualView (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) : View3 :=
  planeSnapshot.view .others
    ((planeLightSystem 2 .none .unlimited (.nonRigid 1) .others 3).look adv cfg i)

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
      ({((adv.frames i).toLocal (cfg (other i)).1, (cfg (other i)).2)} : Finset (P × Fin 3)) :=
    Eq.mp (congrArg (fun s => Classical.choose hne ∈ s) (actual_othersLights adv cfg i))
      (Classical.choose_spec hne)
  unfold otherSeen
  rw [dite_eq_left hne]
  exact Finset.mem_singleton.mp hmem

/-- A frame scales every distance by its unit. -/
theorem dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- A frame maps the points of the line through two points to the same points of the line
through their images. -/
theorem toGlobal_line (F : Frame) (x y : P) (l : ℝ) :
    F.toGlobal (F.toLocal x + l • (F.toLocal y - F.toLocal x)) = x + l • (y - x) := by
  have h : F.toLocal x + l • (F.toLocal y - F.toLocal x) = F.toLocal (x + l • (y - x)) := by
    apply WithLp.ofLp_injective
    simp only [Frame.toLocal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      WithLp.ofLp_toLp]
    rw [show x.ofLp + l • (y.ofLp - x.ofLp) - F.origin.ofLp =
      (x.ofLp - F.origin.ofLp) + l • ((y.ofLp - F.origin.ofLp) - (x.ofLp - F.origin.ofLp))
      by abel]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    module
  rw [h, Frame.toGlobal_toLocal]

/-- The distance robot `i` measures on the snapshot `cf` with the unit `σ`. -/
noncomputable def gd (σ : ℝ) (cf : CF) (i : Fin 2) : ℝ := σ * dist (cf i).1 (cf (other i)).1

/-- The destination of robot `i` on the snapshot `cf`, in global coordinates. -/
noncomputable def gdest (σ : ℝ) (cf : CF) (i : Fin 2) : P :=
  (cf i).1 + lam (gd σ cf i) (cf (other i)).2 • ((cf (other i)).1 - (cf i).1)

/-- The colour robot `i` writes on the snapshot `cf`. -/
noncomputable def gcol (σ : ℝ) (cf : CF) (i : Fin 2) : Fin 3 :=
  newCol (gd σ cf i) (cf (other i)).2

/-- Robot `i` terminates on the snapshot `cf`. -/
def ghalt (σ : ℝ) (cf : CF) (i : Fin 2) : Prop := (cf (other i)).2 = cC ∧ gd σ cf i = 0

theorem vdist_actual (adv : PlaneAdv 2) (cfg : CF) (i : Fin 2) :
    vdist (actualView adv cfg i) = gd ((adv.frames i).scale) cfg i := by
  simp only [vdist, otherSeen_actual, actual_own, gd, dist_toLocal]

/-- **The *Compute* of the program in global coordinates**: the colour is `gcol`, the target of
the (non-rigid) move is the stopping point towards `gdest`, and the program terminates exactly
under `ghalt`. -/
theorem compute_eq (a : PlaneAdv 2) (cf : CF) (st : planeState axes_two_fcom.memory)
    (old : Fin 3) (i : Fin 2) :
    Pth.write (Sys.look a cf i) old (Alg.compute st (Sys.look a cf i)).2.1 =
      gcol ((a.frames i).scale) cf i ∧
    Sys.move a cf i (Alg.compute st (Sys.look a cf i)).2.2 =
      stopPoint (cf i).1 (gdest ((a.frames i).scale) cf i) (a.travel i) 1 ∧
    (program.halt (planeSnapshot.view (axes_two_fcom.memory.access) (Sys.look a cf i)) = true ↔
      ghalt ((a.frames i).scale) cf i) := by
  have hv : planeSnapshot.view (axes_two_fcom.memory.access) (Sys.look a cf i) =
      actualView a cf i := rfl
  refine ⟨?_, ?_, ?_⟩
  · show (if axes_two_fcom.keepLight &&
        program.keep (planeSnapshot.view (axes_two_fcom.memory.access) (Sys.look a cf i))
        then old else (program.compute
          (planeSnapshot.view (axes_two_fcom.memory.access) (Sys.look a cf i))).2.1) = _
    rw [hv]
    simp only [program, vdist_actual, otherSeen_actual, gcol]
    rfl
  · show stopPoint (cf i).1 ((a.frames i).toGlobal (program.compute
        (planeSnapshot.view (axes_two_fcom.memory.access) (Sys.look a cf i))).2.2) (a.travel i) 1 = _
    rw [hv]
    simp only [program, vdist_actual, otherSeen_actual, actual_own, gdest]
    rw [toGlobal_line]
  · rw [hv]
    simp only [program, vdist_actual, otherSeen_actual, haltR, ghalt, Bool.and_eq_true,
      decide_eq_true_eq]

/-! ## The global transition system, with terminated robots -/

/-- The global phase of a robot: waiting, holding a snapshot (with the unit of the frame and the
travel the adversary chose at its *Look*), or moving to a target. -/
inductive GPh where
  | idle : GPh
  | looked (σ τ : ℝ) (cf : CF) : GPh
  | moving (y : P) : GPh

/-- The global state: positions, colours, phases, and the robots that have terminated. -/
structure GS where
  pos : Fin 2 → P
  col : Fin 2 → Fin 3
  ph : Fin 2 → GPh
  hal : Fin 2 → Prop

/-- The global effect of an event, ignoring terminated robots. -/
noncomputable def gstep0 (g : GS) (adv : PlaneAdv 2) : Ev 2 P → GS
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked ((adv.frames i).scale) (adv.travel i)
        (fun j => (g.pos j, g.col j))) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked σ τ cf =>
      { g with col := Function.update g.col i (gcol σ cf i)
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 (gdest σ cf i) τ 1))
               hal := Function.update g.hal i (g.hal i ∨ ghalt σ cf i) }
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

/-- The global effect of an event: an event of a terminated robot does nothing (it does not
occur in an admitted run). -/
noncomputable def gstep (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) : GS :=
  if ∃ i, ev.robot = some i ∧ g.hal i then g else gstep0 g adv ev

/-- The position of robot `i`. -/
def pos (s : St) (i : Fin 2) : P := (s.conf i).1.1
/-- The colour of robot `i`. -/
def col (s : St) (i : Fin 2) : Fin 3 := (s.conf i).1.2

/-- The global phase of a phase of the event model. -/
def absPh (i : Fin 2) : Phase Sys → GPh
  | .idle => .idle
  | .looked a cf => .looked ((show PlaneAdv 2 from a).frames i).scale
      ((show PlaneAdv 2 from a).travel i) cf
  | .moving y => .moving y

/-- The global state of a state of the event model, with given terminated robots. -/
def abs (s : St) (h : Fin 2 → Prop) : GS := ⟨pos s, col s, fun i => absPh i (s.phase i), h⟩

theorem update_same_eq {α : Type*} (f : Fin 2 → α) (i : Fin 2) :
    Function.update f i (f i) = f := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem pos_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom.memory) (ph : Fin 2 → Phase Sys) :
    pos ⟨Function.update s.conf i v, ph⟩ = Function.update (pos s) i (show P from v.1.1) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (pos s) i (show P from v.1.1) j
  simp only [pos] at h2 ⊢
  rw [h1, h2]
  by_cases h : j = i <;> simp [h] <;> rfl

theorem col_upd (s : St) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom.memory) (ph : Fin 2 → Phase Sys) :
    col ⟨Function.update s.conf i v, ph⟩ = Function.update (col s) i (show Fin 3 from v.1.2) := by
  funext j
  have h1 := Function.update_apply s.conf i v j
  have h2 := Function.update_apply (col s) i (show Fin 3 from v.1.2) j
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

theorem abs_upd (s : St) (h : Fin 2 → Prop) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom.memory) (x : Phase Sys) :
    abs ⟨Function.update s.conf i v, Function.update s.phase i x⟩ h =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 3 from v.1.2),
        Function.update (abs s h).ph i (absPh i x), h⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd, ph_upd]

theorem abs_upd_conf (s : St) (h : Fin 2 → Prop) (i : Fin 2)
    (v : (Sys.Pos × Sys.Light) × planeState axes_two_fcom.memory) :
    abs ⟨Function.update s.conf i v, s.phase⟩ h =
      ⟨Function.update (pos s) i (show P from v.1.1), Function.update (col s) i (show Fin 3 from v.1.2),
        (abs s h).ph, h⟩ := by
  simp only [abs]
  rw [pos_upd, col_upd]

theorem abs_upd_phase (s : St) (h : Fin 2 → Prop) (i : Fin 2) (x : Phase Sys) :
    abs ⟨s.conf, Function.update s.phase i x⟩ h =
      ⟨pos s, col s, Function.update (abs s h).ph i (absPh i x), h⟩ := by
  simp only [abs]
  rw [ph_upd]
  rfl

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
          ((pos s i, gcol ((a.frames i).scale) cf i), fun _ => false)
        phase := Function.update s.phase i
          (.moving (stopPoint (cf i).1 (gdest ((a.frames i).scale) cf i) (a.travel i) 1)) } := by
  simp only [EState.run, h]
  have hc := compute_eq a cf (s.conf i).2 (s.conf i).1.2 i
  rw [hc.1, hc.2.1]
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

/-- The terminated robots after an event: those before, and the robot whose *Compute* is
terminating. -/
def halAfter (s : St) (h : Fin 2 → Prop) (ev : Ev 2 Sys.Pos) : Fin 2 → Prop :=
  fun i => h i ∨ (ev = .compute i ∧ ∃ a cf, s.phase i = .looked a cf ∧
    ghalt ((show PlaneAdv 2 from a).frames i).scale cf i)

theorem halAfter_not_compute (s : St) (h : Fin 2 → Prop) (ev : Ev 2 Sys.Pos)
    (hev : ∀ i, ev ≠ .compute i) : halAfter s h ev = h := by
  funext j; simp [halAfter, hev j]

/-- **The event model of the program is simulated by `gstep0`**, the terminated robots being
updated at a terminating *Compute*. -/
theorem abs_run (s : St) (h : Fin 2 → Prop) (adv : Sys.Adv) (ev : Ev 2 Sys.Pos) :
    abs (s.run Alg Pth adv ev) (halAfter s h ev) = gstep0 (abs s h) adv ev := by
  have hph' : ∀ i, (abs s h).ph i = absPh i (s.phase i) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rw [halAfter_not_compute _ _ _ (fun j => by simp)]; rfl
  · rw [halAfter_not_compute _ _ _ (fun j => by simp)]
    cases hph : s.phase i with
    | idle =>
      rw [run_look_idle s adv i hph]
      simp only [gstep0, hph', hph, absPh]
      rw [abs_upd_phase]
      rfl
    | looked a cf =>
      rw [run_look_not_idle s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]
    | moving y =>
      rw [run_look_not_idle s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]
  · cases hph : s.phase i with
    | looked a cf =>
      rw [run_compute_looked s adv i a cf hph]
      simp only [gstep0, hph', hph, absPh]
      rw [abs_upd]
      have hp : Function.update (pos s) i (pos s i) = pos s := update_same_eq _ _
      simp only at hp ⊢
      rw [hp]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, halAfter]
        apply propext
        constructor
        · rintro (h1 | ⟨-, a', cf', h2, h3⟩)
          · exact Or.inl h1
          · rw [hph] at h2; simp only [Phase.looked.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
            exact Or.inr h3
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr ⟨trivial, a, cf, hph, h1⟩
      · simp only [Function.update_of_ne hj, halAfter]
        apply propext
        constructor
        · rintro (h1 | ⟨h2, -⟩)
          · exact h1
          · exact absurd (by injection h2 with h2; exact h2.symm) hj
        · exact Or.inl
    | idle =>
      rw [run_compute_not_looked s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]
      congr 1; funext j; simp only [halAfter]; apply propext; constructor
      · rintro (h1 | ⟨h0, a, cf, h2, -⟩)
        · exact h1
        · have : j = i := by injection h0 with h0; exact h0.symm
          subst this; rw [hph] at h2; cases h2
      · exact Or.inl
    | moving y =>
      rw [run_compute_not_looked s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]
      congr 1; funext j; simp only [halAfter]; apply propext; constructor
      · rintro (h1 | ⟨h0, a, cf, h2, -⟩)
        · exact h1
        · have : j = i := by injection h0 with h0; exact h0.symm
          subst this; rw [hph] at h2; cases h2
      · exact Or.inl
  · rw [halAfter_not_compute _ _ _ (fun j => by simp)]
    cases hph : s.phase i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (pos s i) y
      · rw [run_progress_moving s adv i q y hph hq]
        simp only [gstep0, hph', hph, absPh]
        split
        · rw [abs_upd_conf]
          have hc : Function.update (col s) i (col s i) = col s := update_same_eq _ _
          simp only at hc ⊢
          rw [hc]
          rfl
        · next hn => exact absurd hq hn
      · rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h'; exact hq)]
        simp only [gstep0, hph', hph, absPh]
        split
        · next hp => exact absurd hp hq
        · rfl
    | idle =>
      rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h')]
      simp only [gstep0, hph', hph, absPh]
    | looked a cf =>
      rw [run_progress_other s adv i q (fun y' h' => by rw [hph] at h'; cases h')]
      simp only [gstep0, hph', hph, absPh]
  · rw [halAfter_not_compute _ _ _ (fun j => by simp)]
    cases hph : s.phase i with
    | moving y =>
      rw [run_arrive_moving s adv i y hph]
      simp only [gstep0, hph', hph, absPh]
      rw [abs_upd]
      have hc : Function.update (col s) i (col s i) = col s := update_same_eq _ _
      simp only at hc ⊢
      rw [hc]
      rfl
    | idle =>
      rw [run_arrive_not_moving s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]
    | looked a cf =>
      rw [run_arrive_not_moving s adv i (by simp [hph])]
      simp only [gstep0, hph', hph, absPh]

/-! ## Runs -/

/-- Robot `i` terminates at time `t` (`PlaneEventRun.HaltsAt`). -/
def HaltsAt (r : Run) (t : ℕ) (i : Fin 2) : Prop :=
  PlaneEventRun.HaltsAt (axes := axes_two_fcom) (alg := program) r t i

/-- Robot `i` has terminated before time `t`. -/
def haltedBefore (r : Run) (t : ℕ) (i : Fin 2) : Prop := ∃ t' < t, HaltsAt r t' i

/-- The global state of a run at time `t`. -/
noncomputable def gst (r : Run) (t : ℕ) : GS := abs (r.state t) (haltedBefore r t)

theorem haltsAt_iff (r : Run) (t : ℕ) (i : Fin 2) :
    HaltsAt r t i ↔ r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf ∧
      ghalt ((show PlaneAdv 2 from a).frames i).scale cf i := by
  unfold HaltsAt PlaneEventRun.HaltsAt
  constructor
  · rintro ⟨-, he, a, cf, hph, hh⟩
    exact ⟨he, a, cf, hph, (compute_eq a cf (fun _ => false) cS i).2.2.1 hh⟩
  · rintro ⟨he, a, cf, hph, hh⟩
    exact ⟨rfl, he, a, cf, hph, (compute_eq a cf (fun _ => false) cS i).2.2.2 hh⟩

theorem haltedBefore_succ (r : Run) (t : ℕ) :
    haltedBefore r (t + 1) = halAfter (r.state t) (haltedBefore r t) (r.ev t) := by
  funext i
  apply propext
  unfold haltedBefore halAfter
  constructor
  · rintro ⟨t', ht', hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | rfl
    · exact Or.inl ⟨t', h, hh⟩
    · exact Or.inr ((haltsAt_iff r t' i).1 hh)
  · rintro (⟨t', ht', hh⟩ | hh)
    · exact ⟨t', by omega, hh⟩
    · exact ⟨t, by omega, (haltsAt_iff r t i).2 hh⟩

/-- No event of a robot after its terminating *Compute* (admission). -/
def NoEvAfterHalt (r : Run) : Prop := ∀ i t, HaltsAt r t i → ∀ t' > t, (r.ev t').robot ≠ some i

/-- **The admitted event runs are simulated by `gstep`.** -/
theorem gst_succ (r : Run) (hN : NoEvAfterHalt r) (t : ℕ) :
    gst r (t + 1) = gstep (gst r t) (r.adv t) (r.ev t) := by
  unfold gst gstep
  rw [if_neg, haltedBefore_succ]
  · exact abs_run _ _ _ _
  · rintro ⟨i, hi, t', ht', hh⟩
    exact hN i t' hh t ht' hi

theorem gst_zero (r : Run) : gst r 0 = ⟨fun i => (r.c₀ i).1.1, fun i => (r.c₀ i).1.2,
    fun _ => .idle, fun _ => False⟩ := by
  unfold gst haltedBefore abs
  congr 1
  funext i
  simp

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

/-- **Fairness with termination**: a robot that never terminates completes infinitely many
cycles; so after every time it has terminated, or completes a cycle. -/
theorem fair_or_halted (r : Run)
    (hF : ∀ i, ¬ PlaneEventRun.Halts (axes := axes_two_fcom) (alg := program) r i → ∀ T, ∃ t ≥ T, r.Completes t i) (i : Fin 2) (T : ℕ) :
    (∃ t, (gst r t).hal i) ∨ ∃ t ≥ T, r.Completes t i := by
  by_cases hh : PlaneEventRun.Halts (axes := axes_two_fcom) (alg := program) r i
  · obtain ⟨t, ht⟩ := hh
    exact Or.inl ⟨t + 1, ⟨t, by omega, ht⟩⟩
  · exact Or.inr (hF i hh T)

/-- Terminated robots stay terminated. -/
theorem hal_mono (r : Run) {t t' : ℕ} (h : t ≤ t') {i : Fin 2} (hi : (gst r t).hal i) :
    (gst r t').hal i := by
  obtain ⟨t₀, ht₀, hh⟩ := hi
  exact ⟨t₀, by omega, hh⟩

end MobilityMatters.Survey.Gathering.FcomAlg5
