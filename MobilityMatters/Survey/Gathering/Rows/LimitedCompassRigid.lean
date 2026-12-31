module

public import MobilityMatters.Formalization.Bound.Gathering.LimitedCompassRigid
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Gathering.LimitedCompassSolves

@[expose] public section

/-!
# Gathering, variant `limited_compass_rigid`: the two audited rows (hub task 6083)

| source | Lean name | status |
|---|---|---|
| `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0`; the content over this model is [Flocchini2005Limited] Thm 4.2 (p. 166), see below | `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0` | PROVED (finite time, zero colours, every team) |
| survey optimality "colours tight, no colours" | `obligation_optimal_colours_limited_compass_rigid` | PROVED (the lower half `0 ≤ coloursAt` is trivial) |

* **Program** (`rigidAlgo`): the algorithm of [Flocchini2005Limited] §3 with `V = 1`
  (`LimitedCompassProgram.flDest`), read over the rigid model.
* **Proof** (`sim`): a rigid event run is an event run of the non-rigid model
  `model_limited_compass` in which the adversary never stops a robot (`travel = 1`): same events,
  same frames, same positions. The connectivity and stabilisation theorems of hub task 914 then
  apply to it.

**Declared deviations** (audit #859).
* This is not [Poudel2021TimeOptimal] Theorem 3 (p. 21: `O(D_E)` epochs, viewing range `√10`,
  square-connected starts). The generated row bounds no time (`Bound.finite`), and its starts are
  all the starts whose distance graph at radius 1 is connected. No epoch bound is proved here.
* The program is the one of [Flocchini2005Limited], not the one of [Poudel2021TimeOptimal].
-/

namespace MobilityMatters.Survey.Gathering.RowsLimitedCompassRigid

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane (P PlaneAdv stopPoint)
open MobilityMatters.Survey.Gathering.LimitedCompassProgram
open MobilityMatters.Survey.Gathering.LimitedCompassRun

noncomputable section

/-- The program of [Flocchini2005Limited] §3 over the rigid axes. -/
def rigidProg : PlaneUniformProgram axes_limited_compass_rigid where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), flDest v.own v.seen)

/-- The same program as an algorithm of the rigid model. -/
def rigidAlgo : model_limited_compass_rigid.Algo :=
  ⟨rigidProg, Compose.Parts.uniform_admissible parts_limited_compass_rigid
    axes_limited_compass_rigid goal_limited_compass_rigid rfl rigidProg⟩

/-! ## Rigid runs are non-rigid runs -/

/-- An event run of the program in the rigid model. -/
abbrev RRun (k : ℕ) (F : Multiset P) :=
  PlaneEventRun axes_limited_compass_rigid ((rigidProg.run k).at F)

/-- The adversary's choice with the same frames that never stops a robot. -/
def full {k : ℕ} (a : PlaneAdv k) : PlaneAdv k := ⟨a.frames, fun _ => 1⟩

theorem stopPoint_one (p D : P) (δ : ℝ) : stopPoint p D 1 δ = D := by
  unfold stopPoint
  exact dite_eq_left le_rfl

/-- Two conditionals with equivalent conditions are related when their branches are. -/
theorem ite_rel {α β : Type*} {R : α → β → Prop} {C C' : Prop} {_ : Decidable C} {_ : Decidable C'}
    (h : C ↔ C') {x x' : α} {y y' : β} (h1 : R x y) (h2 : R x' y') :
    R (if C then x else x') (if C' then y else y') := by
  by_cases hc : C
  · rw [ite_eq_left hc, ite_eq_left (h.1 hc)]; exact h1
  · rw [ite_eq_right hc, ite_eq_right (fun e => hc (h.2 e))]; exact h2

variable {k : ℕ} {F : Multiset P}

/-- A phase of the rigid system, read in the non-rigid one. -/
def liftPhase :
    Phase (PlaneAlgo.system axes_limited_compass_rigid ((rigidProg.run k).at F)) →
      Phase (PlaneAlgo.system axes_limited_compass ((flProg.run k).at F))
  | .idle => .idle
  | .looked a cf => .looked (full a) cf
  | .moving y => .moving y

/-- The non-rigid run with the same start, events and frames. -/
def lift (r : RRun k F) : Run k F where
  c₀ := r.c₀
  ev := r.ev
  adv := fun t => full (r.adv t)

/-- **The simulation**: the two runs have the same configurations and the same phases. -/
theorem sim (r : RRun k F) (t : ℕ) :
    ((lift r).state t).conf = (r.state t).conf ∧
      ∀ i, ((lift r).state t).phase i = liftPhase ((r.state t).phase i) := by
  induction t with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ t ih =>
    have key : ∀ (s : EState (PlaneAlgo.system axes_limited_compass_rigid
          ((rigidProg.run k).at F)) _)
        (s' : EState (PlaneAlgo.system axes_limited_compass ((flProg.run k).at F)) _)
        (a : PlaneAdv k) (e : Ev k P), s'.conf = s.conf →
        (∀ i, s'.phase i = liftPhase (s.phase i)) →
        (s'.run (PlaneAlgo.algorithm axes_limited_compass ((flProg.run k).at F))
          (planePaths axes_limited_compass ((flProg.run k).at F)) (full a) e).conf =
        (s.run (PlaneAlgo.algorithm axes_limited_compass_rigid ((rigidProg.run k).at F))
          (planePaths axes_limited_compass_rigid ((rigidProg.run k).at F)) a e).conf ∧
        ∀ i, (s'.run (PlaneAlgo.algorithm axes_limited_compass ((flProg.run k).at F))
          (planePaths axes_limited_compass ((flProg.run k).at F)) (full a) e).phase i =
          liftPhase ((s.run (PlaneAlgo.algorithm axes_limited_compass_rigid
            ((rigidProg.run k).at F))
            (planePaths axes_limited_compass_rigid ((rigidProg.run k).at F)) a e).phase i) := by
      rintro ⟨c, ph⟩ ⟨c', ph'⟩ a e hc hp
      obtain rfl : c' = c := hc
      obtain rfl : ph' = fun i => liftPhase (ph i) := funext hp
      have upd : ∀ (i : Fin k) (x : Phase _) (j : Fin k),
          Function.update (fun i => liftPhase (ph i)) i (liftPhase x) j =
            liftPhase (Function.update ph i x j) := by
        intro i x j
        by_cases h : j = i
        · subst h; simp only [Function.update_self]
        · simp only [Function.update_of_ne h]
      rcases e with _ | i | i | ⟨i, q⟩ | i
      · exact ⟨rfl, fun _ => rfl⟩
      · rcases h : ph i with _ | ⟨b, cf⟩ | y
        · simp only [EState.run, h]
          exact ⟨rfl, fun j => upd i (.looked a _) j⟩
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
      · rcases h : ph i with _ | ⟨b, cf⟩ | y
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          refine ⟨rfl, fun j => ?_⟩
          exact Eq.trans (congrArg (fun z : P => Function.update (fun i => liftPhase (ph i)) i
            (Phase.moving z) j) (stopPoint_one _ _ _)) (upd i (.moving _) j)
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
      · rcases h : ph i with _ | ⟨b, cf⟩ | y
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          exact ite_rel
            (R := fun (s' : EState (PlaneAlgo.system axes_limited_compass ((flProg.run k).at F)) _)
              (s : EState (PlaneAlgo.system axes_limited_compass_rigid ((rigidProg.run k).at F)) _) =>
              s'.conf = s.conf ∧ ∀ i, s'.phase i = liftPhase (s.phase i))
            Iff.rfl ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
      · rcases h : ph i with _ | ⟨b, cf⟩ | y
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          exact ⟨rfl, fun _ => rfl⟩
        · simp only [EState.run, h]
          exact ⟨rfl, fun j => upd i .idle j⟩
    exact key (r.state t) ((lift r).state t) (r.adv t) (r.ev t) ih.1 ih.2

theorem lift_posAt (r : RRun k F) (t : ℕ) : (lift r).posAt t = r.posAt t := by
  funext i
  exact congrArg (fun c => ((c i).1.1 : P)) (sim r t).1

theorem lift_fair (r : RRun k F) (h : r.Fair) : (lift r).Fair := by
  intro i T
  obtain ⟨t, ht, he, y, hy⟩ := h i T
  exact ⟨t, ht, he, y, by rw [(sim r t).2 i, hy]; rfl⟩

/-! ## The program solves every admitted instance -/

/-- [Flocchini2005Limited] Theorem 4.2 for rigid event runs. -/
theorem rigid_gathers (r : RRun k F)
    (hfr : parts_limited_compass_rigid.framesOkRun axes_limited_compass_rigid
      ((rigidProg.run k).at F) r.adv) (hf : r.Fair)
    (hstart : (MobilityMatters.Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected) :
    ∃ T p, ∀ t ≥ T, ∀ i, r.posAt t i = p := by
  have hfr' : FramesOK (lift r) := hfr
  have hf' := lift_fair r hf
  rw [← lift_posAt] at hstart
  obtain ⟨T, hx⟩ := horizontal_stabilizes (lift r) hfr' hf'
  obtain ⟨U, _, hu⟩ := vertical_stabilizes (lift r) hfr' hf' hx
  obtain ⟨p, hp⟩ := stationary_connected_gathers (lift r) hfr' hf' hu
    (visibility_connected (lift r) hfr' hf' hstart U)
  exact ⟨U, p, fun t ht i => by rw [← lift_posAt]; exact hp t ht i⟩

theorem rigid_solves (w : model_limited_compass_rigid.World) :
    model_limited_compass_rigid.Solves rigidAlgo w := by
  change (Compose.modelOf axes_limited_compass_rigid goal_limited_compass_rigid
      (parts_limited_compass_rigid.readings axes_limited_compass_rigid
        goal_limited_compass_rigid)).Solves
    (Compose.uniformRun axes_limited_compass_rigid goal_limited_compass_rigid
      (parts_limited_compass_rigid.readings axes_limited_compass_rigid goal_limited_compass_rigid)
      (parts_limited_compass_rigid.admitsIdle axes_limited_compass_rigid
        goal_limited_compass_rigid rfl)
      rigidAlgo () w.1.1) w
  have hrun : Compose.uniformRun axes_limited_compass_rigid goal_limited_compass_rigid
      (parts_limited_compass_rigid.readings axes_limited_compass_rigid goal_limited_compass_rigid)
      (parts_limited_compass_rigid.admitsIdle axes_limited_compass_rigid
        goal_limited_compass_rigid rfl)
      rigidAlgo () w.1.1 = ⟨w.1.1, rigidProg.run w.1.1, rigidAlgo.2 w.1.1 w.2.1⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left w.2.1
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (show (parts_limited_compass_rigid.readings axes_limited_compass_rigid
    goal_limited_compass_rigid).events from ⟨rfl, rfl⟩)]
  intro h r d hadm
  obtain ⟨hinit, hfr, hfault, hfair, -⟩ := Compose.Parts.eventAdmitted.core hadm
  have hz : d.crashed.ncard ≤ 0 := hfault.2
  have hno : d.crashed = ∅ := (Set.ncard_eq_zero hfault.1).mp (Nat.le_zero.mp hz)
  have hfair' : r.Fair := fun i T =>
    hfair i (by simp [hno]) (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hw := (Compose.Parts.wellFormed_iff parts_limited_compass_rigid axes_limited_compass_rigid
    goal_limited_compass_rigid w.1).mp w.2
  have hstart : (MobilityMatters.Survey.Scattering.visibilityGraph 1 w.1.2.start).Connected :=
    hw.2.2.2
  have hr0 : r.posAt 0 = w.1.2.start := by
    cases h
    funext i
    change ((r.c₀ i).1.1 : P) = _
    rw [hinit]
    rfl
  exact rigid_gathers r hfr hfair' (hr0 ▸ hstart)

/-! ## The rows -/

/-- **Row `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0`**: one program with no colour
gathers every team from every start whose distance graph at radius 1 is connected, in finite time
(compass, limited visibility, rigid moves, ASYNC). The witness of the class is two robots at one
point. -/
theorem obligation_Poudel2021TimeOptimal_limited_compass_rigid_0 :
    Claims.gathering.obligation_Poudel2021TimeOptimal_limited_compass_rigid_0_at_model := by
  refine ⟨rigidAlgo, 0,
    ⟨⟨⟨⟨2, ⟨fun _ => 0, 0⟩⟩, by change 2 ≤ 2; omega, trivial, ?_⟩,
      Compose.composeT_admits _ _ _ _, trivial⟩, ?_, trivial, trivial,
      fun w _ => rigid_solves w⟩⟩
  · exact Compose.connected_const (by norm_num) 1 (by norm_num) 0
  · intro w _
    exact le_of_eq rfl

/-- **Row `obligation_optimal_colours_limited_compass_rigid`**: colour complexity `0`. -/
theorem obligation_optimal_colours_limited_compass_rigid :
    Claims.gathering.obligation_optimal_colours_limited_compass_rigid_at_model :=
  ⟨obligation_Poudel2021TimeOptimal_limited_compass_rigid_0,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Gathering.RowsLimitedCompassRigid
