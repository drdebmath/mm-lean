module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# Erasing the unique colour of a full-light plane algorithm

Without multiplicity detection, a view in which all robots have the same colour
is obtained by painting every occupied position with that colour.  The coloured
view is anonymous and includes the observing robot, just as the ordinary view
does.  Thus erasing a full-light algorithm's unique colour preserves its actual
destinations and commutes with every round, for arbitrary visibility, frames,
activation sets, and movement rules.  The incoming internal state is ignored by
the definition of `PlaneAlgo.algorithm`; no state-blindness premise is needed.
-/

namespace MobilityMatters.Survey.Gathering.OneColourErasure

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- The unique colour when the algorithm has exactly one colour. -/
def uniqueColour {c : ℕ} (hc : c = 1) : Fin c := ⟨0, by omega⟩

theorem colour_eq_unique {c : ℕ} (hc : c = 1) (l : Fin c) :
    l = uniqueColour hc := by
  apply Fin.ext
  have := l.isLt
  simp only [uniqueColour]
  omega

/-- Paint each occupied point, including the observing robot's point. -/
noncomputable def paintView {c k : ℕ} (hc : c = 1) (v : View .none) :
    LightView .none (Fin c) k where
  own := v.own
  seen := v.seen
  ownLight := some (uniqueColour hc)
  othersLights := v.seen.image fun p => (p, uniqueColour hc)

/-- Every actual one-colour full-light view is exactly the painted ordinary
view.  In particular, coincident robots reveal no additional information. -/
theorem actual_view_eq_paint {c k : ℕ} (hc : c = 1)
    (vis : Visibility) (mv : Movement) (adv : PlaneAdv k)
    (cfg : Fin k → P × Fin c) (i : Fin k) :
    planeSnapshot.view .both
        ((planeLightSystem k .none vis mv .both c).look adv cfg i) =
      paintView hc (planeSnapshot.view (c := 1) (n := k) .none
        ((planeLightSystem k .none vis mv .none 1).look adv
          (fun j => ((cfg j).1, ())) i)) := by
  classical
  have hl : ∀ j, (cfg j).2 = uniqueColour hc := fun j => colour_eq_unique hc _
  have hm :
      ((adv.frames i).toLocal (cfg i).1, (cfg i).2) ::ₘ
          visibleColoredRobots vis (adv.frames i) (fun j => (cfg j).1)
            (fun j => (cfg j).2) i =
        (visiblePositions vis (adv.frames i) (fun j => (cfg j).1) i).map
          (fun p => (p, uniqueColour hc)) := by
    simp only [visibleColoredRobots, visiblePositions, Multiset.map_cons,
      Multiset.map_map, Function.comp_def, hl]
  dsimp only [planeLightSystem, planeSnapshot.view, paintView]
  congr 1
  · exact congrArg some (hl i)
  · rw [hm]
    exact Multiset.toFinset_map _ _

/-- The same for the **opaque** look (`Assemble.Plane.sightLook`, 5 Nov 2026): every actual
one-colour full-light view in sight is the painted ordinary view in sight. -/
theorem actual_sight_view_eq_paint {c k : ℕ} (hc : c = 1)
    (vis : Visibility) (sight : Config k → Fin k → Fin k → Prop) (adv : PlaneAdv k)
    (cfg : Fin k → P × Fin c) (i : Fin k) :
    planeSnapshot.view .both (sightLook k .none vis .both c sight adv cfg i) =
      paintView hc (planeSnapshot.view (c := 1) (n := k) .none
        (sightLook k .none vis .none 1 sight adv (fun j => ((cfg j).1, ())) i)) := by
  classical
  have hl : ∀ j, (cfg j).2 = uniqueColour hc := fun j => colour_eq_unique hc _
  have hm :
      ((adv.frames i).toLocal (cfg i).1, (cfg i).2) ::ₘ
          sightColoredRobots vis sight (adv.frames i) (fun j => (cfg j).1)
            (fun j => (cfg j).2) i =
        (sightPositions vis sight (adv.frames i) (fun j => (cfg j).1) i).map
          (fun p => (p, uniqueColour hc)) := by
    simp only [sightColoredRobots, sightPositions, Multiset.map_cons,
      Multiset.map_map, Function.comp_def, hl]
  dsimp only [sightLook, planeSnapshot.view, paintView]
  congr 1
  · exact congrArg some (hl i)
  · rw [hm]
    exact Multiset.toFinset_map _ _

/-- Erasing a light changes only the memory axis. -/
def eraseAxes (axes : PlaneAxes) : PlaneAxes := { axes with memory := .oblivious }

/-- An oblivious robot reconstructs the unique-colour view before calling the
original program.  Its output state and colour are discarded. -/
noncomputable def eraseAlgo (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1) : PlaneAlgo (eraseAxes axes) k := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne =>
      cases hm
      cases hd
      exact
        { c := 1
          init := ()
          initLight := ()
          compute := fun v => ((), (), (alg.compute (paintView hc v)).2.2) }

/-- Project the positions and erase both internal state and light.  The generic
simulation in `Common.Memory` retains state, whereas this bridge erases it. -/
def projectConf {k : ℕ} {L S : Type*} (cfg : Fin k → (P × L) × S) :
    Fin k → (P × Unit) × Unit := fun i => (((cfg i).1.1, ()), ())

/-- Erasing the unique colour commutes with an actual round of the plane
engine, as equality of complete projected configurations. -/
theorem erase_step (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1) (active : Set (Fin k)) (adv : PlaneAdv k)
    (cfg : Configuration (alg.system axes) (planeState axes.memory)) :
    projectConf (Common.step (alg.system axes) (alg.algorithm axes) active adv cfg) =
      Common.step ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
        ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes)) active adv
        (projectConf cfg) := by
  classical
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart
      connectedGatheringStart_valid atomicAsync unit keepLight terminate unrecorded fatBoundarySight =>
      cases hm
      cases hd
      change (Fin k → (P × Fin alg.c) × (ℕ → Bool)) at cfg
      funext i
      cases opacity with
      | «opaque» =>
      by_cases hi : i ∈ active
      · have hv := actual_sight_view_eq_paint hc visibility.visibility
          (fun c i j => PlaneBody.sightWith body fatBoundarySight c i j) adv (fun j => (cfg j).1) i
        have hmove : ∀ a,
            planeMove movement.movement adv (fun j => (cfg j).1) i a =
              planeMove movement.movement adv (fun j => ((cfg j).1.1, ())) i a := by
          intro a
          cases movement.movement <;> rfl
        simp only [projectConf, Common.step, hi, ↓reduceIte]
        change ((planeMove movement.movement adv (fun j => (cfg j).1) i
            (alg.compute (planeSnapshot.view .both
              (sightLook k .none visibility.visibility .both alg.c
                (fun c i j => PlaneBody.sightWith body fatBoundarySight c i j) adv (fun j => (cfg j).1) i))).2.2, ()),
              ()) =
          ((planeMove movement.movement adv (fun j => ((cfg j).1.1, ())) i
            (alg.compute (paintView hc (planeSnapshot.view (c := 1) (n := k) .none
              (sightLook k .none visibility.visibility .none 1
                (fun c i j => PlaneBody.sightWith body fatBoundarySight c i j)
                adv (fun j => ((cfg j).1.1, ())) i)))).2.2, ()), ())
        erw [hv, hmove]
      · simp [Common.step, hi, projectConf]
      | transparent =>
      by_cases hi : i ∈ active
      · have hv := actual_view_eq_paint hc visibility.visibility movement.movement adv
          (fun j => (cfg j).1) i
        have hmove : ∀ a,
            planeMove movement.movement adv (fun j => (cfg j).1) i a =
              planeMove movement.movement adv (fun j => ((cfg j).1.1, ())) i a := by
          intro a
          cases movement.movement <;> rfl
        simp only [projectConf, Common.step, hi, ↓reduceIte]
        change ((planeMove movement.movement adv (fun j => (cfg j).1) i
            (alg.compute (planeSnapshot.view .both
              ((planeLightSystem k .none visibility.visibility movement.movement .both
                alg.c).look adv (fun j => (cfg j).1) i))).2.2, ()), ()) =
          ((planeMove movement.movement adv (fun j => ((cfg j).1.1, ())) i
            (alg.compute (paintView hc (planeSnapshot.view (c := 1) (n := k) .none
              ((planeLightSystem k .none visibility.visibility movement.movement .none 1).look
                adv (fun j => ((cfg j).1.1, ())) i)))).2.2, ()), ())
        erw [hv, hmove]
      · simp [Common.step, hi, projectConf]

/-- Map a native execution to a native oblivious execution with exactly the
same schedule and adversary choices. -/
noncomputable def erase_execution (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1) (e : Execution (alg.system axes) (alg.algorithm axes)) :
    Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes)) where
  conf := fun t => projectConf (e.conf t)
  sched := e.sched
  adv := e.adv
  step_eq := by
    intro t
    change projectConf (e.conf (t + 1)) = _
    rw [e.step_eq t]
    exact erase_step axes alg hm hd hc (e.sched t) (e.adv t) (e.conf t)

/-- The initial configuration is projected to the erased algorithm's initial
configuration on the same instance. -/
theorem project_initial (axes : PlaneAxes) {k k' : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1) (h : k' = k) (w : PlaneInstance k') :
    projectConf (w.initialConf axes alg h) =
      w.initialConf (eraseAxes axes) (eraseAlgo axes alg hm hd hc) h := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne =>
      cases hm
      cases hd
      rfl

/-- Erasure preserves every robot's position at every round. -/
theorem erase_execution_position (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1) (e : Execution (alg.system axes) (alg.algorithm axes))
    (t : ℕ) (i : Fin k) :
    ((erase_execution axes alg hm hd hc e).conf t i).1.1 = (e.conf t i).1.1 := rfl

/-- Replay the original program from the erased execution's initial positions,
using that execution's activation sets and adversary choices. -/
noncomputable def liftConf (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) :
    ℕ → Configuration (alg.system axes) (planeState axes.memory)
  | 0 => initialConfiguration (alg.system axes) (alg.algorithm axes)
      (fun i => (e.conf 0 i).1.1)
  | t + 1 => Common.step (alg.system axes) (alg.algorithm axes)
      (e.sched t) (e.adv t) (liftConf axes alg hm hd hc e t)

/-- Every execution of the erased algorithm lifts to an actual execution of
the original one-colour program. -/
noncomputable def liftExecution (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) :
    Execution (alg.system axes) (alg.algorithm axes) where
  conf := liftConf axes alg hm hd hc e
  sched := e.sched
  adv := e.adv
  step_eq := fun _ => rfl

/-- Projection recovers the entire erased execution, not merely its initial
positions.  This permits transferring an adversarial execution back to the
original one-colour algorithm. -/
theorem liftExecution_project (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) (t : ℕ) :
    projectConf ((liftExecution axes alg hm hd hc e).conf t) = e.conf t := by
  induction t with
  | zero =>
      funext i
      change (((e.conf 0 i).1.1, ()), ()) = e.conf 0 i
      exact Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  | succ t ih =>
      change projectConf (Common.step (alg.system axes) (alg.algorithm axes)
        (e.sched t) (e.adv t) ((liftExecution axes alg hm hd hc e).conf t)) = _
      rw [erase_step axes alg hm hd hc (e.sched t) (e.adv t)
        ((liftExecution axes alg hm hd hc e).conf t), ih, e.step_eq t]

/-- Every robot has exactly the same position in the lifted execution. -/
theorem liftExecution_position (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) (t : ℕ) (i : Fin k) :
    ((liftExecution axes alg hm hd hc e).conf t i).1.1 = (e.conf t i).1.1 := by
  exact congrArg (fun cfg => (cfg i).1.1) (liftExecution_project axes alg hm hd hc e t)

/-- The adversary keeps the same activation schedule in the lift. -/
theorem liftExecution_sched (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) :
    (liftExecution axes alg hm hd hc e).sched = e.sched := rfl

/-- The adversary keeps the same frames and stopping choices in the lift. -/
theorem liftExecution_adv (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) :
    (liftExecution axes alg hm hd hc e).adv = e.adv := rfl

/-- A source execution starting in an instance lifts to the original program's
prescribed initial configuration on that same instance. -/
theorem liftExecution_initial (axes : PlaneAxes) {k k' : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes)))
    (h : k' = k) (w : PlaneInstance k')
    (h0 : e.conf 0 = w.initialConf (eraseAxes axes) (eraseAlgo axes alg hm hd hc) h) :
    (liftExecution axes alg hm hd hc e).conf 0 = w.initialConf axes alg h := by
  funext i
  change (((e.conf 0 i).1.1, alg.initLight), alg.init) =
    ((w.start (Fin.cast h.symm i), alg.initLight), alg.init)
  have hp : (e.conf 0 i).1.1 = w.start (Fin.cast h.symm i) :=
    congrArg (fun cfg => (cfg i).1.1) h0
  rw [hp]
  rfl

/-- A given execution that does not gather remains a non-gathering execution
after lifting.  This is an execution transport, not a source impossibility
theorem. -/
theorem lift_non_gathering (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes)))
    (hbad : ¬ MobilityMatters.Survey.Gathering.Gathers (fun t i => (e.conf t i).1.1)) :
    ¬ MobilityMatters.Survey.Gathering.Gathers
      (fun t i => ((liftExecution axes alg hm hd hc e).conf t i).1.1) := by
  intro hg
  have hp : (fun t i => ((liftExecution axes alg hm hd hc e).conf t i).1.1) =
      (fun t i => (e.conf t i).1.1) := by
    funext t i
    exact liftExecution_position axes alg hm hd hc e t i
  exact hbad (hp ▸ hg)

/-- The same activation schedule makes an SSYNC source execution an SSYNC
execution of the original program. -/
theorem liftExecution_ssync (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (hm : axes.memory = .lights) (hd : axes.multiplicity = .none)
    (hc : alg.c = 1)
    (e : Execution ((eraseAlgo axes alg hm hd hc).system (eraseAxes axes))
      ((eraseAlgo axes alg hm hd hc).algorithm (eraseAxes axes))) (hs : SSExec e) :
    SSExec (liftExecution axes alg hm hd hc e) := hs

end MobilityMatters.Survey.Gathering.OneColourErasure
