module

public import MobilityMatters.Survey.PatternFormation.ExecutionFacts
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None

@[expose] public section

/-! # The home-frame execution under assumption meanings.

The adversary is independent of any assembled model. Admission is proved directly from
ASYNC scheduling, no faults, and an arbitrary frame subgroup; no legacy engine reading
or model equality is used. This is the assumptions-based entry point for family proofs.
-/

namespace MobilityMatters.Survey.PatternFormation.Scope

open MobilityMatters MobilityMatters.Assemble MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane

/-- The home frame is the identity similarity and belongs to every agreement subgroup. -/
theorem homeFrame_mem_meaning (frames : Assumptions.Model.Frames.Meaning) (p : P) :
    (homeFrame p).similarity ∈ frames.group.frames := by
  change (1 : Common.Plane.Similarity) ∈ frames.group.frames
  exact frames.group.frames.one_mem

/-- The home execution satisfies the frame meaning, including every unit-of-distance policy. -/
theorem homeExec_frames_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    {k : ℕ} (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    (X.readings axes goal).frames k alg (homeExec axes alg c0).toRun := by
  apply PlaneUnit.withUnit_intro
  · exact Assumptions.Model.FramePersistence.framesAllowed_intro
      (fun t i => homeFrame_mem_meaning X.frames _) (fun _ _ => rfl)
  · exact PlaneUnit.holds_of_one _ (fun _ _ => rfl)

/-- The fair home execution is allowed by the ASYNC and no-fault meanings for any frame group. -/
theorem homeExec_admitted_parts (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hs : X.scheduler = Assumptions.Model.Scheduler.Async.meaning)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    {k : ℕ} (alg : PlaneAlgo axes k) (hk : 0 < k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    (X.readings axes goal).sched k alg (homeExec axes alg c0).toRun ∧
    (X.readings axes goal).frames k alg (homeExec axes alg c0).toRun ∧
    (X.readings axes goal).faults k alg (homeExec axes alg c0).toRun := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hfair : (homeExec axes alg c0).sched.Fair := fun _ t => ⟨t, le_rfl, trivial⟩
  refine ⟨?_, homeExec_frames_parts X axes goal alg c0, ?_⟩
  · change X.scheduler.round (homeExec axes alg c0).toRun
    rw [hs]
    exact ⟨hfair, Execution.isFairTrace _ hfair⟩
  · change X.faults.holds (X.faults.budget axes k) (homeExec axes alg c0).toRun
    rw [hf]
    exact (homeExec axes alg c0).noFaults

/-- A non-rigid stop from a point to itself stays at the point. -/
theorem stopPoint_self_eq_parts (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- **The idle program targets its own position**: the *Move* of any snapshot ends at the
robot's position in the snapshot. -/
theorem idlePlaneAlgo_stay_parts (axes : PlaneAxes) (k : ℕ) :
    ∀ a cf i st, (PlaneAlgo.system axes (idlePlaneAlgo axes k)).move a cf i
      ((PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)).compute st
        ((PlaneAlgo.system axes (idlePlaneAlgo axes k)).look a cf i)).2.2 = (cf i).1 := by
  intro a cf i st
  have hdest : ((PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)).compute st
      ((PlaneAlgo.system axes (idlePlaneAlgo axes k)).look a cf i)).2.2 =
      ((show PlaneAdv k from a).frames i).toLocal (cf i).1 := by
    obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
      faults, faultBudget, algorithm, ids, crashAllButOne⟩ := axes
    cases memory <;> cases opacity <;> rfl
  rw [hdest]
  show planeMove axes.movement.movement a cf i
    (((show PlaneAdv k from a).frames i).toLocal (cf i).1) = (cf i).1
  cases axes.movement.movement with
  | rigid => exact Frame.toGlobal_toLocal _ _
  | nonRigid δ =>
      show stopPoint ((cf i).1 : P) (((show PlaneAdv k from a).frames i).toGlobal
        (((show PlaneAdv k from a).frames i).toLocal ((cf i).1 : P)))
        ((show PlaneAdv k from a).travel i) δ = (cf i).1
      exact (congrArg (fun D => stopPoint ((cf i).1 : P) D ((show PlaneAdv k from a).travel i) δ)
        (Frame.toGlobal_toLocal ((show PlaneAdv k from a).frames i) ((cf i).1 : P))).trans
        (stopPoint_self_eq_parts _ _ _)

/-- A path of the plane from a point to itself stays at the point. -/
theorem planePaths_self_parts {k : ℕ} (axes : PlaneAxes) (alg : PlaneAlgo axes k) :
    ∀ x z, (PlaneEvents.planePaths axes alg).on x x z → z = x := by
  intro x z h
  have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
  rw [segment_same] at h'
  exact h'

/-- **The idle program never moves in an event run.** -/
theorem idle_event_pos_parts (axes : PlaneAxes) {k : ℕ} (r : PlaneEventRun axes (idlePlaneAlgo axes k))
    (t : ℕ) (i : Fin k) : r.posAt t i = r.posAt 0 i :=
  ((PlaneEvents.ERun.pos_const r (idlePlaneAlgo_stay_parts axes k) (planePaths_self_parts axes _) t) i).1


end MobilityMatters.Survey.PatternFormation.Scope
