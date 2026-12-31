module

public import MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

@[expose] public section

/-!
# Saved views and movement origins in asynchronous ring batches

This is a shared engine invariant for every oblivious ring program. During a
Compute or Move phase, the saved Look configuration has the robot's current
position; its saved snapshot is the actual native view in the saved Look frame.
During Move, its held action is exactly the program's computation on that view.

Consequently a stale stay action really stays at the current node, and a stale
moving action takes one edge from the current node in its saved frame. The
invariant is derived from `ready` and every actual simultaneous batch update.
No safety, freshness of the other robots' positions, or program convergence is
assumed. CorrectedThree's physical non-interference argument is a separate layer.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots

/-- A robot ready for Look has no pending-view obligation. At Compute and
Move the saved configuration is coherent at that robot's own current position. -/
def CacheAt (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (s : State n p.robots d Unit) (i : Fin p.robots) : Prop :=
  match s.phase i with
  | .look => True
  | .compute => ∃ cf : Fin p.robots → ZMod n × Unit,
      s.core.seen i=some cf ∧
      s.core.snap i=some ((obliviousRingSystem n p.robots d).look s.lookFrame cf i) ∧
      (s.core.conf i).1.1=(cf i).1
  | .move => ∃ cf : Fin p.robots → ZMod n × Unit,
      s.core.seen i=some cf ∧
      s.core.snap i=some ((obliviousRingSystem n p.robots d).look s.lookFrame cf i) ∧
      (s.core.conf i).1.1=(cf i).1 ∧
      s.core.act i=some (p.compute n ((obliviousRingSystem n p.robots d).look s.lookFrame cf i))

def CacheValid (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (s : State n p.robots d Unit) : Prop := ∀ i, CacheAt p s i

theorem ready_cacheValid (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (cfg : Configuration (obliviousRingSystem n p.robots d) Unit) :
    CacheValid p (ready cfg) := by
  intro i
  trivial

/-- Cache coherence is preserved even when actors in different phases perform
their operations simultaneously and current cycle frames change arbitrarily. -/
theorem step_cacheValid (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (s : State n p.robots d Unit) (active : Set (Fin p.robots))
    (frames : Fin p.robots → Bool) (hs : CacheValid p s) :
    CacheValid p (step (p.toAlgorithm n d) active frames s) := by
  intro i
  have hc := hs i
  unfold CacheAt
  by_cases hi : i∈active
  · rw [phase_step, ite_eq_left hi]
    cases hp : s.phase i with
    | look =>
      change ∃ cf : Fin p.robots → ZMod n × Unit, _
      refine ⟨fun j => (s.core.conf j).1, ?_, ?_, ?_⟩
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, Function.update]
        rfl
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run,
          Function.update, obliviousRingSystem]
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run]
    | compute =>
      simp only [CacheAt, hp] at hc
      obtain ⟨cf, hseen, hsnap, hpos⟩ := hc
      change ∃ cf : Fin p.robots → ZMod n × Unit, _
      refine ⟨cf, ?_, ?_, ?_, ?_⟩
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, hsnap, hseen]
        rfl
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, hsnap,
          obliviousRingSystem]
      · simpa [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, hsnap,
          Function.update, ObliviousRingProgram.toAlgorithm] using hpos
      · simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, hsnap,
          Function.update, ObliviousRingProgram.toAlgorithm, obliviousRingSystem]
    | move =>
      trivial
  · simpa [CacheAt, step, hi, obliviousRingSystem] using hc

/-- The invariant holds at every state of every initialized batch execution. -/
theorem trace_cacheValid (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (cfg : Configuration (obliviousRingSystem n p.robots d) Unit)
    (active : Schedule.RoundSchedule (Fin p.robots)) (frames : ℕ → Fin p.robots → Bool)
    (t : ℕ) : CacheValid p (trace (p.toAlgorithm n d) cfg active frames t) := by
  induction t with
  | zero => exact ready_cacheValid p cfg
  | succ t ih => exact step_cacheValid p _ (active t) (frames t) ih

/-- The source physical interpretation of a held relative command, with the
frame fixed at the robot's own Look. -/
def applyCommand {n : ℕ} (origin : ZMod n) (frame : Bool) : RingStep → ZMod n
  | .stay => origin
  | .forward => origin+ringSign n frame
  | .backward => origin-ringSign n frame

/-- A moving actor uses its current own position as origin. The other robots'
positions in its saved view may be stale; no freshness assumption is made. -/
theorem move_current_origin (p : ObliviousRingProgram) {n : ℕ} {d : Multiplicity}
    (s : State n p.robots d Unit) (active : Set (Fin p.robots))
    (frames : Fin p.robots → Bool) (hs : CacheValid p s)
    (i : Fin p.robots) (hi : i∈active) (hp : s.phase i=.move) :
    ∃ a : RingStep, s.core.act i=some a ∧
      ((step (p.toAlgorithm n d) active frames s).core.conf i).1.1 =
        applyCommand (s.core.conf i).1.1 (s.lookFrame i) a := by
  have hc := hs i
  simp only [CacheAt, hp] at hc
  obtain ⟨cf, hseen, _hsnap, hpos, hact⟩ := hc
  refine ⟨p.compute n ((obliviousRingSystem n p.robots d).look s.lookFrame cf i), hact, ?_⟩
  rw [move_saved_command (p.toAlgorithm n d) active frames s i hi hp _ cf hact hseen]
  rw [hpos]
  cases p.compute n ((obliviousRingSystem n p.robots d).look s.lookFrame cf i) <;> rfl

end MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
