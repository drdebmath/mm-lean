module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak.Async

@[expose] public section

/-!
# Programmable matter: scheduler `weak`

The value `weak`: an activation's look, compute and move need not be atomic; concurrent
activations may interfere.  The run is the trace, at the round boundaries, of a fair
asynchronous execution of the shared bridge (`Weak/Async.lean`).

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Weak**: the run is the trace of a fair asynchronous execution, and the round schedule is fair. -/
def meaning : Scheduler.Meaning where
  run e := MatterAsync.holdsRun e
  atomic := false

/-- The reading of the value on the activation runs of `Matter/Amoebots.lean`. -/
def activationRun {ι : Type*} (r : Run ι) : Prop := WeakScheduler r

theorem admitsFairTraces : meaning.AdmitsFairTraces :=
  fun e h1 h2 => (MatterAsync.holdsRun_iff e).mpr ⟨h1, h2⟩

/-- A fair round schedule is a weak run (`MatterAsync.holdsRun_of_fair`). -/
theorem of_fair {n : ℕ} (hn : 0 < n) {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (h : e.sched.Fair) : meaning.run e :=
  MatterAsync.holdsRun_of_fair hn e h

/-- The frozen execution is not a weak run (`MatterAsync.frozen_not_admitted`). -/
theorem frozen_not_admitted {n : ℕ} (hn : 0 < n) {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg)
    (hfrozen : e.sched = fun _ => ∅) : ¬ meaning.run e :=
  MatterAsync.frozen_not_admitted hn e hfrozen

end MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
