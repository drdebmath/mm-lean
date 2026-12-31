module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler

@[expose] public section

/-!
# Programmable matter: scheduler `sequential`

The value `sequential`: at most one particle is active at a time.  One engine step is one completed atomic activation: the round
schedule selects one particle per step, every particle infinitely often.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Sequential**: the round schedule of the run is sequential (one particle per step, fairly). -/
def meaning : Scheduler.Meaning where
  run e := IsSequential e.sched
  atomic := true

/-- The reading of the value on the activation runs of `Matter/Amoebots.lean`. -/
def activationRun {ι : Type*} (r : Run ι) : Prop := SequentialScheduler r

theorem atomic : meaning.Atomic := ⟨rfl, fun _ => Iff.rfl⟩

end MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
