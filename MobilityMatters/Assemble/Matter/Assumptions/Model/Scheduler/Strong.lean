module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler

@[expose] public section

/-!
# Programmable matter: scheduler `strong`

The value `strong`: each activation is executed atomically; the adversary chooses the order, fairly.  One engine step is one completed atomic activation: the round
schedule selects one particle per step, every particle infinitely often.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Strong**: the round schedule of the run is sequential (one particle per step, fairly). -/
def meaning : Scheduler.Meaning where
  run e := IsSequential e.sched
  atomic := true

/-- The reading of the value on the activation runs of `Matter/Amoebots.lean`. -/
def activationRun {ι : Type*} (r : Run ι) : Prop := StrongScheduler r

theorem atomic : meaning.Atomic := ⟨rfl, fun _ => Iff.rfl⟩

end MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
