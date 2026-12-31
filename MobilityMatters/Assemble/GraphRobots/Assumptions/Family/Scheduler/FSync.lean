module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The robots on graphs: the scheduler `fsync`

The value `fsync`: every robot acts in every round.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync

open MobilityMatters.Common

open MobilityMatters.Schedule in
/-- **FSYNC**: the schedule of the run is fully synchronous. -/
def meaning : Scheduler.Meaning where
  run e := IsFSync e.sched

open MobilityMatters.Schedule in
/-- An FSYNC run is an SSYNC run. -/
theorem isSSync {ι : Type} [Fintype ι] [Nonempty ι] {sys : System ι} {S : Type}
    {alg : Algorithm sys S} {e : RelaxedExecution sys alg} (h : meaning.run e) :
    IsSSync e.sched := IsFSync.isSSync h

/-- **FSYNC admits the fully synchronous executions.** -/
theorem admitsFSync : meaning.AdmitsFSync := fun _ h => h

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
