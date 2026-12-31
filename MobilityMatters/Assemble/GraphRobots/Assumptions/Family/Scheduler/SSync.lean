module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The robots on graphs: the scheduler `ssync`

The value `ssync`: in each round a fair adversary activates a non-empty set of robots.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.SSync

open MobilityMatters.Common

open MobilityMatters.Schedule in
/-- **SSYNC**: the schedule of the run is semi-synchronous. -/
def meaning : Scheduler.Meaning where
  run e := IsSSync e.sched

/-- **SSYNC admits the fully synchronous executions**: a fully synchronous schedule is semi-synchronous. -/
theorem admitsFSync : meaning.AdmitsFSync := fun _ h => h.isSSync

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.SSync
