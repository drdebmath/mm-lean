module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The robots on graphs: the scheduler `sequential`

The value `sequential` (of the model *mobile robots in the plane*): exactly one robot
acts in each round, fairly.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Sequential

open MobilityMatters.Common

open MobilityMatters.Schedule in
/-- **Sequential**: exactly one robot acts in each round, fairly. -/
def meaning : Scheduler.Meaning where
  run e := IsSequential e.sched

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Sequential
