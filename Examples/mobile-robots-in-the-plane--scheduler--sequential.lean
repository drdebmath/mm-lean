/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: mobile-robots-in-the-plane/scheduler/sequential
  sequential: exactly one robot is activated per round
Problem: Universal pattern formation, catalogued setting `sequential`

Run it from the Lean folder with:
  lake env lean Examples/mobile-robots-in-the-plane--scheduler--sequential.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Scheduler

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Scheduler

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FormsEveryPattern

-- Step 4. The problem: its whole specification.
#print Specs.FormsEveryPattern

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_mobile_robots_in_the_plane_scheduler_sequential.assumption
#eval Representatives.rep_mobile_robots_in_the_plane_scheduler_sequential.problem
#eval Representatives.rep_mobile_robots_in_the_plane_scheduler_sequential.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Schedule.IsFSync.isSSync
#print axioms Schedule.IsSequential.isSSync
#print axioms Schedule.not_isSequential_and_isFSync
#print axioms Schedule.fsyncAsAsync_cmAtomic
