/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: exploration-luminous/scheduler/fsync
  fully synchronous (FSYNC)
Problem: Exploration by luminous robots, catalogued setting `ring-fsync-stop`

Run it from the Lean folder with:
  lake env lean Examples/exploration-luminous--scheduler--fsync.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.GraphRobots.Scheduler

-- Step 2. The assumption: its whole definition.
#print Assemble.GraphRobots.Scheduler

-- Step 3. The problem: the name and type of its specification.
#check @Problems.TerminatingExploration

-- Step 4. The problem: its whole specification.
#print Problems.TerminatingExploration

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_exploration_luminous_scheduler_fsync.assumption
#eval Representatives.rep_exploration_luminous_scheduler_fsync.problem
#eval Representatives.rep_exploration_luminous_scheduler_fsync.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Schedule.IsFSync.isSSync
