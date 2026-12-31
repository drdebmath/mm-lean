/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: oblivious-exploration/scheduler/fsync
  fully synchronous (FSYNC)
Problem: Exploration by oblivious robots, no catalogued setting yet

Run it from the Lean folder with:
  lake env lean Examples/oblivious-exploration--scheduler--fsync.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Theorems.RingExclusiveLowerBounds.Execution

-- Step 2. The assumption: its whole definition.
#print Theorems.RingExclusiveLowerBounds.Execution

-- Step 3. The problem: the name and type of its specification.
#check @Problems.ExplorePerpetual

-- Step 4. The problem: its whole specification.
#print Problems.ExplorePerpetual

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_oblivious_exploration_scheduler_fsync.assumption
#eval Representatives.rep_oblivious_exploration_scheduler_fsync.problem
#eval Representatives.rep_oblivious_exploration_scheduler_fsync.setting
