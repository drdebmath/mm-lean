/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/goal/fetch
  search-and-fetch: a treasure must be brought to the exit
Problem: Evacuation, catalogued setting `fetch-two-f2f`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--goal--fetch.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.fetchTime

-- Step 2. The assumption: its whole definition.
#print Problems.fetchTime

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_goal_fetch.assumption
#eval Representatives.rep_evacuation_goal_fetch.problem
#eval Representatives.rep_evacuation_goal_fetch.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.queenTime_le_evacTime
#print axioms Problems.searchTime_le_queenTime
