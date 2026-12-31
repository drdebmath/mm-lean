/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: linear-search/goal/search
  search: the first robot to reach the target ends the task
Problem: Linear search (cow path), catalogued setting `line`

Run it from the Lean folder with:
  lake env lean Examples/linear-search--goal--search.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.searchTime

-- Step 2. The assumption: its whole definition.
#print Problems.searchTime

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_linear_search_goal_search.assumption
#eval Representatives.rep_linear_search_goal_search.problem
#eval Representatives.rep_linear_search_goal_search.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.searchTime_le_queenTime
#print axioms Problems.queenTime_le_evacTime
