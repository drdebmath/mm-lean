/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: linear-search/goal/evacuation
  evacuation: every robot must reach the target
Problem: Linear search (cow path), catalogued setting `line-two-emerging`

Run it from the Lean folder with:
  lake env lean Examples/linear-search--goal--evacuation.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.evacTime

-- Step 2. The assumption: its whole definition.
#print Problems.evacTime

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_linear_search_goal_evacuation.assumption
#eval Representatives.rep_linear_search_goal_evacuation.problem
#eval Representatives.rep_linear_search_goal_evacuation.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.searchTime_le_queenTime
#print axioms Problems.queenTime_le_evacTime
