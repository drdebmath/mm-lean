/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: linear-search/robots/one
  a single robot
Problem: Linear search (cow path), catalogued setting `line`

Run it from the Lean folder with:
  lake env lean Examples/linear-search--robots--one.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.RobotsOne

-- Step 2. The assumption: its whole definition.
#print Problems.RobotsOne

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_linear_search_robots_one.assumption
#eval Representatives.rep_linear_search_robots_one.problem
#eval Representatives.rep_linear_search_robots_one.setting
