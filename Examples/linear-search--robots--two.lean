/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: linear-search/robots/two
  two robots
Problem: Linear search (cow path), catalogued setting `two-speeds`

Run it from the Lean folder with:
  lake env lean Examples/linear-search--robots--two.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.RobotsTwo

-- Step 2. The assumption: its whole definition.
#print Problems.RobotsTwo

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_linear_search_robots_two.assumption
#eval Representatives.rep_linear_search_robots_two.problem
#eval Representatives.rep_linear_search_robots_two.setting
