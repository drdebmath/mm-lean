/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: linear-search/domain/rays
  m rays from a common origin
Problem: Linear search (cow path), catalogued setting `rays`

Run it from the Lean folder with:
  lake env lean Examples/linear-search--domain--rays.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.RaysTarget

-- Step 2. The assumption: its whole definition.
#print Search.RaysTarget

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_linear_search_domain_rays.assumption
#eval Representatives.rep_linear_search_domain_rays.problem
#eval Representatives.rep_linear_search_domain_rays.setting
