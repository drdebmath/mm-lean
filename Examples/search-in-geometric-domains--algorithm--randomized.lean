/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/algorithm/randomized
  randomized
Problem: Linear search (cow path), catalogued setting `line-randomized`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--algorithm--randomized.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.RandomizedStrategy

-- Step 2. The assumption: its whole definition.
#print Search.RandomizedStrategy

-- Step 3. The problem: the name and type of its specification.
#check @Specs.SearchesLineWithin

-- Step 4. The problem: its whole specification.
#print Specs.SearchesLineWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_algorithm_randomized.assumption
#eval Representatives.rep_search_in_geometric_domains_algorithm_randomized.problem
#eval Representatives.rep_search_in_geometric_domains_algorithm_randomized.setting
