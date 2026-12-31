/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/algorithm/deterministic
  deterministic
Problem: Patrolling, catalogued setting `segment`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--algorithm--deterministic.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.DeterministicStrategy

-- Step 2. The assumption: its whole definition.
#print Search.DeterministicStrategy

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_algorithm_deterministic.assumption
#eval Representatives.rep_search_in_geometric_domains_algorithm_deterministic.problem
#eval Representatives.rep_search_in_geometric_domains_algorithm_deterministic.setting
