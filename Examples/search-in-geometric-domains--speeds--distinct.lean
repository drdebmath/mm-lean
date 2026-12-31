/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/speeds/distinct
  robots may have different maximum speeds
Problem: Chauffeuring a crashed robot, catalogued setting `any`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--speeds--distinct.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.DistinctSpeeds

-- Step 2. The assumption: its whole definition.
#print Search.DistinctSpeeds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Chauffeurs

-- Step 4. The problem: its whole specification.
#print Specs.Chauffeurs

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_speeds_distinct.assumption
#eval Representatives.rep_search_in_geometric_domains_speeds_distinct.problem
#eval Representatives.rep_search_in_geometric_domains_speeds_distinct.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.EqualSpeeds.distinct
