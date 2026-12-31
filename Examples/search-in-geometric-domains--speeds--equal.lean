/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/speeds/equal
  all robots have the same unit speed
Problem: Evacuation, catalogued setting `disk-two-wireless`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--speeds--equal.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.EqualSpeeds

-- Step 2. The assumption: its whole definition.
#print Search.EqualSpeeds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_speeds_equal.assumption
#eval Representatives.rep_search_in_geometric_domains_speeds_equal.problem
#eval Representatives.rep_search_in_geometric_domains_speeds_equal.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.EqualSpeeds.distinct
