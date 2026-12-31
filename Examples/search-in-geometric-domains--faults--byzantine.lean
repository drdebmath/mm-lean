/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/faults/byzantine
  up to f Byzantine robots (may lie or stay silent)
Problem: Evacuation, catalogued setting `disk-byzantine-wireless`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--faults--byzantine.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.ByzantineFaults

-- Step 2. The assumption: its whole definition.
#print Search.ByzantineFaults

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_faults_byzantine.assumption
#eval Representatives.rep_search_in_geometric_domains_faults_byzantine.problem
#eval Representatives.rep_search_in_geometric_domains_faults_byzantine.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.NoFaults.crash
#print axioms Search.CrashFaults.byzantine
