/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: search-in-geometric-domains/faults/crash
  up to f crash-faulty robots (fail to report the target)
Problem: Evacuation, catalogued setting `disk-crash-f2f`

Run it from the Lean folder with:
  lake env lean Examples/search-in-geometric-domains--faults--crash.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.CrashFaults

-- Step 2. The assumption: its whole definition.
#print Search.CrashFaults

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_search_in_geometric_domains_faults_crash.assumption
#eval Representatives.rep_search_in_geometric_domains_faults_crash.problem
#eval Representatives.rep_search_in_geometric_domains_faults_crash.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.NoFaults.crash
#print axioms Search.CrashFaults.byzantine
