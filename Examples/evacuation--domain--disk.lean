/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/disk
  unit disk, start at the centre
Problem: Evacuation, catalogued setting `disk-two-wireless`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--disk.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.DiskExit

-- Step 2. The assumption: its whole definition.
#print Search.DiskExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_disk.assumption
#eval Representatives.rep_evacuation_domain_disk.problem
#eval Representatives.rep_evacuation_domain_disk.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
