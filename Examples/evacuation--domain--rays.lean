/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/rays
  m rays from a junction (a star)
Problem: Evacuation, catalogued setting `rays-junction`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--rays.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.RaysExit

-- Step 2. The assumption: its whole definition.
#print Search.RaysExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_rays.assumption
#eval Representatives.rep_evacuation_domain_rays.problem
#eval Representatives.rep_evacuation_domain_rays.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
