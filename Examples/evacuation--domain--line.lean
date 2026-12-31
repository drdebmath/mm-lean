/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/line
  the infinite line
Problem: Evacuation, catalogued setting `line-f2f`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--line.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.LineExit

-- Step 2. The assumption: its whole definition.
#print Search.LineExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_line.assumption
#eval Representatives.rep_evacuation_domain_line.problem
#eval Representatives.rep_evacuation_domain_line.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
