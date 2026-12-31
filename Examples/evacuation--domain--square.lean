/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/square
  unit square, start at the centroid
Problem: Evacuation, catalogued setting `square-two-f2f`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--square.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.SquareExit

-- Step 2. The assumption: its whole definition.
#print Search.SquareExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_square.assumption
#eval Representatives.rep_evacuation_domain_square.problem
#eval Representatives.rep_evacuation_domain_square.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
