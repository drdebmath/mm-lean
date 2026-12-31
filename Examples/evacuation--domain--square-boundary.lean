/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/square-boundary
  unit square, start on the boundary
Problem: Evacuation, catalogued setting `square-boundary-two-wireless`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--square-boundary.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.SquareBoundaryExit

-- Step 2. The assumption: its whole definition.
#print Search.SquareBoundaryExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_square_boundary.assumption
#eval Representatives.rep_evacuation_domain_square_boundary.problem
#eval Representatives.rep_evacuation_domain_square_boundary.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
