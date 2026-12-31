/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/triangle-boundary
  triangle, start on the boundary
Problem: Evacuation, catalogued setting `triangle-two-wireless`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--triangle-boundary.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.TriangleBoundaryExit

-- Step 2. The assumption: its whole definition.
#print Search.TriangleBoundaryExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_triangle_boundary.assumption
#eval Representatives.rep_evacuation_domain_triangle_boundary.problem
#eval Representatives.rep_evacuation_domain_triangle_boundary.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
