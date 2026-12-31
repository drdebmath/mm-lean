/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/domain/triangle
  unit equilateral triangle, start at the centroid
Problem: Evacuation, catalogued setting `triangle-many-wireless`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--domain--triangle.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.TriangleExit

-- Step 2. The assumption: its whole definition.
#print Search.TriangleExit

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_domain_triangle.assumption
#eval Representatives.rep_evacuation_domain_triangle.problem
#eval Representatives.rep_evacuation_domain_triangle.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Search.diskExit_any
