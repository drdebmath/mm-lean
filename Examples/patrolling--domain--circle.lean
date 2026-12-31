/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: patrolling/domain/circle
  a circle (closed fence)
Problem: Patrolling, catalogued setting `circle`

Run it from the Lean folder with:
  lake env lean Examples/patrolling--domain--circle.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.Circle

-- Step 2. The assumption: its whole definition.
#print Search.Circle

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_patrolling_domain_circle.assumption
#eval Representatives.rep_patrolling_domain_circle.problem
#eval Representatives.rep_patrolling_domain_circle.setting
