/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: patrolling/movement/two-way
  two-way: robots may reverse direction at any time
Problem: Patrolling, catalogued setting `segment`

Run it from the Lean folder with:
  lake env lean Examples/patrolling--movement--two-way.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.TwoWayMovement

-- Step 2. The assumption: its whole definition.
#print Search.TwoWayMovement

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_patrolling_movement_two_way.assumption
#eval Representatives.rep_patrolling_movement_two_way.problem
#eval Representatives.rep_patrolling_movement_two_way.setting
