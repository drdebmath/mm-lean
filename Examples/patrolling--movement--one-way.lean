/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: patrolling/movement/one-way
  one-way: every robot moves in the same fixed direction
Problem: Patrolling, catalogued setting `circle`

Run it from the Lean folder with:
  lake env lean Examples/patrolling--movement--one-way.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Search.OneWayMovement

-- Step 2. The assumption: its whole definition.
#print Search.OneWayMovement

-- Step 3. The problem: the name and type of its specification.
#check @Specs.PatrolsWithin

-- Step 4. The problem: its whole specification.
#print Specs.PatrolsWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_patrolling_movement_one_way.assumption
#eval Representatives.rep_patrolling_movement_one_way.problem
#eval Representatives.rep_patrolling_movement_one_way.setting
