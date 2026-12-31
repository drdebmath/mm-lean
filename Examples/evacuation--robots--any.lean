/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/robots/any
  any number k of robots
Problem: Evacuation, catalogued setting `line-f2f`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--robots--any.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.RobotsAny

-- Step 2. The assumption: its whole definition.
#print Problems.RobotsAny

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_robots_any.assumption
#eval Representatives.rep_evacuation_robots_any.problem
#eval Representatives.rep_evacuation_robots_any.setting
