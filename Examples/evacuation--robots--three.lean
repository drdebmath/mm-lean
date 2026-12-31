/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/robots/three
  three robots
Problem: Evacuation, catalogued setting `disk-three-wireless`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--robots--three.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.RobotsThree

-- Step 2. The assumption: its whole definition.
#print Problems.RobotsThree

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_robots_three.assumption
#eval Representatives.rep_evacuation_robots_three.problem
#eval Representatives.rep_evacuation_robots_three.setting
