/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: evacuation/exits/two
  two exits at unknown positions
Problem: Evacuation, catalogued setting `two-exits-f2f`

Run it from the Lean folder with:
  lake env lean Examples/evacuation--exits--two.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.TwoExits

-- Step 2. The assumption: its whole definition.
#print Problems.TwoExits

-- Step 3. The problem: the name and type of its specification.
#check @Specs.EvacuatesWithin

-- Step 4. The problem: its whole specification.
#print Specs.EvacuatesWithin

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_evacuation_exits_two.assumption
#eval Representatives.rep_evacuation_exits_two.problem
#eval Representatives.rep_evacuation_exits_two.setting
