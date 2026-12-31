/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: treasure-hunt/help/none
  no help
Problem: Treasure hunt, catalogued setting `finite`

Run it from the Lean folder with:
  lake env lean Examples/treasure-hunt--help--none.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.NoHelp

-- Step 2. The assumption: its whole definition.
#print Problems.NoHelp

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FindsTreasure

-- Step 4. The problem: its whole specification.
#print Specs.FindsTreasure

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_treasure_hunt_help_none.assumption
#eval Representatives.rep_treasure_hunt_help_none.problem
#eval Representatives.rep_treasure_hunt_help_none.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.NoHelp.withAdvice
