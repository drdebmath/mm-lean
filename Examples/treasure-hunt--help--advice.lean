/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: treasure-hunt/help/advice
  advice: bits from an oracle that knows the instance
Problem: Treasure hunt, catalogued setting `advice`

Run it from the Lean folder with:
  lake env lean Examples/treasure-hunt--help--advice.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.WithAdvice

-- Step 2. The assumption: its whole definition.
#print Problems.WithAdvice

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FindsTreasure

-- Step 4. The problem: its whole specification.
#print Specs.FindsTreasure

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_treasure_hunt_help_advice.assumption
#eval Representatives.rep_treasure_hunt_help_advice.problem
#eval Representatives.rep_treasure_hunt_help_advice.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.NoHelp.withAdvice
