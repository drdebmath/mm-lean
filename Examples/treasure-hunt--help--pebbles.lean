/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: treasure-hunt/help/pebbles
  pebbles placed by an oracle that knows the instance
Problem: Treasure hunt, catalogued setting `pebbles`

Run it from the Lean folder with:
  lake env lean Examples/treasure-hunt--help--pebbles.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Problems.WithPebbles

-- Step 2. The assumption: its whole definition.
#print Problems.WithPebbles

-- Step 3. The problem: the name and type of its specification.
#check @Specs.FindsTreasure

-- Step 4. The problem: its whole specification.
#print Specs.FindsTreasure

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_treasure_hunt_help_pebbles.assumption
#eval Representatives.rep_treasure_hunt_help_pebbles.problem
#eval Representatives.rep_treasure_hunt_help_pebbles.setting

-- Step 6. The theorems on this axis, and the axioms their proofs use.
#print axioms Problems.NoHelp.withAdvice
