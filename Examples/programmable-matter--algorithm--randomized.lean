/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/algorithm/randomized
  randomized
Problem: Coating, catalogued setting `universal`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--algorithm--randomized.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Randomness.rule

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Randomness.rule

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Coats

-- Step 4. The problem: its whole specification.
#print Specs.Coats

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_algorithm_randomized.assumption
#eval Representatives.rep_programmable_matter_algorithm_randomized.problem
#eval Representatives.rep_programmable_matter_algorithm_randomized.setting
