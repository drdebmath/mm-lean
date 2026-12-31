/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/algorithm/deterministic
  deterministic
Problem: Black hole search by particles, catalogued setting `proximity`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--algorithm--deterministic.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Randomness.rule

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Randomness.rule

-- Step 3. The problem: the name and type of its specification.
#check @Specs.DistributesEnergy

-- Step 4. The problem: its whole specification.
#print Specs.DistributesEnergy

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_algorithm_deterministic.assumption
#eval Representatives.rep_programmable_matter_algorithm_deterministic.problem
#eval Representatives.rep_programmable_matter_algorithm_deterministic.setting
