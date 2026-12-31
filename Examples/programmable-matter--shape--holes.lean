/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: programmable-matter/shape/holes
  connected, holes allowed
Problem: Coating, catalogued setting `universal`

Run it from the Lean folder with:
  lake env lean Examples/programmable-matter--shape--holes.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Shape.holds

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Shape.holds

-- Step 3. The problem: the name and type of its specification.
#check @Specs.Coats

-- Step 4. The problem: its whole specification.
#print Specs.Coats

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_programmable_matter_shape_holes.assumption
#eval Representatives.rep_programmable_matter_shape_holes.problem
#eval Representatives.rep_programmable_matter_shape_holes.setting
